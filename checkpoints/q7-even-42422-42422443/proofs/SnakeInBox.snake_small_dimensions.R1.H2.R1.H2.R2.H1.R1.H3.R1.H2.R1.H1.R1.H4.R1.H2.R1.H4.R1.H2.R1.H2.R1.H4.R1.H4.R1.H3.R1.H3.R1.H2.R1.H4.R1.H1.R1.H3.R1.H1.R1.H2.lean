import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s19479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947364) (lf 90117) (lf 90117)) (node (lf 8781442908838841073806) (lf 8855473106447699329120) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12839492374438441812044) (lf 8560081975002093977638) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 3293449)) (node (node (lf 1812045835) (lf 688186) (lf 1812045835) (lf 1812045835)) (node (lf 12819308721) (lf 1022407286104293408) (lf 12819308721) (lf 12819308721)) (lf 107598678076773038304280612) (lf 3260743)) (node (node (lf 1677910037) (lf 95665565057068) (lf 1677910037) (lf 1677910037)) (node (lf 13758980235) (lf 1044959921273897028) (lf 13758980235) (lf 13758980235)) (lf 8389501005) (lf 3441021)) (node (node (lf 92370051022980) (lf 139646433460282) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107619411) (lf 1153042460416114702) (lf 6107619411) (lf 6107619411)) (lf 8389566549) (lf 1144009971319816199))) (node (node (node (lf 1335431) (lf 9060712568) (lf 1335431) (lf 1335431)) (node (lf 1080961229026295952) (lf 1022398488668962828) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14967070935) (lf 1153042462697816112) (lf 14967070935) (lf 14967070935)) (lf 3293461)) (node (node (lf 1215980696489771014) (lf 13691191372) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 5033746499) (lf 1022418281489170468) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 3424599)) (node (node (lf 50031738707987) (lf 139646433263660) (lf 50031738707987) (lf 50031738707987)) (node (lf 114912724033677) (lf 124809469689950) (lf 114912724033677) (lf 114912724033677)) (lf 1958119) (lf 13691297868)) (node (node (lf 3825541159) (lf 9371981929517390020684) (lf 3825541159) (lf 3825541159)) (node (lf 12618104422856248672326) (lf 1153042460818767892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2023639) (lf 981896878013235276))) (node (node (node (lf 1105927) (lf 15033172012) (lf 1105927) (lf 1105927)) (node (lf 12013854871) (lf 140754333827084) (lf 12013854871) (lf 12013854871)) (node (lf 141302345490653) (lf 1153043563551637572) (lf 141302345490653) (lf 141302345490653)) (lf 3359011)) (node (node (lf 9731956877) (lf 131955757547606) (lf 9731956877) (lf 9731956877)) (node (lf 1630279) (lf 1022439172344627238) (lf 1630279) (lf 1630279)) (lf 131957033337000) (lf 3375461)) (node (node (lf 14832328845) (lf 112158508154932) (lf 14832328845) (lf 14832328845)) (node (lf 1071978771065159878) (lf 1153002877862707212) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 141303419314385) (lf 1089636)) (node (node (lf 15637815465) (lf 139646433263700) (lf 15637815465) (lf 15637815465)) (node (lf 123709622509769) (lf 1153049058022850582) (lf 123709622509769) (lf 123709622509769)) (lf 1711436586065690716) (lf 8926298196))) (node (node (node (lf 1253511) (lf 131953073193006) (lf 1253511) (lf 1253511)) (node (lf 34638576050203) (lf 1044959918052671508) (lf 34638576050203) (lf 34638576050203)) (node (lf 8302034753247350751392) (lf 1153049062720471132) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227961)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (node (lf 7047094345) (lf 1022424879901212728) (lf 7047094345) (lf 7047094345)) (lf 1941675) (lf 3359091)) (node (node (lf 158336117121040) (lf 8053882932) (lf 158336117121040) (lf 158336117121040)) (node (lf 12396716473473078722576) (lf 1153049057351761932) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 111830139851395718072385586) (lf 17046741118)) (node (node (lf 26941189349391) (lf 8855446081551400173658) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956933029675210) (lf 1153030366995988512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249067249) (lf 1035945570965700694)))) (node (node (node (node (lf 548871) (lf 139646903238756) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 126452159529060) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 1153030367398641702) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 5033385995) (lf 819258) (lf 5033385995) (lf 5033385995)) (node (lf 1515697) (lf 1022421579755667488) (lf 1515697) (lf 1515697)) (lf 57731273252903) (lf 3490125)) (node (node (lf 3825410069) (lf 123151745187884) (lf 3825410069) (lf 3825410069)) (node (lf 14698504387) (lf 1022438074980466758) (lf 14698504387) (lf 14698504387)) (lf 1957999) (lf 3359103)) (node (node (lf 10846892702916925472774) (lf 8486466156383682871372) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430134419) (lf 6789077440436839301140) (lf 14430134419) (lf 14430134419)) (lf 7852433461) (lf 8926167092))) (node (node (node (lf 1597579) (lf 139647037456504) (lf 1597579) (lf 1597579)) (node (lf 1466515) (lf 1022407284762116108) (lf 1466515) (lf 1466515)) (node (lf 1144037465621479638) (lf 1153042463234687032) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227927)) (node (node (lf 783705509597364358) (lf 14630469716) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8338874188302428700867) (lf 1022431475628900388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129454243881) (lf 3391835)) (node (node (lf 1270064576834265106) (lf 139646433460268) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8707854109071898132676) (lf 17181925592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958063) (lf 688135)) (node (node (lf 7046766629) (lf 1035947767908483156) (lf 7046766629) (lf 7046766629)) (node (lf 119311441748167) (lf 6789122477532624715798) (lf 119311441748167) (lf 119311441748167)) (lf 1693419988264583224) (lf 1080976069815566412))) (node (node (node (lf 581639) (lf 983084) (lf 581639) (lf 581639)) (node (lf 1107989974287270038) (lf 1022413881966198798) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123710025179297) (lf 140751985492038) (lf 123710025179297) (lf 123710025179297)) (lf 3227943)) (node (node (lf 14026940557) (lf 123159932829786) (lf 14026940557) (lf 14026940557)) (node (lf 14430052551) (lf 1022418282294476848) (lf 14430052551) (lf 14430052551)) (lf 892971) (lf 3506533)) (node (node (lf 14832378005) (lf 8053751860) (lf 14832378005) (lf 14832378005)) (node (lf 1071978771065127054) (lf 7674566187574735667212) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 8892402629997261095088) (lf 15435874311)) (node (node (lf 3959791659) (lf 1144040757645852756) (lf 3959791659) (lf 3959791659)) (node (lf 123159866687640) (lf 1153035864151556122) (lf 123159866687640) (lf 123159866687640)) (lf 69826438225983) (lf 131950321729620))) (node (node (node (lf 1253509) (lf 475188) (lf 1253509) (lf 1253509)) (node (lf 11585104749883086422042) (lf 1022413882503069718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9445746396616225063072) (lf 3391803)) (node (node (lf 46732801155093) (lf 1015908) (lf 46732801155093) (lf 46732801155093)) (node (lf 15638012103) (lf 1044959920468590648) (lf 15638012103) (lf 15638012103)) (lf 1859787) (lf 3539315)) (node (node (lf 1319057) (lf 1144040757645852724) (lf 1319057) (lf 1319057)) (node (lf 16174948557) (lf 1153009475066789902) (lf 16174948557) (lf 16174948557)) (lf 2056419) (lf 8925954092)) (node (node (lf 25841409253391) (lf 119854821310554) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956382669815962) (lf 1153043561135718432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371) (lf 1144031962157006934)))) (node (node (node (node (lf 286739) (lf 126452897874022) (lf 286739) (lf 286739)) (node (lf 11216124826914795094032) (lf 139646433460324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825498701915) (lf 1153042462026727462) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 11476787339) (lf 1015866) (lf 11476787339) (lf 11476787339)) (node (lf 2105521) (lf 118757994029088) (lf 2105521) (lf 2105521)) (lf 128108608413863) (lf 3342673)) (node (node (lf 12416393367) (lf 1080976068271767596) (lf 12416393367) (lf 12416393367)) (node (lf 51132727140421) (lf 124809066971216) (lf 51132727140421) (lf 51132727140421)) (lf 8523735143) (lf 3473791)) (node (node (lf 11745419427) (lf 981896877006602316) (lf 11745419427) (lf 11745419427)) (node (lf 46734814781461) (lf 1153009475469443092) (lf 46734814781461) (lf 46734814781461)) (lf 8523800679) (lf 112159112134714))) (node (node (node (lf 106501) (lf 139647037456508) (lf 106501) (lf 106501)) (node (lf 11363716797751741530148) (lf 1022424876948422668) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332689952801) (lf 1153035866567475262) (lf 53332689952801) (lf 53332689952801)) (lf 3195163)) (node (node (lf 3288473615) (lf 16107044948) (lf 3288473615) (lf 3288473615)) (node (lf 55531042086981) (lf 1044959919126413348) (lf 55531042086981) (lf 55531042086981)) (lf 66527500738633) (lf 3318163)) (node (node (lf 119857170497674) (lf 918829989548884014) (lf 119857170497674) (lf 119857170497674)) (node (lf 8707854107422429315212) (lf 140754334482524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510992464) (lf 14630469637)) (node (node (lf 11342766245) (lf 1144034160575987796) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881943) (lf 1153022669743390742) (lf 122610110881943) (lf 122610110881943)) (lf 1007707) (lf 1144026463994478597))) (node (node (node (lf 1630343) (lf 11677417518) (lf 1630343) (lf 1630343)) (node (lf 1515577) (lf 124809066430478) (lf 1515577) (lf 1515577)) (node (lf 141302345474265) (lf 1153042464845299792) (lf 141302345474265) (lf 141302345474265)) (lf 3457325)) (node (node (lf 1204243) (lf 14630715482) (lf 1204243) (lf 1204243)) (node (lf 15503909063) (lf 1022431476434206768) (lf 15503909063) (lf 15503909063)) (lf 811083) (lf 3359083)) (node (node (lf 14832279693) (lf 1144031961552699444) (lf 14832279693) (lf 14832279693)) (node (lf 62127843418185) (lf 1153018271025725452) (lf 62127843418185) (lf 62127843418185)) (lf 974965) (lf 16107044871)) (node (node (lf 3959775243) (lf 139646433460308) (lf 3959775243) (lf 3959775243)) (node (lf 1794139) (lf 1153043560733065242) (lf 1794139) (lf 1794139)) (lf 14093884496544365527102) (lf 9060712532))) (node (node (node (lf 1384593) (lf 14630469684) (lf 1384593) (lf 1384593)) (node (lf 1564847) (lf 124809066496022) (lf 1564847) (lf 1564847)) (lf 811075) (lf 3522875)) (node (node (lf 1237015) (lf 15436054630) (lf 1237015) (lf 1237015)) (node (lf 14564335817) (lf 124809066823742) (lf 14564335817) (lf 14564335817)) (lf 1941613) (lf 3424633)) (node (node (lf 87650737709102135901454371) (lf 139646433460276) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 132505178579145) (lf 1153018271159943182) (lf 132505178579145) (lf 132505178579145)) (lf 1859763) (lf 139646903238700)) (node (node (lf 91277957880799342247591950) (lf 1035947769384976474) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 68725987057755) (lf 8560118002699601379364) (lf 68725987057755) (lf 68725987057755)) (lf 3326211) (lf 119855828107354)))) (node (node (node (node (lf 1335429) (lf 1144040757645852679) (lf 1335429) (lf 1335429)) (node (lf 16174686383) (lf 1144040757646032998) (lf 16174686383) (lf 16174686383)) (node (lf 123710025195735) (lf 8560181059691454447664) (lf 123710025195735) (lf 123710025195735)) (lf 3178773)) (node (node (lf 9887652990688889487364) (lf 119860458373196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 17248428193) (lf 1044959918857977888) (lf 17248428193) (lf 17248428193)) (lf 9076843046387410583718) (lf 3473749)) (node (node (lf 14563942553) (lf 1008926169741606956) (lf 14563942553) (lf 14563942553)) (node (lf 100344827939109294114947140) (lf 140752723771472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114734831) (lf 11678048302)) (node (node (lf 8486285992611741450374) (lf 1080976068271964236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102762974726246480931749908) (lf 1153025968144105492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783959) (lf 8926462010))) (node (node (node (lf 1155205) (lf 13690830892) (lf 1155205) (lf 1155205)) (node (lf 12819308695) (lf 1022438071088152588) (lf 12819308695) (lf 12819308695)) (node (lf 12986944728738600452128) (lf 8560181070686570725444) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211553)) (node (node (lf 5435957261) (lf 119861129461846) (lf 5435957261) (lf 5435957261)) (node (lf 918844288368394372) (lf 1022425978204897318) (lf 918844288368394372) (lf 918844288368394372)) (lf 131957033582760) (lf 3440993)) (node (node (lf 10403094669) (lf 119852807700532) (lf 10403094669) (lf 10403094669)) (node (lf 14966988999) (lf 1152999579327774732) (lf 14966988999) (lf 14966988999)) (lf 13577312604388730732592) (lf 15033171973)) (node (node (lf 11879653541) (lf 1144037459110920276) (lf 11879653541) (lf 11879653541)) (node (lf 8191327264458147414166) (lf 1153035863883120662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329366109) (lf 117656670355540))) (node (node (node (lf 598033) (lf 119858445107246) (lf 598033) (lf 598033)) (node (lf 1405189058262794264) (lf 1022418280415428628) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 141302345474209) (lf 1044957173837004894) (lf 141302345474209) (lf 141302345474209)) (lf 3309873)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (node (lf 5436416071) (lf 1044959919931719728) (lf 5436416071) (lf 5436416071)) (lf 109412288176133264657432618) (lf 3375473)) (node (node (lf 1318945) (lf 1144034160575987764) (lf 1318945) (lf 1318945)) (node (lf 62128917192777) (lf 1044953870201847820) (lf 62128917192777) (lf 62128917192777)) (lf 974931) (lf 1015813)) (node (node (lf 11068532859376786292772) (lf 1035945568885309526) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825608357357961242) (lf 7674638256163890004000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445881521099734106334) (lf 981902375571374166))) (node (node (node (lf 1646761) (lf 983092) (lf 1646761) (lf 1646761)) (node (lf 1564857) (lf 1022424877887946778) (lf 1564857) (lf 1564857)) (lf 1859747) (lf 3227973)) (node (node (lf 14429659287) (lf 139654083887216) (lf 14429659287) (lf 14429659287)) (node (lf 6107537483) (lf 1022431477776384068) (lf 6107537483) (lf 6107537483)) (lf 7584194605) (lf 3219847)) (node (node (lf 29140078370853) (lf 119855089664058) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839167571) (lf 1153030365788028942) (lf 5839167571) (lf 5839167571)) (lf 8121131109) (lf 95666572001326)) (node (node (lf 105015240155279) (lf 1144034160576233562) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332555767885) (lf 1153030367264423972) (lf 53332555767885) (lf 53332555767885)) (lf 3178761) (lf 123154363023456))))) (node (node (node (node (node (lf 155653) (lf 8926462052) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 1035951067919859808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709890977997) (lf 1153018272770555942) (lf 123709890977997) (lf 123709890977997)) (lf 3326217)) (node (node (lf 1812062219) (lf 14362001466) (lf 1812062219) (lf 1812062219)) (node (lf 17248542905) (lf 1022408385615937568) (lf 17248542905) (lf 17248542905)) (lf 107598678076771388835266596) (lf 3293511)) (node (node (lf 2214797335) (lf 95665833492524) (lf 2214797335) (lf 2214797335)) (node (lf 1663171) (lf 140752723673156) (lf 1663171) (lf 1663171)) (lf 8389500973) (lf 3473789)) (node (node (lf 92370051022980) (lf 981896874993287244) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107586579) (lf 1153043559927758862) (lf 6107586579) (lf 6107586579)) (lf 8389566517) (lf 1144009971924451374))) (node (node (node (lf 1597575) (lf 139646433427461) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1022399588180606988) (lf 1466419) (lf 1466419)) (node (lf 140202699612375) (lf 1153043562209460272) (lf 140202699612375) (lf 140202699612375)) (lf 3326229)) (node (node (lf 9961448974183116652550) (lf 13691224140) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 13356277955) (lf 1022421580024102948) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 3473751)) (node (node (lf 50031738707979) (lf 1144040757645852716) (lf 50031738707979) (lf 50031738707979)) (node (lf 121510062301325) (lf 127558584303720) (lf 121510062301325) (lf 121510062301325)) (lf 16040911023) (lf 13691314252)) (node (node (lf 7046766631) (lf 1080976068808933452) (lf 7046766631) (lf 7046766631)) (node (lf 12617996332616565440534) (lf 1153043560330412052) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 66528440295481) (lf 1008918475777507404))) (node (node (node (lf 122887) (lf 819244) (lf 122887) (lf 122887)) (node (lf 16577454231) (lf 1022405085873045518) (lf 16577454231) (lf 16577454231)) (node (lf 123710025212065) (lf 1153049061109858372) (lf 123710025212065) (lf 123710025212065)) (lf 3195173)) (node (node (lf 10805715087) (lf 14362280022) (lf 10805715087) (lf 10805715087)) (node (lf 12027664485213765386246) (lf 1044959919260631078) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 909421) (lf 3391845)) (node (node (lf 1810587) (lf 1144026463994478644) (lf 1810587) (lf 1810587)) (node (lf 999913480043151502) (lf 1153003977374351372) (lf 999913480043151502) (lf 999913480043151502)) (lf 132506789224625) (lf 1106020)) (node (node (lf 15637881001) (lf 1080990361923141716) (lf 15637881001) (lf 15637881001)) (node (lf 123709622509721) (lf 1153009475872096282) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050675347548) (lf 9060515924))) (node (node (node (lf 1384583) (lf 11677925422) (lf 1384583) (lf 1384583)) (node (lf 32439015923739) (lf 140752723279892) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 1153049062854688862) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277113)) (node (node (lf 14161207443) (lf 15435874404) (lf 14161207443) (lf 14161207443)) (node (lf 13490512069) (lf 1022431476971077688) (lf 13490512069) (lf 13490512069)) (lf 1958115) (lf 3391859)) (node (node (lf 1297089471455625232) (lf 139646433263668) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 101553901350691461164236816) (lf 1153002877996924942) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023651) (lf 17046683655)) (node (node (lf 34637904994343) (lf 1008926171620704346) (lf 34637904994343) (lf 34637904994343)) (node (lf 9224371956933029675162) (lf 1153035864554209312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249067233) (lf 1080981567373705302)))) (node (node (node (node (lf 155659) (lf 1080990363332509798) (lf 155659) (lf 155659)) (node (lf 62125695688749) (lf 1144040757645852772) (lf 62125695688749) (lf 62125695688749)) (node (lf 123160135155916) (lf 1153035864956862502) (lf 123160135155916) (lf 123160135155916)) (lf 3293453)) (node (node (lf 9597722763) (lf 15435874362) (lf 9597722763) (lf 9597722763)) (node (lf 1515681) (lf 1022424878290599968) (lf 1515681) (lf 1515681)) (lf 108203214782563847118798918) (lf 3211601)) (node (node (lf 3825475609) (lf 139646432870444) (lf 3825475609) (lf 3825475609)) (node (lf 14698504331) (lf 1022439174492110918) (lf 14698504331) (lf 14698504331)) (lf 7584211047) (lf 3383707)) (node (node (lf 10847144904496058220550) (lf 8265123241897275113548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698569923) (lf 1153003977911222292) (lf 14698569923) (lf 14698569923)) (lf 8523817079) (lf 126452763508788))) (node (node (node (lf 1335443) (lf 139646433460229) (lf 1335443) (lf 1335443)) (node (lf 31339638579237) (lf 1022408384273760268) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843297) (lf 1153043562746331192) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 1187857) (lf 15033172052) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 124809066610724) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 3473755)) (node (node (lf 1270064576834265098) (lf 981880382318608430) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8117504253868195217548) (lf 1022439175968505948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385) (lf 1106004)) (node (node (lf 3825606697) (lf 1080983764853276756) (lf 3825606697) (lf 3825606697)) (node (lf 119311441748119) (lf 1153009475603660822) (lf 119311441748119) (lf 119311441748119)) (lf 1693419988130267192) (lf 112159112495180))) (node (node (node (lf 1171591) (lf 1015852) (lf 1171591) (lf 1171591)) (node (lf 1107986675349635222) (lf 1022424877082640398) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 141302345490641) (lf 1153043563685855302) (lf 141302345490641) (lf 141302345490641)) (lf 3309863)) (node (node (lf 14027071633) (lf 14630551642) (lf 14027071633) (lf 14027071633)) (node (lf 14430036163) (lf 1022421580829409328) (lf 14430036163) (lf 14430036163)) (lf 909411) (lf 3359079)) (node (node (lf 1319053) (lf 8322187316) (lf 1319053) (lf 1319053)) (node (lf 1071978770662473870) (lf 1153009474932572172) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9445818464107209818288) (lf 15436144742)) (node (node (lf 3959808043) (lf 131949449314388) (lf 3959808043) (lf 3959808043)) (node (lf 119311374549144) (lf 1044953871141371930) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529118) (lf 8926462036))) (node (node (node (lf 1384581) (lf 13690830900) (lf 1384581) (lf 1384581)) (node (lf 1564735) (lf 1022418280549646358) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3440955)) (node (node (lf 10182836929063844724740) (lf 17046683748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14027399365) (lf 140752723574840) (lf 14027399365) (lf 14027399365)) (lf 1859755) (lf 3252619)) (node (node (lf 15100813457) (lf 131949449314356) (lf 15100813457) (lf 15100813457)) (node (lf 15101206729) (lf 1153011674090078222) (lf 15101206729) (lf 15101206729)) (lf 2056403) (lf 8926167084)) (node (node (lf 34637770711055) (lf 119855089746010) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810525) (lf 1153049058693939232) (lf 1810525) (lf 1810525)) (lf 3195139) (lf 1008926172358901850)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897906790) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702697) (lf 1080990362728530022) (lf 11879702697) (lf 11879702697)) (node (lf 69825498701911) (lf 8560118009296671146032) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 13624270987) (lf 17046683706) (lf 13624270987) (lf 13624270987)) (node (lf 2105505) (lf 124809066577952) (lf 2105505) (lf 2105505)) (lf 9076870068535266394310) (lf 3375445)) (node (node (lf 14563877015) (lf 1144026463994478636) (lf 14563877015) (lf 14563877015)) (node (lf 44535388872717) (lf 990906273875329104) (lf 44535388872717) (lf 44535388872717)) (lf 7449927727) (lf 3539327)) (node (node (lf 127005338427555) (lf 981896877275037772) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132995510293) (lf 1153018271562596372) (lf 51132995510293) (lf 51132995510293)) (lf 8523800663) (lf 8926167098))) (node (node (node (lf 172037) (lf 11677319212) (lf 172037) (lf 172037)) (node (lf 11363716796102272647188) (lf 1022425976460066828) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332555735073) (lf 990910678028746814) (lf 53332555735073) (lf 53332555735073)) (lf 3244315)) (node (node (lf 5435957263) (lf 983124) (lf 5435957263) (lf 5435957263)) (node (lf 97926090784102505085681668) (lf 140752723410980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500738601) (lf 3342687)) (node (node (lf 10805797013) (lf 981880384332185646) (lf 10805797013) (lf 10805797013)) (node (lf 8707854109071898083468) (lf 1044959923018727518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992432) (lf 14630821978)) (node (node (lf 11879653543) (lf 123152013983828) (lf 11879653543) (lf 11879653543)) (node (lf 119311441649815) (lf 1153025968278323222) (lf 119311441649815) (lf 119311441649815)) (lf 1007675) (lf 1144026464464650316))) (node (node (node (lf 139271) (lf 112161863598126) (lf 139271) (lf 139271)) (node (lf 66524279119913) (lf 1044959917650018318) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890961569) (lf 1153043564356943952) (lf 123709890961569) (lf 123709890961569)) (lf 3522861)) (node (node (lf 1543675923) (lf 14630748250) (lf 1543675923) (lf 1543675923)) (node (lf 8486466154191170060422) (lf 124809066709040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811051) (lf 3391851)) (node (node (lf 1810581) (lf 1008926169741606964) (lf 1810581) (lf 1810581)) (node (lf 62128917192781) (lf 1153022669072302092) (lf 62128917192781) (lf 62128917192781)) (lf 958547) (lf 16107233392)) (node (node (lf 11745452195) (lf 8265123247394833252438) (lf 11745452195) (lf 11745452195)) (node (lf 52233044189211) (lf 1153049058291286042) (lf 52233044189211) (lf 52233044189211)) (lf 115457101795695841518534718) (lf 139646903238740))) (node (node (node (lf 1646737) (lf 15033172020) (lf 1646737) (lf 1646737)) (node (lf 2089151) (lf 1022438071759241238) (lf 2089151) (lf 2089151)) (lf 811043) (lf 3309887)) (node (node (lf 1252013892092182534) (lf 139653412798566) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 15638077641) (lf 1044959920871243838) (lf 15638077641) (lf 15638077641)) (lf 7584194661) (lf 3449251)) (node (node (lf 11208532131) (lf 1144026463994478650) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353741) (lf 1153022669206519822) (lf 132506252353741) (lf 132506252353741)) (lf 1728691) (lf 139646432804871)) (node (node (lf 97318524510351) (lf 9371981937213971415130) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133398294605) (lf 972881984123027492) (lf 51133398294605) (lf 51133398294605)) (lf 3416479) (lf 119855828140122)))) (node (node (node (node (lf 1597573) (lf 1144040758250029158) (lf 1597573) (lf 1597573)) (node (lf 132503030849681) (lf 139646433460344) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101321435) (lf 1153030368069730352) (lf 15101321435) (lf 15101321435)) (lf 3195157)) (node (node (lf 9887797105876965343236) (lf 123158993305676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1153025970560958624) (lf 140752723378208) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 9076870067985174806694) (lf 3490133)) (node (node (lf 14564139161) (lf 119853479051308) (lf 14564139161) (lf 14564139161)) (node (lf 100344827939109294114947084) (lf 140754334384208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974511) (lf 1089588)) (node (node (lf 1384489) (lf 112158239916108) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 1153035863748902932) (lf 1761367) (lf 1761367)) (lf 2089207) (lf 139646903238714))) (node (node (node (lf 1220741) (lf 688172) (lf 1220741) (lf 1220741)) (node (lf 12416508055) (lf 1022439170599796748) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401323032608) (lf 1153030369411907652) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244321)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (node (lf 109964384813188) (lf 1022431475763118118) (lf 109964384813188) (lf 109964384813188)) (lf 1080992019110232232) (lf 3473761)) (node (node (lf 1269909) (lf 8321974324) (lf 1269909) (lf 1269909)) (node (lf 14027382927) (lf 5682263784414951669772) (lf 14027382927) (lf 14027382927)) (lf 132507191877809) (lf 15033475168)) (node (node (lf 12416524453) (lf 126450683117652) (lf 12416524453) (lf 12416524453)) (node (lf 9076798002144061571222) (lf 140751985098774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347548) (lf 117656804573268))) (node (node (node (lf 335897) (lf 123156980039726) (lf 335897) (lf 335897)) (node (lf 1515689) (lf 1022424877485293588) (lf 1515689) (lf 1515689)) (node (lf 141302345441489) (lf 140752388292702) (lf 141302345441489) (lf 141302345441489)) (lf 3375413)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (node (lf 7047028807) (lf 140752723509296) (lf 7047028807) (lf 7047028807)) (lf 1958125) (lf 3408241)) (node (node (lf 158331889188880) (lf 1080987063388209204) (lf 158331889188880) (lf 158331889188880)) (node (lf 62128917192721) (lf 140751985016844) (lf 62128917192721) (lf 62128917192721)) (lf 974899) (lf 1089660)) (node (node (lf 11068532859376786292748) (lf 117656066490454) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 104576584825608357357895706) (lf 1153018272367902752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445881521099734106302) (lf 1008923973335646294))) (node (node (node (lf 7379454317793767374980) (lf 1015860) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1564849) (lf 1022425977399590938) (lf 1564849) (lf 1564849)) (lf 57731139018789) (lf 3342661)) (node (node (lf 14429642899) (lf 1015928) (lf 14429642899) (lf 14429642899)) (node (lf 6107521035) (lf 124809066872900) (lf 6107521035) (lf 6107521035)) (lf 8389501029) (lf 3375485)) (node (node (lf 55528894341157) (lf 1080987063388209210) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 1153035863346249742) (lf 6107603027) (lf 6107603027)) (lf 8121131093) (lf 95666438078510)) (node (node (lf 131403519221903) (lf 1144034160576266330) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057749) (lf 1153035864822644772) (lf 68725987057749) (lf 68725987057749)) (lf 3211529) (lf 126452763508836))))) (node (node (node (node (node (lf 90119) (lf 8926494820) (lf 90119) (lf 90119)) (node (lf 8781505959783715618958) (lf 9371981940512506298464) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101305051) (lf 8560118003799113007142) (lf 15101305051) (lf 15101305051)) (lf 3178765)) (node (node (lf 5033287691) (lf 14630469690) (lf 5033287691) (lf 5033287691)) (node (lf 12819243169) (lf 1022413883174158368) (lf 12819243169) (lf 12819243169)) (lf 1892455) (lf 3342663)) (node (node (lf 3825410071) (lf 1144009971319816236) (lf 3825410071) (lf 3825410071)) (node (lf 1794251) (lf 140754334285892) (lf 1794251) (lf 1794251)) (lf 7315497005) (lf 3506557)) (node (node (lf 11074289796) (lf 1008918473160163404) (lf 11074289796) (lf 11074289796)) (node (lf 14698602707) (lf 1153049057485979662) (lf 14698602707) (lf 14698602707)) (lf 7852564565) (lf 8925954100))) (node (node (node (lf 1204363) (lf 139646903238776) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 1022401787203895308) (lf 3959857203) (lf 3959857203)) (node (lf 17114587355) (lf 1153049059767681072) (lf 17114587355) (lf 17114587355)) (lf 3162391)) (node (node (lf 1215997189231337478) (lf 139651667968076) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 13624713411) (lf 1022424878559035428) (lf 13624713411) (lf 13624713411)) (lf 57731273498665) (lf 3490135)) (node (node (lf 1270046982567772170) (lf 131949717749804) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 130306155323533) (lf 17181638755) (lf 130306155323533) (lf 130306155323533)) (lf 2089199) (lf 688133)) (node (node (lf 3288670245) (lf 1144026463994839116) (lf 3288670245) (lf 3288670245)) (node (lf 12618104422856248672278) (lf 1153049057888632852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1693419988264583272) (lf 1035940073407561804))) (node (node (node (lf 188423) (lf 15435874348) (lf 188423) (lf 188423)) (node (lf 855785096216887446) (lf 1022407284896333838) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025179345) (lf 1153035867104346182) (lf 123710025179345) (lf 123710025179345)) (lf 3260709)) (node (node (lf 11879456911) (lf 14362312790) (lf 11879456911) (lf 11879456911)) (node (lf 12027736542807803314182) (lf 140748629237798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 893027) (lf 3424613)) (node (node (lf 10805747853) (lf 117653516222516) (lf 10805747853) (lf 10805747853)) (node (lf 1071971074081079438) (lf 1153006176397639692) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9445818464107210014928) (lf 15435874309)) (node (node (lf 1400875) (lf 126451891093588) (lf 1400875) (lf 1400875)) (node (lf 123159866687688) (lf 1153018271965249562) (lf 123159866687688) (lf 123159866687688)) (lf 2089087) (lf 126452763508820))) (node (node (node (lf 1646727) (lf 11677958190) (lf 1646727) (lf 1646727)) (node (lf 11585104751532957909034) (lf 1022405086409916438) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9445746397716005126304) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 16107044964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14027399367) (lf 124809066774584) (lf 14027399367) (lf 14027399367)) (lf 1958091) (lf 3424627)) (node (node (lf 1297089471455625232) (lf 1080990361923141684) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027432137) (lf 1153003977508569102) (lf 14027432137) (lf 14027432137)) (lf 2023635) (lf 17046757502)) (node (node (lf 26941189316623) (lf 1035947767908565082) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029609626) (lf 140751985180704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248952545) (lf 117656804851798)))) (node (node (node (node (lf 286731) (lf 1080990363466727526) (lf 286731) (lf 286731)) (node (lf 11215841098488869093392) (lf 8322482276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 999917875672891430) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 10403029131) (lf 16107044922) (lf 10403029131) (lf 10403029131)) (node (lf 2105529) (lf 1022425977802244128) (lf 2105529) (lf 2105529)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 10268893333) (lf 8053538860) (lf 10268893333) (lf 10268893333)) (node (lf 1679437) (lf 1044959921408114758) (lf 1679437) (lf 1679437)) (lf 8523751535) (lf 3408255)) (node (node (lf 10847144907794660253702) (lf 981896875664425036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698569875) (lf 6789122476433113088020) (lf 14698569875) (lf 14698569875)) (lf 8121147495) (lf 8926462004))) (node (node (node (lf 1597587) (lf 139646903238780) (lf 1597587) (lf 1597587)) (node (lf 31339638579221) (lf 1022413881831981068) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332690051153) (lf 1153029269497610302) (lf 53332690051153) (lf 53332690051153)) (lf 3293463)) (node (node (lf 1140973581) (lf 819284) (lf 1140973581) (lf 1140973581)) (node (lf 55531042021443) (lf 1022438072698765348) (lf 55531042021443) (lf 55531042021443)) (lf 62129454227529) (lf 3490139)) (node (node (lf 14698111123) (lf 95665833541678) (lf 14698111123) (lf 14698111123)) (node (lf 8707800064226900869260) (lf 1044959922884509788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722499121) (lf 14362386518)) (node (node (lf 7046832169) (lf 119854821228628) (lf 7046832169) (lf 7046832169)) (node (lf 122610110881991) (lf 1153012774138593302) (lf 122610110881991) (lf 122610110881991)) (lf 1024123) (lf 112159246712908))) (node (node (node (lf 1237127) (lf 17046683692) (lf 1237127) (lf 1237127)) (node (lf 1107989974287171734) (lf 1022425976594284558) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025113761) (lf 1153049061244076102) (lf 123710025113761) (lf 123710025113761)) (lf 3375405)) (node (node (lf 14027202705) (lf 126458467762266) (lf 14027202705) (lf 14027202705)) (node (lf 15503777987) (lf 1022424879364341808) (lf 15503777987) (lf 15503777987)) (lf 909387) (lf 3408231)) (node (node (lf 1810593) (lf 139646433132596) (lf 1810593) (lf 1810593)) (node (lf 1712209) (lf 1153011673955860492) (lf 1712209) (lf 1712209)) (lf 9445818464106941382832) (lf 16107044869)) (node (node (lf 3154468875) (lf 131949717749844) (lf 3154468875) (lf 3154468875)) (node (lf 1008925627905540248) (lf 140751985131546) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14093884496544902529086) (lf 9060679764))) (node (node (node (lf 1646725) (lf 688180) (lf 1646725) (lf 1646725)) (node (lf 69823216705583) (lf 1022424877619511318) (lf 69823216705583) (lf 69823216705583)) (lf 827491) (lf 3473723)) (node (node (lf 10182981044251920580612) (lf 131956831289446) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14564270277) (lf 1022424880303865918) (lf 14564270277) (lf 14564270277)) (lf 1663147) (lf 3375481)) (node (node (lf 1843361) (lf 131949717749812) (lf 1843361) (lf 1843361)) (node (lf 16175079633) (lf 7305658328797149446158) (lf 16175079633) (lf 16175079633)) (lf 2056371) (lf 8926461996)) (node (node (lf 61026049777679) (lf 8855473103149164445786) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332555817045) (lf 6789194542823244169252) (lf 53332555817045) (lf 53332555817045)) (lf 3227907) (lf 1035947770123173978)))) (node (node (node (node (lf 1138821) (lf 1144040757645852677) (lf 1138821) (lf 1138821)) (node (lf 132503030849705) (lf 126452159676518) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825364451415) (lf 1153022671488221232) (lf 69825364451415) (lf 69825364451415)) (lf 3260687)) (node (node (lf 7453250302387237781643) (lf 13690896460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416589985) (lf 1022438072430329888) (lf 12416589985) (lf 12416589985)) (lf 9076870068535266394278) (lf 3391829)) (node (node (lf 10805780629) (lf 8322187308) (lf 10805780629) (lf 10805780629)) (node (lf 51132727140365) (lf 1022438075651555408) (lf 51132727140365) (lf 51132727140365)) (lf 8523735087) (lf 1089580)) (node (node (lf 15503515811) (lf 1008918475039309900) (lf 15503515811) (lf 15503515811)) (node (lf 12544308438262509879364) (lf 972878684514353172) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986798679) (lf 8926298170))) (node (node (node (lf 303109) (lf 426028) (lf 303109) (lf 303109)) (node (lf 12416606359) (lf 1022431474018287628) (lf 12416606359) (lf 12416606359)) (node (lf 1585320401457348688) (lf 1044953873557291070) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277083)) (node (node (lf 2214731789) (lf 1015892) (lf 2214731789) (lf 2214731789)) (node (lf 97926681079912863791333380) (lf 1022413883576811558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642281) (lf 3375457)) (node (node (lf 10805797005) (lf 95665565499438) (lf 10805797005) (lf 10805797005)) (node (lf 14966989003) (lf 140752723886174) (lf 14966989003) (lf 14966989003)) (lf 13577312605488510795824) (lf 14630469639)) (node (node (lf 12416524455) (lf 1035951066443415636) (lf 12416524455) (lf 12416524455)) (node (lf 135804250415255) (lf 8560172038198548529174) (lf 135804250415255) (lf 135804250415255)) (lf 2089211) (lf 1144026463994478599))) (node (node (node (lf 204817) (lf 11677630510) (lf 204817) (lf 204817)) (node (lf 66524279119897) (lf 1022405086275698708) (lf 66524279119897) (lf 66524279119897)) (node (lf 141302345474257) (lf 1153049061915164752) (lf 141302345474257) (lf 141302345474257)) (lf 3457327)) (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (node (lf 1646665) (lf 1022438073504071728) (lf 1646665) (lf 1646665)) (lf 1007659) (lf 3457387)) (node (node (lf 1810573) (lf 119854821228596) (lf 1810573) (lf 1810573)) (node (lf 53331750395921) (lf 1153030365653811212) (lf 53331750395921) (lf 53331750395921)) (lf 958515) (lf 1089656)) (node (node (lf 11745452171) (lf 8486511197877514797142) (lf 11745452171) (lf 11745452171)) (node (lf 50033349713947) (lf 1153011675298037792) (lf 50033349713947) (lf 50033349713947)) (lf 141304358887647) (lf 139646433132551))) (node (node (node (lf 1384601) (lf 15435874356) (lf 1384601) (lf 1384601)) (node (lf 17114325167) (lf 1044959918186889238) (lf 17114325167) (lf 17114325167)) (lf 1892579) (lf 3350935)) (node (node (lf 10256777027746147745798) (lf 16107110512) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 15638143177) (lf 140750239850558) (lf 15638143177) (lf 15638143177)) (lf 8389533805) (lf 3473785)) (node (node (lf 12013838499) (lf 139646433132602) (lf 12013838499) (lf 12013838499)) (node (lf 8855446076609772716176) (lf 1153025967741452302) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1126035161941164210) (lf 918829990421299246)) (node (node (lf 105015240155303) (lf 1080983765658763354) (lf 105015240155303) (lf 105015240155303)) (node (lf 68725718605909) (lf 1153025969217847332) (lf 68725718605909) (lf 68725718605909)) (lf 3514795) (lf 1144034161180262490)))) (node (node (node (node (lf 1138823) (lf 131950456045680) (lf 1138823) (lf 1138823)) (node (lf 16174686377) (lf 127558583541864) (lf 16174686377) (lf 16174686377)) (node (lf 15101321431) (lf 1153035865627951152) (lf 15101321431) (lf 15101321431)) (lf 3227925)) (node (node (lf 13758472331) (lf 126457528238156) (lf 13758472331) (lf 13758472331)) (node (lf 1597507) (lf 1022408385884373028) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3359063)) (node (node (lf 7969822190145161576596) (lf 1080987063388209196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100344827939107644646129676) (lf 120960775381084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175194287) (lf 1089594)) (node (node (lf 2751782949) (lf 8855473095452583051340) (lf 2751782949) (lf 2751782949)) (node (lf 52232641470535) (lf 1044953870738718740) (lf 52232641470535) (lf 52232641470535)) (lf 16577781975) (lf 112159246417996))) (node (node (node (lf 1351813) (lf 14362001452) (lf 1351813) (lf 1351813)) (node (lf 16577405079) (lf 1044959917515800588) (lf 16577405079) (lf 16577405079)) (node (lf 123710025212121) (lf 1044953873959944260) (lf 123710025212121) (lf 123710025212121)) (lf 3277089)) (node (node (lf 5436088337) (lf 14362116182) (lf 5436088337) (lf 5436088337)) (node (lf 112163408068740) (lf 124809066627110) (lf 112163408068740) (lf 112163408068740)) (lf 128108541313192) (lf 3490145)) (node (node (lf 14832328853) (lf 112155823800372) (lf 14832328853) (lf 14832328853)) (node (lf 14966988943) (lf 6051198665889813790732) (lf 14966988943) (lf 14966988943)) (lf 132507057856721) (lf 15033171975)) (node (node (lf 15637749925) (lf 131948912345172) (lf 15637749925) (lf 15637749925)) (node (lf 9076798002144061472918) (lf 1153042460952985622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065756268) (lf 119855827861588))) (node (node (node (lf 79791760605869320014184452) (lf 11677761582) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1515673) (lf 124809066479636) (lf 1515673) (lf 1515673)) (node (lf 123709622460577) (lf 140753059381352) (lf 123709622460577) (lf 123709622460577)) (lf 3424565)) (node (node (lf 14161191059) (lf 15033368672) (lf 14161191059) (lf 14161191059)) (node (lf 5436416069) (lf 140754334122032) (lf 5436416069) (lf 5436416069)) (lf 1941731) (lf 3457393)) (node (node (lf 1297089471455625232) (lf 126450683117620) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12396644407632368042000) (lf 1153042460281896972) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 811091) (lf 1015815)) (node (node (lf 11068532857727317475340) (lf 1035945570093285462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584816600607743361050) (lf 972878685319659552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445881521099197104318) (lf 117656670470230))) (node (node (node (lf 1138699) (lf 17046683700) (lf 1138699) (lf 1138699)) (node (lf 1564833) (lf 124809066528794) (lf 1564833) (lf 1564833)) (lf 64328208785445) (lf 3162439)) (node (node (lf 963853893275631750) (lf 17046683768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1679563) (lf 1022438074846249028) (lf 1679563) (lf 1679563)) (lf 7315693645) (lf 3391869)) (node (node (lf 88253503491431971867082756) (lf 1144046255204073530) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704933443) (lf 1044953870336065550) (lf 5704933443) (lf 5704933443)) (lf 8121131061) (lf 95666572296238)) (node (node (lf 7010555477762724118670) (lf 1035951066443448416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 68725987057741) (lf 1153043561404153892) (lf 68725987057741) (lf 68725987057741)) (lf 3227913) (lf 126452897726564))))) (node (node (node (node (node (lf 155655) (lf 9060712548) (lf 155655) (lf 155655)) (node (lf 8781505959233624260750) (lf 126451891093604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853197) (lf 1153025969352065062) (lf 14832853197) (lf 14832853197)) (lf 3195149)) (node (node (lf 2885902347) (lf 15033172026) (lf 2885902347) (lf 2885902347)) (node (lf 17248542897) (lf 1022418281220735008) (lf 17248542897) (lf 17248542897)) (lf 65427989127207) (lf 3457357)) (node (node (lf 2214797333) (lf 119852807651372) (lf 2214797333) (lf 2214797333)) (node (lf 1663115) (lf 124809066889286) (lf 1663115) (lf 1663115)) (lf 16175177933) (lf 3539325)) (node (node (lf 1368103) (lf 112158508220492) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 5903633724897170210836) (lf 14430134467) (lf 14430134467)) (lf 7852564533) (lf 112159112134708))) (node (node (node (lf 1335435) (lf 139646433427463) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1022405085738827788) (lf 1466531) (lf 1466531)) (node (lf 17114587351) (lf 1153035866164822072) (lf 17114587351) (lf 17114587351)) (lf 3211543)) (node (node (lf 11745222795) (lf 14362001492) (lf 11745222795) (lf 11745222795)) (node (lf 14161600707) (lf 1022425978070679588) (lf 14161600707) (lf 14161600707)) (lf 66528037642343) (lf 3359067)) (node (node (lf 1270064574753816586) (lf 139646433427500) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 121509793800333) (lf 17181728984) (lf 121509793800333) (lf 121509793800333)) (lf 17114718383) (lf 1089620)) (node (node (lf 3825541157) (lf 1008926169741606996) (lf 3825541157) (lf 3825541157)) (node (lf 12618104419007622332438) (lf 1153006177068728342) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872496543863466164280) (lf 1035940073541779532))) (node (node (node (lf 319495) (lf 16107044908) (lf 319495) (lf 319495)) (node (lf 1107989974287270054) (lf 1022408384407977998) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 141302345490649) (lf 999917877820375110) (lf 141302345490649) (lf 141302345490649)) (lf 3211559)) (node (node (lf 14026940559) (lf 139652339056726) (lf 14026940559) (lf 14026940559)) (node (lf 98531217821732469624815622) (lf 140752723427366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893003) (lf 3457381)) (node (node (lf 1319061) (lf 6711574580) (lf 1319061) (lf 1319061)) (node (lf 1071978771065159822) (lf 6493974566855176880140) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9445818464107210014896) (lf 15436128358)) (node (node (lf 3154485291) (lf 126452159529044) (lf 3154485291) (lf 3154485291)) (node (lf 1008925627905540248) (lf 1153030366593335322) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 69826975096895) (lf 126452897726548))) (node (node (node (lf 1187973) (lf 139649654702126) (lf 1187973) (lf 1187973)) (node (lf 11585104751532957843482) (lf 1022408384944848918) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9445746397715736690848) (lf 3359035)) (node (node (lf 1220629) (lf 983140) (lf 1220629) (lf 1220629)) (node (lf 14564270279) (lf 1022438074040942648) (lf 14564270279) (lf 14564270279)) (lf 1958059) (lf 3473779)) (node (node (lf 15100813465) (lf 126451891093556) (lf 15100813465) (lf 15100813465)) (node (lf 15101206733) (lf 1153006176531857422) (lf 15101206733) (lf 15101206733)) (lf 2023603) (lf 95666437472300)) (node (node (lf 34637904994319) (lf 1080983764853358682) (lf 34637904994319) (lf 34637904994319)) (node (lf 9224362949183415074970) (lf 1153042461624074272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304291786976) (lf 117656804884566)))) (node (node (node (node (lf 548875) (lf 126452763656294) (lf 548875) (lf 548875)) (node (lf 91882494582086001678942224) (lf 139646433427556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690034775) (lf 140751985229862) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 10403045515) (lf 983098) (lf 10403045515) (lf 10403045515)) (node (lf 1450145) (lf 1022431475360464928) (lf 1450145) (lf 1450145)) (lf 108203214782563297027211302) (lf 3260753)) (node (node (lf 10805780631) (lf 139646432919596) (lf 10805780631) (lf 10805780631)) (node (lf 51132458688581) (lf 140752723689542) (lf 51132458688581) (lf 51132458688581)) (lf 7584210991) (lf 3441023)) (node (node (lf 11745435815) (lf 8486484170782192386124) (lf 11745435815) (lf 11745435815)) (node (lf 981902380672499858) (lf 972865490374623252) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147479) (lf 139646903238708))) (node (node (node (lf 7158066364012550996100) (lf 139646433460231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 1022418279878557708) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690051105) (lf 1153030369009254462) (lf 53332690051105) (lf 53332690051105)) (lf 3162395)) (node (node (lf 2214731791) (lf 15435874388) (lf 2214731791) (lf 2214731791)) (node (lf 46734412161093) (lf 1022439172210409508) (lf 46734412161093) (lf 46734412161093)) (lf 62129454227497) (lf 3195229)) (node (node (lf 14698111115) (lf 1144009971319914542) (lf 14698111115) (lf 14698111115)) (node (lf 8707854109071898132620) (lf 140752723869788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454063665) (lf 14362402902)) (node (node (lf 7046897705) (lf 119855089664084) (lf 7046897705) (lf 7046897705)) (node (lf 135804653084887) (lf 1153018271696814102) (lf 135804653084887) (lf 135804653084887)) (lf 1040507) (lf 112159246745676))) (node (node (node (lf 1368199) (lf 11677368366) (lf 1368199) (lf 1368199)) (node (lf 1107989973884518550) (lf 1022431474152505358) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709890961617) (lf 140751985573968) (lf 123709890961617) (lf 123709890961617)) (lf 3440941)) (node (node (lf 7674638256168252850316) (lf 131956025983066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 127008023044291) (lf 1022425978875985968) (lf 127008023044291) (lf 127008023044291)) (lf 909355) (lf 3457383)) (node (node (lf 1220749) (lf 117656066375732) (lf 1220749) (lf 1220749)) (node (lf 53331750395977) (lf 7674638245168773726220) (lf 53331750395977) (lf 53331750395977)) (lf 9445818463007429755056) (lf 16107217008)) (node (node (lf 3959775267) (lf 139646433427540) (lf 3959775267) (lf 3959775267)) (node (lf 123159866572952) (lf 1153042461221421082) (lf 123159866572952) (lf 123159866572952)) (lf 14093884496544902398014) (lf 8926494804))) (node (node (node (lf 1253521) (lf 14362001460) (lf 1253521) (lf 1253521)) (node (lf 174830805049390) (lf 1022425977131155478) (lf 174830805049390) (lf 174830805049390)) (lf 843875) (lf 3506491)) (node (node (lf 83572884127876) (lf 15436021862) (lf 83572884127876) (lf 83572884127876)) (node (lf 15638012101) (lf 118760007295038) (lf 15638012101) (lf 15638012101)) (lf 9224444023323630321834) (lf 3408249)) (node (node (lf 2617548835) (lf 139646433427508) (lf 2617548835) (lf 2617548835)) (node (lf 15101206673) (lf 1153012773601722382) (lf 15101206673) (lf 15101206673)) (lf 1859795) (lf 139646432804869)) (node (node (lf 91277957943850287122169894) (lf 1035947769116541018) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332555817037) (lf 8560081973902582349860) (lf 53332555817037) (lf 53332555817037)) (lf 3260675) (lf 1080983766396960858)))) (node (node (node (node (lf 1204357) (lf 1144040758115811430) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 1144040757646000230) (lf 11879702673) (lf 11879702673)) (node (lf 1576312652513886294) (lf 1153029268558086192) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3326223)) (node (node (lf 1155085) (lf 117661435084876) (lf 1155085) (lf 1155085)) (node (lf 17248493745) (lf 1022439171941974048) (lf 17248493745) (lf 17248493745)) (lf 8781695141208057757862) (lf 3424597)) (node (node (lf 14563877013) (lf 139646433132588) (lf 14563877013) (lf 14563877013)) (node (lf 51132458639373) (lf 1044959922079203408) (lf 51132458639373) (lf 51132458639373)) (lf 16175194343) (lf 11678031918)) (node (node (lf 15503581351) (lf 1035940071327170636) (lf 15503581351) (lf 15503581351)) (node (lf 12544308438262509879316) (lf 1153022669609173012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114783975) (lf 131950321729594))) (node (node (node (lf 565253) (lf 475180) (lf 565253) (lf 565253)) (node (lf 12819308711) (lf 124809066414092) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401457348640) (lf 140751985426494) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178785)) (node (node (lf 3288473613) (lf 17046683732) (lf 3288473613) (lf 3288473613)) (node (lf 97926681115941660810297348) (lf 1022424878693253158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131957033582792) (lf 3408225)) (node (node (lf 1319067) (lf 95665834098734) (lf 1319067) (lf 1319067)) (node (lf 14027415695) (lf 140753059471464) (lf 14027415695) (lf 14027415695)) (lf 13577312605488242360368) (lf 14630838362)) (node (node (lf 15637749927) (lf 123153624596564) (lf 15637749927) (lf 15637749927)) (node (lf 9076798002144061571270) (lf 1153030366324899862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056411) (lf 1144026464598868044))) (node (node (node (lf 335889) (lf 117659421818926) (lf 335889) (lf 335889)) (node (lf 1405154423310975000) (lf 1022413882368851988) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709890896033) (lf 140752254074972) (lf 123709890896033) (lf 123709890896033)) (lf 3211569)) (node (node (lf 1812127763) (lf 15033204832) (lf 1812127763) (lf 1812127763)) (node (lf 4899528773) (lf 1022439173015715888) (lf 4899528773) (lf 4899528773)) (lf 614443) (lf 3285391)) (node (node (lf 990879889287708812) (lf 119855089664052) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 62127843418129) (lf 1153035863212032012) (lf 62127843418129) (lf 62127843418129)) (lf 974947) (lf 1106040)) (node (node (lf 26941055082509) (lf 8855446079352376918102) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357961290) (lf 1153012774809681952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141304358756543) (lf 139647037456468))) (node (node (node (lf 1646745) (lf 16107044916) (lf 1646745) (lf 1646745)) (node (lf 17114325167) (lf 1022413882771505178) (lf 17114325167) (lf 17114325167)) (lf 1859779) (lf 3547567)) (node (node (lf 1252047977019793414) (lf 16107143280) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1663051) (lf 1022425980218163268) (lf 1663051) (lf 1663051)) (lf 7584194637) (lf 3187075)) (node (node (lf 29140078338083) (lf 119854821228602) (lf 29140078338083) (lf 29140078338083)) (node (lf 1728595) (lf 1153029266276384782) (lf 1728595) (lf 1728595)) (lf 8389599349) (lf 95666437783598)) (node (node (lf 97318524477583) (lf 119855089909850) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725718605901) (lf 8560172045895129923620) (lf 68725718605901) (lf 68725718605901)) (lf 3383707) (lf 123154362826848)))) (node (node (node (node (lf 1204359) (lf 1144046255808168048) (lf 1204359) (lf 1204359)) (node (lf 16174686353) (lf 1022395190134030348) (lf 16174686353) (lf 16174686353)) (node (lf 17114603743) (lf 140751985311792) (lf 17114603743) (lf 17114603743)) (lf 3277077)) (node (node (lf 918813498284261508) (lf 131955086458956) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4765294659) (lf 1022413883442593828) (lf 4765294659) (lf 4765294659)) (lf 62129454243941) (lf 3408215)) (node (node (lf 1269787) (lf 1144037459110920236) (lf 1269787) (lf 1269787)) (node (lf 121510062301381) (lf 124809335472220) (lf 121510062301381) (lf 121510062301381)) (lf 17114718439) (lf 1105978)) (node (node (lf 3288670247) (lf 1035940072535146572) (lf 3288670247) (lf 3288670247)) (node (lf 52232641372183) (lf 140751985082388) (lf 52232641372183) (lf 52232641372183)) (lf 2023655) (lf 963882479503720524))) (node (node (node (lf 1613957) (lf 14630469676) (lf 1613957) (lf 1613957)) (node (lf 12819259543) (lf 140752723214348) (lf 12819259543) (lf 12819259543)) (node (lf 123710025212113) (lf 140751985475652) (lf 123710025212113) (lf 123710025212113)) (lf 3326241)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (node (lf 112163609419908) (lf 1022438072832983078) (lf 112163609419908) (lf 112163609419908)) (lf 1080992019110232232) (lf 3514795)) (node (node (lf 1269901) (lf 981896874993221684) (lf 1269901) (lf 1269901)) (node (lf 14966907023) (lf 7231790286609372577804) (lf 14966907023) (lf 14966907023)) (lf 132507057660081) (lf 15033491552)) (node (node (lf 12416589993) (lf 8053882964) (lf 12416589993) (lf 12416589993)) (node (lf 9076798001593970114710) (lf 1153043560464629782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436586065756252) (lf 123154362794068))) (node (node (node (lf 1187975) (lf 126455514972206) (lf 1187975) (lf 1187975)) (node (lf 34638576115739) (lf 1022438071625023508) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345441441) (lf 1153043565162250332) (lf 141302345441441) (lf 141302345441441)) (lf 3473717)) (node (node (lf 10403111059) (lf 15033401440) (lf 10403111059) (lf 10403111059)) (node (lf 7047028805) (lf 1022421581366280248) (lf 7047028805) (lf 7047028805)) (lf 1941707) (lf 3482023)) (node (node (lf 158336117121048) (lf 131948912345140) (lf 158336117121048) (lf 158336117121048)) (node (lf 12396716465226405969936) (lf 1153043559793541132) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 811059) (lf 1106044)) (node (node (lf 1433647) (lf 8486511200076538052698) (lf 1433647) (lf 1433647)) (node (lf 122610379350171) (lf 1153022670414479392) (lf 122610379350171) (lf 122610379350171)) (lf 9408965512754617893054) (lf 117656804687958))) (node (node (node (lf 1006739467) (lf 13690830906) (lf 1006739467) (lf 1006739467)) (node (lf 2105535) (lf 1044959918455324698) (lf 2105535) (lf 2105535)) (lf 107598678076773038304280644) (lf 3227975)) (node (node (lf 1253401) (lf 17046683772) (lf 1253401) (lf 1253401)) (node (lf 14698520779) (lf 1022439174357893188) (lf 14698520779) (lf 14698520779)) (lf 7315693613) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 139646433427514) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704933395) (lf 140751985033230) (lf 5704933395) (lf 5704933395)) (lf 8389566565) (lf 95666572329006)) (node (node (lf 8781505959783715651750) (lf 1080987063388242016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 68725718556749) (lf 6789194543922755797030) (lf 68725718556749) (lf 68725718556749)) (lf 3260681) (lf 131950321729636))))))
set_option maxRecDepth 524288 in
private def p19479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc34a46bf8dfe1b0a300c70b0c0105c638581708d3b1c2c365468f8e161a722f7c6d70bdd191636b86448c2b1b5c30a46818dae1a3a33fc6d70d0117b637585ec8cf31bac33c46498dd61922314c6eb0c511876375861c8cef1bac33f46538cee194a352c6bf0d491a6e35f869a8d131afc34444d98dbe1362359c6df0db91ac637986f08cbb1bcc32e46978de61a5a357c6f30d8919d633a86b28cf719d433d46918cea1a42342c6750d0919ce35886728cb31ac432c464b8d62192a2f5c6f90bd5190637c86ae8c631be431845e98dee17a22b0c6e90ac1180e37385608c031b842b041718c8205c202ec60300b917ee300805c8bf317ec02e45f18bf20172009c5f1002517be2f780128bdb17b400945eb8bd6004a132c5b304c909a62d982688b8716b42e145c18b5a17022e9c5af0ba50f6e2d883da87af16c41eb43d98b620f621eec5b107b912062368480890711b424145198b6a1462682c3691a0934062838d008beb16d42fa4cd7884a335a331c03b0cc5325e0e18c96992b16d464a4199809e0662169c05105a5176e2da85da8bbb16d42ee45d98b6a17622efc5b50bbd12e62da84b887cb16dc1f243e38b6e0f8a1f4c5b707d10f862db83e087cf16dc1f342a988ee0aa224dc475093503f602680fc8153012c054409f8072027a077c03b01dd126623a8498892f11d424b449588ea1252249c4750925060e01e8182830b00f40c242b9807e0ae215ec03f05790aee01f82ba857f00fc15f4c798b5a31e24bcc5ad12f127ee2d689fa9a0700f46814ccb8b6e332a65bc04f196d17a62f480129a2f0b6467240918152024404984ee854f0b4c23b82a70ae934562ba80e509d5344e1c38389005d13ae27584e9012a32d2688c5110919343e025804f040125e62d885b312f1343627f817b03b1342e46f841111a527ee2d885af13f5342602883b89a0f2dd40f28c069a0b146c17e83469a07018c01081829a03146c1b4854a8bef16b42fb4cff8afe33f60e58cfb84da14542e6c5ad0b9933e6084825899ef15fc27d846d0b5a1b0432d86fb090608cc1c985c299eb15fc27d85bd8b5a16f2679c23103b233c632f86518dbe19422dfc5ad0b7d31ce0e58c729947146c1b6854a8b9b16f465185cc8ccf10542e545f78bee199a363c6c70dbe197a677c41d08cd2c6e0ce8ac2934f269c02e45198a32176a582c6df0d8d290658d8b0506262902307c0430dee183c0504ced8a22122a2fec6eb0bfa017231fc69102ba19d431f4ce586c2337666e805c93c71b14379870083eb07d40cc46258dee1892371c6ff0dc615822ffc5ff00b926de0ae89af99ca18a230dc6f90c35269e67185fa932b18ec0b2498587e226124c9c3f707e21e8a4c5c9a707fe262a4c2c3f707ea26124c3c0d301e9181e3038987132a0fcc4db498787da0fbc4c3460793c6264c1fc89ae825704ac3034ceb8b0e1b9637986e50ac133a631b8ce78dee183a672c6eb0c75338e37c860699c3012c028834499bf181c37c86268bff17fc07686d70c3d33762fe86eb0d19336e063807a99b3046c03d4c6b843e087403d45bb98d6160426385ba99af16dc29283050bbe15941f046a18de61a82384c0cd00f519c633b86708d9f1b7c36745cd8e12199c2d785cd0ab6099266ac6b7086d334e64686fa99a314cc10481fe999f0e0420783d6999b164428885ca999713a42b783e699930da41a24cc785fa0ca2317c6f70c5d331631e8ca199420172330c6eb0cc11996358866499870e041d24491892212f2660c5070a891bf628685ca8dab14742a544d98daa13622f9c5f30df932b62d882f90a0232b22fbc5f70df616f24a4c36708c11a9e38586a68ba316bc2e846bd85a206022fac5190bb90f262c08948878b17d435e43bd878a01dc1e443b9877a15941dc4cbf860e0c0c0174cbd8b5e16ec6538cbb8b5e164428885cc891f11bc2474cb988ea1484168859d093532de23a847903311b462fb86d109b11ab62fa86ac8d531bfc3544c898b9632243544cb588ee11e401746878dbe1a1a659c53319631bf437f86da995f0dec1f983d6995b1c342f986a90e1217dc37d83f70b76154c1eb4cab8a1a32a62d785cc994f328c38446d38da613622e5c5af0b9532963538ca38e161bea32ac6df0ca9198e06c80ee84b3096402e866319431b5c2ff4173807a06c40b94c9f8c3604ae37c8638825304ac005812898cb02d40ad41818b3e31920b9c173030132760d5825699370bfc2774c9997d614bc5f14c9785e6150425f46438df2190a006c00d000205f427f817e8cfb1bdc33e4c958a4e09d42ed4c9385e601ea262c5810b5e164c1bc84c50b861bec2fb86670dc209942698560898b1314264856104ca1b94379866a98fb16dc20d8c7c99230de41d04c8f8a520d2a646c70b0ccd322e6408434991317cc3864c6798ce0fa2638c46d0b0e13fc6384c878c521bac3094c858b4215d2641c5b705fe0f9a640cc690d6931fe2db8385084231f618283e098f716dc1c28421060a0fa263cc5830a0616f263bc5af0b9e17442a884c30b7931d638686698dfe19a2639c22504c931c60bd848298df16bc35386a90bee17cc37d870d0b76130c2e54c6d89b21c34369c6ff0da531ae2d8837b07ea0f5a634c70b0e11319e1c5838d005d319623a8523032e126a25cc59b0bbd12de25b80790971) (ReplayFast.packedGroup 6 0x38d6095815c9bc7378c31b4e3388f206ea4ffc9ff13fa12ac50049ff8942129c4ff4e31991a196a571cae315c20c4c5174e2f88f62a2a716c10301e929be024804514dd38ae17a84bc9c532c442198b1e9c4f11e40de81829a3f13f41588d1e9c4b103c1c083d89c4711dc15d4e2188ea11dc1d682d29c3f0c7c17582b89c3b00ec70e4ae9956229841178ae881930bac064832106e9377e0648dde9c3b036c0468cb4825b04bc096802e9c3714342c58ca889230ba42484e17808a385c5b24c9d8bf6199464e4491836e124270cc2a30575385e0248b7916fe385608983b305ce0f2a0b1c1630c72186c0754663821a198a24cc1b3038212626d7c3811b5d32062c58c81086d384e17f83e09c23185431a4e0f8dda16a2704c59307023822706c5031c1734ec2e54e0987e213322a7cc6b0a9b153c26d854c9c0f163c1f88e058b8634c42d24e038846177a700c2c1069a0d0234ec69d0df537fe38186b30a6137f6168859d076d199e2c98666932b17f44ca4dfb89561692633c70f0caf1ac42d244198832319a106c0b7041a026467186569bf332a426782649bef134c13186e29beb09ac1324df389b2180a364cb050d551a2623f83190d121b226f8c1c904c937be24e82090a65331e1b38cc68db737bc38846bf8d7e1b6a6d9cdb30e1d34fe69f86f49bdf1acc2994ded8b0616f2640cc810b9537ae1c28d529bd30fec2c085c29bcf07ac0c440e181c603842ba46178d0a185a6f2c52303fd37666f185f08667136c272832c86570ccc26f832a8c7f02f431f835c8c4303ac12b86650c410ace16b829f01da37641594de38c4a03ca6f0c1df01510d26228844f0a950d0e1a183488cb3147c2ef420f8bf619641074c5d819a0dd2379c6f318b9377e19183749bbb03cc00881889bb7136c272832e9bb319ec3114dbf81aa36fa631c52f18c5375e041860e996713d46594dd5984610c460e456785b617f2126c59f0a46065c24a4245849a159c1224dd385fa0cba04fc0c1013d374606980ec82eb05d40c14dcf87360f1a6e6c0d501d9372e313861b01d93726005809a9b8f05bc0c54dc380fe370a308cce30c21363e0758d8f01e908a6114802e9b8b01fc0514dc381423704308463381ae049c07a86290c653706671809a9b7f020404c81270c5e18122afc5710ac6092a2abc5570abe36f66548dbb98ea09926dcc1b9030532ce65985c2837706ec0c14db78206369406b86130c5203d204fc08b013d36d66da89b507e226a26dac3fb07ea277a6d9c6b10b4d36c620a8d509b5f163c20783a09b5b130c6544dab8c021bb26d4c55b04c9369e06b80f29b4b020c0504da38c5203ca55ecb07157a12245914da18a0616042de4d9f9a260eea6cec5730775366e358870e9b33329c2e04d97994e16fa6cac379072d364e2908195093536460758d8f8c36189a6c6c52109dd362e28a85d29b1315dc2df4d7189fa35c218ec2f90639361e2c585ce9b0b065c1274d838a0217026c0c0df01f935be2c58d6e9aff14842ce82d1092535f617a84c09af705ec2c384809a830dec2c58d409af316042df4c958b3632526bbc58d0dc935d611381989ac3166c1398d60922314044884d7386f60f626b8c2b10905177629285dc9adf170c65385ce9adb0dec6a84c6f8a4231ba693c5831a4d35ae2808d109223140c4884d698b0616fa6b3c6010df5359617080bd198b33140ad4d6380f201d41e74d618a4a176a6afc3790749357626585ca9ab714942ef4d59860a0f826abc06f079d35561bc83949aa70bfc20383e6845b1a5c35886e5072e08b42d44cdd85c206bc1afccdd06bd35462c585770999353e2f985c29a9b13ec2bf85c29a970dec6a04c6785fe319a637c2d10681133663783d7098e13346a4c5c3194e172a6a3c5890dc935062c083f50b7631bc1eb870d1a81351635b86b50be631a42e184c30b95350e63483d71a8313342e54d3f960a11fa69ec49d0582124a69dcca70b791a6e34d87049a731aa41eb4d3782da119a69ac57908fd34ce04780a89a6317cc3774d2f838612ea696c5790942169a66ac3f10b763352108c5fb0cb20842695c4a10df313f437c4d298e1a1aa43614d278a06170a2ddc6a90be616ea692c0f50c4a17c2691c217042601ea690c3ef05f21b1268fc47f1a3b0e5434d86c89a370ff468cc5010b85303e1828c0e9a2f15dc657c50107ee32bc688cca50b8533b61f68434999f0fec21a4caf87020fdc639c2f907ad319e20183e09893149420f85d8981f10141f046f18b32109c37849878af616921edc2f907b51c2e28083fd19791bfe20c838507c11be6158847e8def070425f434389ca0d0a379cc0f09123122378c5250bb107a60f484d88dd712842d246e982160962361c2f90d851b9e0248d168123012c04845bb8b5a16ea370c5b718cd1b7e2378d108dbb16cc63946d7808a261a365c46f19d907d602781f48d8b16c466746c38b6232ba133c5b304cd11fe236847e81d700cc075448b88de122a0bfc03502fd05f601a817c856b00dc15a42b3806e0aca15bc037056d02660188098813700c404d40f5808a03d207bc04501ed03ce02280f28147010c05140a180860282052c0430149062e023818a8313011c0c4418d808e0632076c03301d90b1602482c4858f012416342c380920b0a2e7c5af0b9d1236237848c8d2b)) (q (ReplayFast.packedGroup 6 0x277a74fc59b04e63a7a794c3ff1a3108a611382289e4f0f840a183e888470e1421183e89c0710946ad45998b32380a792c11f18f531b62888c6c991332243614f238a360da42a445578b5e155a790c2c103013c7e20a8d4a9e3b145465445618a1a13d469d45578aae158437286710e1e37e2772ccbb1dca1c322abc4d30aad3b0676086dc9b2f365c6544f1b85da0f3a78ccd051a013bc6283803f00723c5a6a9c4250a4d0e2e2c78cc285ff0bfc2038d5319960e2c1c68ef109dd3c5e1b482fd06593c5617582be9b23034c0808d909e2712844764dab8b1e36ac777467585da0afa009c67500253c462cf82469aef11bc6bb4f0f894226821cac2b107293c3627485749e17101477a4f098a42124a783c5810b5a3b9e1bc8ee6892b0c141f241938326125215ac47b05693c1629483469e0704241cb4f01893a093277fc04f00a2126a770c50b1dc118c6313863102493bf617c831a891b142c253858d091933a6674815c9df7040c31f4e35810202d471a4d919b2203ca0b1c0d5020e058a1ccc033006e0e6277cc4a70b1a169a773c46f1dcd3bde08f8ef5860a106c1f24ef384c23b72778c1d503a600ba18ec3f306393bbe2bd8ee884cf1aa433483dd09ae099a776c57b1dad3b962bd8ee49dd70aec1954ee98b1e1692773c5950dc93b96237858d1da13b761f98edc9dc7107c6ad45278a4e09dc25c43a58b1e0e926e9c3671ba500b601681309937141c64d4ee1894e14ca76fc4ab14293b761bd82f907b93b6e17682ba9db3143c2994ed78b1e16a276ac051059e00ba769c11301f937960cb8de49b0b167c6c24a0b894e282a768c5b106f61b8a69cc6670702105469c870c9d9f044407e4def832e167c1268247093a09442d344958a4607fc6f78494890313ec2bf84809d9b1014765cecb025a0f8c1f2838d061600ba765c38b06120f82764c4750f8e32d2763c51b08360d1a36dc50d09e6386c25586da9d8b071c6864cd18a4609340cb849d19a13afe37d84cf1d7d10661c284188e0f071c1058c791a1a194e32987069a7734ec6544eab9bda334c36e4df1844a37c231ac5ef0c6a049a4ddc4ab137531b62d78c6c8cef02e433b4e57820e395a310c1090c410a9e02882a69d43160475549b781ae26da0f5c1a303d539ee2c58ea09cf310bc73d4df78206057226ac4d51bed155e265855699ab103c66a4e5d82123972732c0b30141397e16f8e5e9c33041c07645bb87ea16ea696c58d1a5905c62398170821b043473c4dc5888a39926c9c59f1b2526160568dc4922313d448846df8b221b7a36bc1010dad1b2e2c886ca83eb06cc0fa40c18182261270bc0431c2d0b8e1718e189d870bb471146598b2e1962636c46f18da32ea760c6710e0e16fa75fcc8d04c93af617f840707c93aee26184c91b793ae62cf849a99b30bd41e741bf837e336275bc2f107953ad629483449d67031469944e789ce13b41a54eb186423a22649c1c11925183e307815c8633140417c83f706313abe2cc85189a0b141c17e8d051d5b07ec06280909d570ffc6aa4ea9996214d2102cce70c4a028400580f283fb081427381fc9d4f11bc28586d08e271c4c2e84ea58aca0922751c4f51bd93a862bb8e0a9347034c4d14dd18202374233bc6771ce13a7e2f08518854b0ae474482a506813a766718e829d370c5474bc07f1d3507ae0f58e969d3702b404d4dd782ba375c31b4e359c6a026a74cc2e700f539b601880bd020639b274bc48903193a561738119075a11241e34e9185e23a4229ec53d09813a4e2298119079d3a4608c80cb1ce93a3e315867f05853a3614f82c29d17046c17a83ca9bc7378c0ad4243848603aa744c2a305c60ae2743c62f024d3a1605c831301353a0e040809a9cf7041c73d4e778b32109c6ad46778d1a1a2c33b8ce31cee0b641614dcb87a623224dbc103136e03d24d1c1011b96268a6e1c0ad1b853a0603f80ad014139fe07080fc8487186c31c815a847f08fc12185749cfb18e40b24e7b81a6395a73cc0d901f9183e30786368ec31d943b0807a9cef003c04d45678092159a73ac017003e01ea739c015003a01ea738c2d906b939be18b809a9cdb01146624e6b838612f2734c521092937360838dcc9ccf0ec46c04e6585e2044c1d883c69cc70bbc15d4e618c76056a2ffc0330bfd397e14f8489058936060898d809c9f0bc422d837493170d0c17e83411bb626162948e4e8c0f2614303898b07f60ff44c14985930a181a0fdc1f303f613ba159c0d507260aca72ec0d5045e03aa72dc113076203f22fdc5fb0ccb199412b4e598206035c4db80f282ff06740b7817e9caf057464f80ec9927033464940a38106028a72ac08f196936de0578db69c8f0134027855e949f02bc52749bb894e26ea71dc1011347034c079499f85e20f3a4afc47512be38ec15889a312c3127c4cf495f895612844ce82b11385257623a895d12c2129c4af4e459c8a2c0416e8b169637391c58d8ab09ca7041c52e4e518182393e04580a89c9b02d4725c0810131392623c8db892d7045c1e7496792d6259a723c1a903462a72722c2e105be2be2721c0b5017a28d2720c327057938fe27184e906812ad655a8ad9033e2b0a55ac1ad03462ad2710c2e71c4138f617383ce9a5f150c6974e3b88ea272c71cc9bf093e27124b5c49f12d538de05a80810132) (q (ReplayFast.packedGroup 6 0x7fc69180f904ba091275fc0fb049d2fce75d8bf31d7e16f20fec181032e0cfc0fe4f2b85fa3caa781c5e508cd16ae78185aa9df316341fd8ef89ee30ca40aa832c9edf163c6484f6d880a1bfa659c4ab0a1e082c6594f6b912209b44324ea185623ca434d8ea09ed322a420a88a69ecf146c1a0466583ba02dc0ec44398cca10e405d80b503b5199605f80b903b518b6332862c9a871a9c6a14f658b1612846338ccc9d8f0c147634d9b8b16254c6cd8d28993b327442b45d184da17426c9cda105a231bc6c980fb197d36a62e885cf099e36a27b1c49f11dd3c7e2c98f1e9ec314342e84d59880e35627afc3ff0df2278c2e14f09893e3c22121c0d5020e090a7aec2731c053b7678089869bd313d46f44ca59dba32947944e159b0a38540c049798092011c4bc4f5b8b1a3d6625385a49a6334c47944f578bc631227aac5e319293d4e2818842981f106c6074f5187620ef27a7c58d09ea129c7024f4d90ca082c4254f4b85c60d126d9c58b1b66254a4e5c9bd139612844e14e39937638e2506c4a7093e28327a4c2e705a53d1e06f808f02613d1613985dc9e87104c2c986fc9e83042c6624f3f8822352a4eac57b09ea0fd44ea8eee9bbb18a43248ddc9e7b057479dc9af1c7534fe69684a11a7d3ce617e8f3786d20ca2548cd2702f62a443804cc186d2146c66044818902278c6a649a7934e3932798c5071e613cd606985fe9e670be426c42b585be0ad2763c36d1d8d38262088e089ae316146b849798b2225e2794c5811e513c5e2838f168df3161437c4d7b89fe35ea116c57d04590c6e17c83ef06353c1e45c8f0711993cc61b9854a9e570da41a04d59884a356213ac2751c053c2e35486c4874f012402283a69df335342508ef89aaf01cc6ab4f098a1614c277ccd31130d3b5613a8e769d9723c425388f69d6f0d342334949883a25226c7c0d31b1d38c60e582649b4316746d04e2b8a360d126fdc35309ee14d26fcc50d0a6137ce17e83309a8b351421a43a58dde1bb42f98c69074936f608f8d67860a0fa22aec16d1acd0f562ae83d51b5b16cc0e484f909b134a62bc8dfa8ba734a42e94dab838638aa6b3c36d1acd080627682009acf10146b34da185a20efa6cac51b0a0e0da42a282910a91359e20d84649a9f118c75b84649a7b047c7854d3b82da107469544978a2e125a695c40919f70dcc2324c9d9afe217a64dcd7f11150c0604e8301065d1b2e25386ca9867101463f4bf39d7634ea578c1cb15dd277e00f89de95df099466985c295231974118449b9daa126a500c57b1b2927f627a85c293bf018407749d780de08822f7c46d1ace3532154c2cb055111ce25084ff0d8d11c60898cd882c311c42398a910bde18f40afc15f00aa0582101c5291afe0b4464784e706860bf410182f3043231720c9c1d3032527566a786ee93a7103475e497b8af634aa245c4a70915254e2c586fc91b3143433348bb8af60de46d5488788ea12dc59b48738b3e3c22363c17b1af61b1c119485b844a07240bd82691c6208ca420c5170b3e0e8236ac2190da91cf6112858b0e7309b428a81cb1b791a7637785a48aaf0ddc6ac451d8b5e11bc2888df285ff14742db850705fd004e00988de871708640fe40f7935e03da115c0bd035e3312009c013071609ac470858b04e208aa20bc40718fd07460c882468027254c009841703a10c262b9822906120fa220bc8bb06f216b42bd888710e609b4112885b1082368438086b11aee3bbc78088d88617140c73d41d180260ef44a9858b0aae074445d837915de30cc203830a874b36b42e1430b8b5a15ec44d88731e5208b438041d192a6162c0e8822b910e216c4398eab044a3aea0e8c38b00260ef42ab83ff186e179c57883eb03a2103428e85b70e761cfc44d8ecb03a6326a0e8c01311760de400983bd12a6162c2d6857b15de173c387870d0d421ac437285f3074a3bb40788251048a05cc5f9822b0d39004e2ab839b12a6162c1e885ad0af625ec44387390e7a21cc11285bf0e021bec6348c8d1bf209b442d8c7b0d7a047c46c8269199a35dc0e781d1082e0df41bf8012825f04bc18583e892f7155c1f58c7e92f3144424749198392140c67d45579232155c464837b12a635444adc4151175254e1c588e08aaf16b41c5857b110e23241bd83f510e62384112858b0b7e155c380826d1aee216c35e88d8923b09b478e491987ea2322366c4ab13f91a7e0d58c9c871709cc1c5859b1c050e862c783790d421ac41d08d3d1ddd1a766d089088cb308946b38dec8ab713cc26c438b9d3e09cc73b838b0cb210344bc88df0af6236c27a88c906f60fd42dd85c30dde1c0437d86970d4e0f5c6b984d11176163c7778eed072e08b425a80d50c410e2e1398e9f0b360e2c2068d5a871725e42bd88df0716061c34e82510ab613d434f86ef0be616f234fc57b1dda3be44ea455b92f6256c112855a8d3b15ec1238245044603c42ad84f50d3a0dec1fa85bb0b861a7c3808d77074a275234ec91913a6277c6d08f070e01156e4f0837b12390e2e2bd869d0b761a7c36686ef071603c44a982230ab609241288eed0b4e275c25389d492a70dec48e848d11b124762bd891d140236846bb87008717254c246838b13a9254e50089d70b1a330a34ec9191e56254c34e8c789e5f06cc1104f2d84e639da795c9e1091a) (ReplayFast.packedGroup 6 0x3e6c16a8af90bf202fc6dc8acc953b2a74553c19d033e2a8e5528e4915992a760558073008e11d42fc89051cd62c0250cc62714312a261cd847508ee0e7c57d8f4915ed295e11d8a199c7629b250bc047008a2adc11d8a6c942302e40568af91496012c649490585aa241416d8a0b850e2bda251c0af01762922107c4e309ba128c1074a058942127c47a49f394d2036452b49cf8176056a4e4c533196213324d0c4750bca12da06dc03b08f211dc04780db005d25a667389278c6e056a48fc91f1519248e59182e11621248623b8e1e923f2a0c2448a98905720ac59b490585be2bea417caf708f62a9a415cac709122c3a413cb37160611ec55948239c5e2a6221dc5850875205627184e919c11dce23a82f31a5d1dbe17a86568dd3070c7cd465783823bf2289caa914520c4c552412d94620c5457c4071825a144c0e180711f36138c26e8289051a152a289c12d00e2138c26e8289139d10ee27d8f5e861f289c54281d715010a4e17a8efc825b01c42b18571025a10ec149827d061e091a21dc5630ae2128c1428246861f138c26e820f88ea152c2a382f3087504b6096820f061e144c63c8703160a35ec4754513861e01c4289820f1f6604b42b1857108ea2844415882f141635ec5588aa1153e2a0436084a5021602ec64689811be209ac1238cc5036e0b5425e430f861e25c2289c5630ae209ec2518246861f04b418744b395922a840eb8a2e894b069c0d58a9e894711d423c84a2861f258c2bf847512d233d4187896e841f083c485430f8e02163432b420f925201c42b1857108ea11e4107826b048e0c3c14d84a3843a08640cc430f924211d449185e5124e247c77c8916841f160c2d6812d00e213a423584dd08ea2484491890f09f6083c25189050a261b740e5866d15de2c1426c83eb08fe0aac1878f371225128e2b1857108ea09c41238af3087706dc25e420f8ee61dbc7d980710a560b5421d81df04e208645448aa315be2b2c05d81a70216083a21dc9211252242c482890f09f63aaa143c47508ee0ecc1694259953a11ec55b412d91d63e7c24e807108ea0c6c09685630ae2087410c8259196e3eb459342598abe044c723856309c615c426e821d043231ac65b82f1048e0a1c2a2412d88ea0c6c7cf8e4714321274038856309c615bc2b884dd08f211dc2a48547069a17944e4825907d6353438283c50876128446e8435081a3e140968f0c887711d4479431b902e1284412425989c6137424e80710a920bc412c8069079d096624e84dd00e2138c2a4834d1c8e12cc04b831b094212942518823104e23747d28d4d15ce2b5438283c504b210ea18dc34d09f613a42b78475140a2b646a687030e0a1a1c1e28435081a0f844f9831b06d22682259c49d09ba01c42718549069a15fc72384e908ea3ed41988f0f0dd2128425884b3102a20645028ad91a362b9c51c8ad50e0a02dc1e28f4108751ba62bf8475142e208c41388dd094a128c68d83fd0e0a2b9c51c8ad5078a02dc374843a9f6b138c26e849d00e215241788e22939301c424e84dd09c6151c2f285491c8e11dc4e4803f05d60ae418f8fb509422c7c56cc475141e2b627dac8dd163e3e961f88a0f13f12726038849d09ba138c2a4836908ea3c3c23a89c905622bea787cf0f13493e7e144849d09ba01c427189cf851a151a4e4c9c90942273a50cca1108ea28642508a1a8abf158c2b8847508f209240fa855e9c5f38bc5404a0b942205ec494407180e20a347d2407180e23e7c5058fb315d221f27d9c4790309282e50588f884b3042c05d82589f6308bc3104fad850e091a7d2cfa511f13e9e01a81a71329027627484dd01392b6650283f113e501c647c85630ae211d423c86630492157c7d3827103ea0664038807501de009406d80a914163eb453a8ad914fe294c215816d0162396454c4a0f88f211dc5074faf845e2aaa7d3c5630ae209242af82711f4d3eb62f388869f5708941184adb95662b6c0eb8a3e9f532acc575822f14c53e9e0db8cb69f4b221c505c4751415283e0968cca9417282c255849f142d282e23a8a0b141d3e8e2b1857103f207dc1234fa189d2137423b82eb065e0af24d3ca8b146229e405a8107134d38660058e189cab037c72a4f9f88ea12da7cec271053526e64dc88dc9f370bcc77e4f99894e23ca7cbc0b51f2b041c0ad49b9802626e266dc2f119b53e4e00988dc9f23370c0f84f8f97ce31442188c5e9f1b10cc6274e0f8b1610441f6857b1a86383a642c229190936c61c08db09f1714042bb84a71bfe34627a7c5771e9d384e1c28e129ef70c147bd4f8980ca01841e34cc98a36014402582fd19911bae0308065079d165e2c686ea8a3f147c2cb8efe9f0f018403283ca866b146c26f83350a89236e17382f10681183e460841311b5100e2018367065501fe03f860e9d33014474c4f8591a2104447e4423884613942cc4f8385fa0d9c1a24f79883e3de27c0c1c904da3dfe28a85549efb0fdc68c4f7b8a4a0d2a7bcc5e30bb93c1617e8f049eef0b941694aef844a160c5774f0d8b6e3c341f44f75832a3ae26a3c37b1a8d156e236855a813b027419845f78bee09a277ec475097936ee28083f71df917365828d7a8aab17347ba85551b753dd665485510b99133627a85bc83db0e0420a8593099907a60f681e8811b02340174f7384e2)))) (q (q (ReplayFast.packedGroup 6 0x26f47b28e0d1235270e2eb8ee2937b16342068d4b137926ee0ac846108ea26ec4f28a0906f610341fa8d51083e01c24ddc15908c2103412889c30bca26ea4e1c57b081a12ac6d989bd8bc601c24ddc47513da11d42f180711a82284a48ac9b508ea245459189bb0bca270a48ac25108ea24542f289bd13762c8a48ac5791a7e13fc27d8914936b3e4c45542379c52056427184dd08d223742a28237166d259e4b389b49407042c57249ff833632dc58d49f1817a293a4dac4e90022138c7a5496792ca004426e82e31c4601cc4b380db060202a44f88b22936726d425089b293e338a47d18e5316222b4c52e8b07017a06b429780330dcd259e00884e909ba11dc15e814f065d259600889f112ca388c0a58fa092cb05344f8495d88ea25744b38a05095625924f8c0111d862a4a4b3c47512ce257232bc4e309ba11d425b86570a95273e2b184e3050a0a642ed49a78202363a482c4ff19fd1bde2748f4a8d13040479a460d87a60e7c3194543853228fa175c4e309d20d120c5c475031506d61758e228317150c37b412d88ee398a06dc477057903665958b09073e29ca046cb21160e0e7c538405b809a037c046401195f6062c02d8afb03162414008807d89d2138c1a3401183162bec0088aff00b7111c5814011934e2be40da805b14da2a24025801114b6036c53c818b085626dc3448a8a80b7269c57c804b0022296c57d805b15fa062c215803b01b232d403e808b146204b405c809b0c1a1a447388af7138f0b9c14349a795f6062c482c45b16051dce3b98905116a0fdc454490587e60ffc4694773914622641fa88948d1305b40c5c18b15f5190e03180651df9062e321818b076229b402d8afd0c860e6c0088a5b028e04ec0a78a8b14f228c408180b501ae02040798e590c66189c1f78dc08cc336d450189c707da27c2323c23711b9190e1de8afa8c2b040c06b8de284af1894493423985e20f3211bc47513fd084606c8cb48377150425b418b89d2137402d818b06622bf42b783e10c0d062e008814f14b505f62178df68223012c06d40e788ea11dc7bb40a3822e267a02dc01102a6296a008c01100b62b840d581a7154500460518af900b62b84084801114da034c08880eb01ce02fc2af8acc81cf034c0228af900b62b84084803308ea11dc30c861f0c4a328416a82d915ee0b4c1cd80f48023028c57c805b15c20424019804d0376062c30f81b50022292c02185f919c63ecc552822f1cba03ac53c80d1011a28c474b812d1421023623c847700720232008c47901ce062c30f8211159a028c57c81b50376013402d8ae1021200cc1178e5d01d629e400380111caa17e401c86431462075c0be421180b62b847248aa51cba29e47d18eb28317028c11c818a83d706cc0fb8cb68317028c57c81bb00b62b8408480331942012457b818b05ce2bea0c5c03301462be40dd805b15c204246508049031506ee16a82d90317282c57d40a380b6028c53c80d515c204440c586208223016c5708479045e039e0c28aa48147028c08880b501cd044602d8ae1021204440ad418b88ea066c0d781ab16022b342a182f30975044602d8ae1014a3ecc55240a58c76198408481a7045e095a02dc475014a0a24566805b1516041c4e7863b02222c0464b8b02831313f4344411185122b340d6805b151602ec0838a17006618a42fe890503d5016e09b805a81cf04fc51840a3826e2a2a02dc0e71516016c6718a79014628c408882951599044605b81bb1c95039e53c80a31462016c6718e4d0376039a051ca79142e02940a58e33154a044405181a503522b343b98b008223029402c86e91602241416d81eb15ee18ac30a833b1b4a292a051c0a301cf0a2456640a39516041c53c8033017617f430980e71496028c0f281e7156e08dc57640e780662a2c08380bb0bfa18ec01c80a501ce15bc2b8847908ee012c045802f01ca04440ae842b133e2bea052c033014a2adc023823905122b340cf86471516041c10881df03ca292c72881890c8e029455b8289159a067c023818b006628c40dd89a683130a2456680a5156e00cc0238239033e191c545810715f2062c10881e51496077c0c485fd0d1a34cc039806f06c22bec21583ce84232be40c4818b042106ee23c81d703762a9250cc4e909ba0554194809e9423050c57e4647829628c402d823919c604dc0a68a7915fa04b4741423995f206d605c80bd1462052c54540a583162be40da8cb7014a02fc0598acd03ee292a0c5c2d503150296052823b14da040450b8033194218ac71d40a5836a32dc0ef8a570c56185411c8acd03ee02945254239836a11e40d281831549016e3138a5700b507ae536847508ee0b540c586e916020b6c57b82d307361b5a0c5c4751cd639120c4c4750a5614bc25b8b0080b72adc3238a190472016c0c58b01034607ac508818883d72bb458181e3052e2b320e1c0bd02b9062e2718b0309d211d464b8e6b05d20d0202dc23915da191c23a818b00b6041c5458afb1d2a396c57b8025038636ac58041c383d61224525818d018637820c5c23915da191c0198aa703862c040c58a1182de38cc552418b9bce062c5258489067e2bda0e1ca9d04722bb4088804d008e191c0e18acb154a05bc6f381891496077c0f180a9159a00540458e7314620b5450885f89597070c23c803d00f6) (ReplayFast.packedGroup 6 0x104439f836d0ea61d5c36d874281171d8439984150e59016e14f805d0d0a373c1614059818a3cba02ac59b1891014e006805300aa052c5324057927e0fd449e405580a6053c029805502aa003452a800b152a0e4c4d140558296014e02980b700aa2b4c2af8055001a0a54549405580a602e402a8b190172003454780b705322b4202ac05b00a602dc0568a490676015c08c82f100aa016202dc057052a157a02cc5630ade0cf41df83c680af014c05b80ad001a290c542833d0676003407881eb123e2a645468a6500160aac2b1856f08ea2a5c1df839f13b23924717405580a602dc05680b9001a002c15584e909ba11d402a805900ae1174073844f088a29945218a85151a2a5454b80f103d60e7c18b891f0662262202bc0b9001a015a02cc0570ac615bc22e844514860cec1df4057951e117c58c40558ac615bc02a841d0775015602980b7015a003402a805700b2002c23a8a9314a22b4c226845701e207ac0468b1f157a0c5c4c4405980160aac27484dd0662115c22a8a9a80af014c05c8b1080ab014c05c80e71621014e029800d144e28dc22f8a3e80a7014c51980551476388451b405580a628cc0068a270ac615bc20680550776046471e40558ac615c42b48475054e0b9c51b40539446014c51080d300aa0e7c005829f01a1015602b8a3b00aa0cf450f405580a62884005829f1446016405980b1146a28b40788a3d00aa28e402d847b1c9228a202dc00b07260adc33d86231ba10156006814d144d014e511800d144e045402a839b073e28ec51b844900a6287c05982391469014e1cd800d144e13a42b7811100a628d40a480bf07ce28b44e7842880ab015402bca35017e28b40068543144d01560068a270076002c14f8a2300aa016402b8a1f016228b40788a3d0266289406b80f50c5619fc16384891456013c0d984eb1d2228da02bc00b053e288c0888a2501ae0342029c33b14660e7c19e8a3a801b02d4006805b015e287c0f58a2b1c8603c451e833b1466122400584751c9228a423d88e2801b002c155800d143227c2006c0af001a022c02d84791b72291401c84e309d20d2c0298dc5001a02bc5284053815e293402982f114a1014e057805b01e2294c52880af0016016c02b80ab00a6291c72f84890d06192c6e34053809e014a068c05500b20c9a045c0ab015e016c00680e705ca0ce4028808b050e2942045c0390ac615bc1dd8053837e157a006c13f01b2012c01c808b196a034402d81eb01e211e46dc805300aa016402b80ab001600dc2b184e308d60cf419d818b04b22c3453a8ac314fe2ac450e829f042207e40b78a610bbe2bcc03885c70b920c8c07586190c3e19f431785e90c8a0b0c0448087001a05fc1ce841509b211f4094825f0c050c8e23c8db905122ba212cc47900b636e4078808b067a0cec0c585710ac615bc78681eb00ae02ac00582ab09c607e42ef80710152077c1918259105e397c24486830c960632191c8cb0822235c1b3809e83f307e4054418b80b607ac005847515822abc5858b3308f6122447140f185e6062a06cc05b0116012c01c8cb50ade15c407880e501a2054406c81eb00aa0164005833d06760c8c5608ab9053e0e7c193ce8f01e90c8e068805501e6016c02c862b0c4a19fc31b8323161610bc0af432381e2002c14f82c31cbe0e7c0468b3305e2062a06cc0f100aa0164005833d0676036458480f5053e3a3a02dc0bb017a15bc2b884a3122a2b44025808b007232d402d80f106462b540a0815101c90c8e05d8915094602f4568805b009600e40458cb501a20c8c19e8ad6864710bc0af86370c4a38b41cd839f01ce2b3a02dc04b0072022c65a89f314d2016c53b8327064637342ffc61b0c72057a191c04b0072022c65a89f300160e4c1914327867a2b5c217832395aa06ee191809e836b06b40d781a9064e2b22096c4750375036e671861b1c32026a008c2db1941002e0088ec3002204b400580db1c6606d22b3c479156a36e458d43279c662a7a0dacb2303522aaa06dc01105c6002c12883270bfe28dc4b28011036a248458880bd1246159c06d830d123629f47368e8314e218242fe86631ca5246e0a181b48bf33a742fc45ff806a00c448d456788fe08ec5374327802206d423b8e40857b03542ff400b802206d40058477057a0c9c51b400b92ca280c00881b51242248c591896714ba2b9400582e3160d002e0d78965016a00c400880490ace182401885f90c3611e423b8e23057a01e4186809b001603ac0c18fae92cf259405a8031140600440da8477057a0b8c186813d14fa020404d860912ce159c5834967835e2b9248dca291c6628ba11bc4750956129c3fe4211809a08420dac01108ee398c00881b5046d245605d80b514591bde0818a70846f138c00882370ded11fe0248047157108de48a89651c5223744b2823702b2158c230847f138601c223fc91508ea11fc50a847f12ca05642308915002200fc0258a0f08ea27bc4e28f1f083a277223fc96502b211842068915002208dc025803f141e3334388870d160a246c23f89e90b7626fa23fc4fb0afe11fc2f28a049237245447d40db81b6004248ac96512ce004411b804b007e283c1288e2902b2158c23b82bd136a118420689151376270c0388ccd0e1e1ac448d8eed1a5a25244ed491b8a2216342bd840d141e)) (q (ReplayFast.packedGroup 6 0x132400a834a8c8b104420788f310ce1af4463462b8a4a12e2311c20b1db1187e2d88f328c3713d46cc8f428403080475a46198b02039a305c58303150e661198cf103b90c762c083f506f60e6434c8687006200dc280831c802b005466d4603802a283a2fcc0151d3117be00a8c848bd300547b945db802a364a2a7c0150a9d126e00a849a845300541144309802a0c2217fc01505fd172600a8ecc8b8f005476441bf802a06fa2afc0151925150e00a8d9e8a3b00546894509802a348a276c0151a2913ae00a8c6a8993005465f44c1802a32d225dc0150dc100be00a802e80f7005403d405b85ae016a251c01505e21c22240c5b11a8d036e05a80da8073089401c417d816a05f223ec577196511ce2c18a9088bb15fc22e409587de0252235c57b1aa90e1e16b8e8c80d30c1c034405983ee0162154c3870551117e2128f7a88bb16b42f744578b221472226c51b1a0911262c3885a8807160c76043c992be002a1e3ce65086233a2127c5f30cd208946f684c904c9038e127824701c63b3a1ddc04b00a20d0c3b283bb08521cfc397805100960c141a2851b0ea614843a58f430e1e1ac439581330ead0eee3b2804b00a20d0c2068c7f07761d5c39b87230b161d7c6568ccd0b961d2c284859d1dfd0eee028804b05fa0eec194802300ca0aea1ddc4db09be0d121cec10b0b510e4639b83f10ebd0c9e36186c90df10c8e6608d0103820da428d82fd06823c641748efc8637078c0cf8ddc85cb0e7c4db42d3806217e2052c109014a3192163c1171e350b0e05a80bd16ad0af61228d75049107d62c5859113dd06662bb8581135903f62bb80eb8b060f22053c0b51d0502561a98d21081e1a9c35a843480db270427f806d1af61abc3808ded13a101b64e084ff13a21f546f6806b839208940bd858709fe1c0c38086fb160a194432e8c8d18e207643328fab046609a416f81ab02120af2034c1d5014e0252033c24903ea092a01cc58315e100661058ec4802b00e400a8066802f050c610401584e639dc3ad85250b36176c146859b0972103400b806901fa1c6c0368015003201ac122819901d637b438087550e5a0e84393406d9d3e00e4033c06900ce01ac0368760807300e43ad42b7844a1ce201cc2b7007213d416182c719fa1da2163c0150ece0b0e00a8717056e00e448c87850e0e1e5215bc5810afe1f020e5c26d039500fe2c9803e807300e400a87770ed61f044828792854f164c2098e0a8397072c7bf403f8826172a01cc74f002a00e415b858b0ef61e3477887ab1e521bec64682a70f3100e601c803f0e1a19a42f98f291e2e00543ba8787054e1e4215bc015056e3c7438b42b7802a1c5c136871c854f09b436e429587ea16042808d110d85097e37e8211994e27f2078c2b107fe03c20fcc50d0a6503c669389e318e1006e0228688802b0844078801500d2019c035806d0036097c38186fb160a31a466681f90f8908460788715002a1d6c108857700d2019c01c803f00d601b400d825f1eca1c0c37d8b0518d2254c14a849d049a202c78b87a5056231c43c54295802a1d6c108858b04be0a1e38086b104df15dc2d240f1802a01a4033806b00da006c12f86fb18d23334108825f01e2127438086b10f821fec77786bd0fb9097e3ad87150a0608442bb85bc84b3143427a8e0a84231db4034806700d601b400d875b0a061f2c2c080150b7a1c0c37d8b0518d23334407824d093a1e346bd880283f3093424e876b1af61e220c5c415195d05fe17c83f71a7105be0228d24829305ec240412988da33aa075c4fb09ea1ffa06cc4f50b8100f60a18c7a802b00543b880150fa620943cd878f044a20b428185b30af600f401f806b00da2024236817b19ee03ac0948817097a0c6c2c680d917ed04a64048503104a15ec035806d049a12742608f5f1de21eca075c4730d8e3c0440b403b820e042c5ca40158076005c00a8d53026100ee64a87550bc203ac034806d02521e5c13b85e3079e16cc2bd803b007e01ac03684c10ffe0934236880b0b1a12844c38b9d187a2f2c61a86ef0722097c371412981d604a42f18012825301ac03684c101d604a43808de90d7201a4036842b079e00ec01f880509562e7461e8bcb072600e45ac8081007e30f40ef806900ce01ac0368277003630d421a8e850c1619cc137412981d61ac409481338b1a129c4c3412980d601b4293857b02523ba409984c1049904ce21387e08253127425580f1849a1fea075c7cb0bc21f3c3e48577099a1c04358852701d61274253824d0f8903ae77484270f7103661c88600811b15dc703408b8b0a347a00dc08d00f610342938e7501161d842d78529060a1c9c08880fd0e5a104c2c983790e7603ac39087410562006c06c871a80371d04396801b007e1034169874706820db43a784bb01e1036623680d9049a127437c86c10c02089438e41159a623bba088c385060a103479340f1893e30e41cf8bb481d700e401f840281171034293808d00f61ccc045876108221cec38e87270d7a1d1c2c8846f0eb616c41bd80d907ea03ac3a784f50b861c0437282250e3503ae10c85e506da12f42a640e789ea32f206cc57b0ea902362068527011a1d82058c04f009a15cc2b2824e8157013c02584ed09ca081a046c051009e012c20683430a52323c18284e71a1e081c104826b0e6e) (q (ReplayFast.packedGroup 6 0x28630b80a0856b203c5b041b196aa370c5bc40a799c618e47cb40098faa2f1c5aa8c3b014e0b4c30480470012385c33c8c09002a0ad40d88bf88cef1d5439642e18eaa1e9408380330f5602e433b872d183a10c4170467798aa313421886768e5b06b4297872d18891e2631b86390c4a338c6e480f48d331e4c1cd86990f12095e08180d704ad205e67180a68f331b5c66f8e828613035c716412f825e0c22363c86511fe22443a0826d0d8d1dee3b189790e911d0668588fe87c7181c7c7889a805b00b4295874086572ff41178ba2805b00b40a5802d105a205c3cc8793027e053c3d28033020e0f8a016c82d005a0464195402d902e20b44828077022e055c63f802d0ef52416416832b98fe0caa40bc2f1079e04644168113022e31fc1cd881691c70e146414817905e2f9c5d08c2111c602ec40b4741896e35f40db8cb8805b04fc0168eea87c720bc1c283e319060eb43e487550e81238e5d086d7177920b6295882c91af180c3034623815e05721e3c0bd078d038e2b980e280ff041c03f42eb89f2188a03ec2eb00f90c0e28d8f2a85530c0c15445ab8af616aa169c0b505a501fe05a807e8b3b142c7c5449b8b3a126a42dc7370e561d2c2c88d4a905f1e4446f88c907ea22aa3c8c79111520fc445a4809885e372a195ccd9079e0bc4176832b0ef51d063cc84330e9e1d0462280bb035a1cb22efc27f0bbd1fe61c887bf0ff20fd43f542a585da0a92179cba3101230aa0d5cb5d17422e045de82f30dad067e0cf81aa905b09fc73b85e6904b000c71648238dae205e31286371f2919ce04186728f1b376c3c6480f9b862e12405cb691b862d2a0e1c43303850b86170863e901308bc5fe47e198a6318c61140c997a2317c5d18c2b1896042415987c1019231023e0cb831b862d7a3adc7c11701138647488eb1112072c42e44db8eb61f820ffc4db09c207fa402c2291e21200e0198cf88197032c72747ff89e613e442147fb90fa20d443d88690e2e213a063c0c71a651f864b0899a8fbb1f2c4ca47d585be0b6c61d47d3820e042c5cb47cf88120ef23e5c0af016a2ce23e4c8ab11be0ffc44d412b82b604ac05347c58a16143c42f479b8206042c5d8478997822ebc2978bb88ef7102c3cd476b8ef61e241f8876a8f83370c5ae47b98f661ebc1f787f28f671e8c3fc83f70fd51eae5a88b610a5e2d5a3d2cb93174a14bc5cd479b8c0e1e666288c210a5e31823cbcc2117260e4c60b47738ee6314203ac0751ac11e5617883748f2732645ed479187f60fb4469478f860a0bf4205478d86560bf417682bb05460d023b5c4a7131d036e06d8e7c865313742748328848313742748330840f090410340e58ae215bc07240758bc60ef2039c07900e901be039806f079501d603a83ca85c30b641708c1883571dac0d58bed0352304a175ce2105d51a762be86e30d391d6e25584a7132d1b36366875a8f17041c662478987e20ff44c847879f2a327c6e6478589ea37fc751477b941a3b7c50447778092011c0218b6c8edb00cc01b8031167d05d60c181750ed902e605c87768eb71d6c5c3810517191dae0d5876a817302ec05c4777817202fc05b8b488eeb00cc01a8031167900b6014802c8e870bc40668742861f208c18788428983130447384a711c51dc617e8344898312ac7b1435986b20d4444d40e581ca130212bc2571c591b3608386cc81ef040c07b815a835706b40d281ab033e2fc23b5c19f0ed51db623c8574833f05cc0cf476b834e06bc5f7427784ee09123b4c04f036601ea3b3c33f183516e62dc8c5a82d705ac46e476581563ad229cc0bd0a711d6e084810702022ea2254c4b5095e12a450347558eaa315416d8c448eab0b8416c8c4c817302e405a80bd169d02e65a380b917b11b360858103171114e60578b7a82d7129c366416782ce05ac03d45378a72130c29b474f886630723a3c4f50aee27223a1cdf306e91d0662a843318c10c6e081831a8e7f25a405040118092004239dc5071e711cce17383b3079b044c1e6472d809233120b4c16900f50cb626e84e90659068e2f88ce71d01067e39681a3035a067c60241a38e5a2ffc0d18c128e5b06840d781ab18011c9e0858fa68e43044c2fc471d86f6383a370c6e117a11c6e5ad8313187d15560e485548e2f140c7c040158096005238ac045040a028400085f08e13034c71646598b5a1962383c07513ad1b865e4843117851ae634486b911c1030e06180c505351b6e13688548d93013402782448d8f322c7b046c389be136c025805106951b062c2858912c51ae64ad88c88d5f01cc03c82208d332f145e4852f17a501b64a6891700da25d2344c68911aa103c46346898826104445c45b98862313a2a9c4c70aa616e41eb440384da100a2e4c2b11a3a35c21f3c41b0b9108461088f4282533bfc40840ef844a04a206ec3e701ba03ba341c0b50c2919fe06a8fb086370c6c730467b81723a0a2edc3850842176a1cec0bd0b5216941ce8cdc8ce7035c093464b84da362a322c1d5045115ae2cd8f568a7b166c20682731ab50c1e206830704e618aa183c41111e619140ef841100e2103c2068091118d0bce6438e808123167c2908eff19720b446bf8195036e176c2b5851d060e31bc1a582f3018e14f404845db9afe32e40db819505a2167c2908eff0bb60edc6d080fb0226) (ReplayFast.packedGroup 6 0x69455046f78dee2a4a021c0490086293238ac00b05ba2c42389ce5315251c265958b1508622a52383c4a515911b36023804514cd1b1e55d819d1551080629482008d5f019402f83748027237400989b28d3b209c56d88428763138c26e83b0879b0f34543810514c90f36081810b14d50ec61d883ad07991a6e47a88e51e2621dc4728847029223da34cc2d7160d1a0e23a85b7060a363233cc8871f52257233bcd570a750af62d082bc8a870ee402885428c77011431b863b0c4a20942fe403b80762f74084810b171d024623a80908ce7242c4848411120d19c60bd84ff03b90236774808d0dde131c78542e184da0b8471840c9841603221afc2d906bd06562cf88731cd20b340ca46598aee27f2325c57712de160c50d461789f2082c0e381da8ba7164c20a85d28c23179436a446b8d3611aa2fbc2250d39173634d8a008b8312ac6bd45b999ea3d4c2de45b3894e1d1a2a9c577099a1c043588f588a9f160c32c453f859a08a20f3c26d03ce1b72272c51b0586137c46d854e89bf137c2728544866b0cd4715432d97ca154c5e640ad8f9602b45b440dd80160aac19640c381860fec06e40c38186273229dc5b917c9020e040808316710fe619b853f0a763ab21e3c3c70fa20f1c1fc87ae878f0fec1fe879c84bb09741e3455f8ce638446d2455397761a0c5ad42058b0608942fb4003840a1c542f886130006368a000c001198913ee05e86148933081449344718b0210b222bc19704890ad615a88f8886702bc39f442d8b1635120dcc503037109761fd83fd1129096e12e825b00f5108e2bb8d6e81df16cc07743e387c6315a1dac3b518ad0f8e7c68be4878f228c1fc88b4876b316c2178be48767137c272854a875f191c44343598a060d621d6c2f505e215221acc1c90bed0cce5b281e517590cbe17a82f10a990c9600582df05ae2c3218fc7bf0fee0ac43d142e18ce21c4a161c04b00a20d0a0cac195005d03c6465887101e220fa10dce3104ca07244194215842a086c03d42b5911a09b443042a98b82154c2df4203995a33320fdc5071e4507ce6a186b483cf31d432541b989f6210a0d8c411119d01ae381806b0b9905ae0e48456807309b401c40dd87da27d2061c3f1135500b641587fc801300b400482910a560a2400582ab1c9213a426e8475110e25740b58fa9022e04ec0a9814f01ba2cbc51f8743065e0c5c3b540c196ae2f8c5cd8c27014a2fea01ece970c222612004c009036214ac016805905220a2413d828f0182027c01e8c7f0c0e2f9c6148c1116ba0b0c0858047034200c40618c5117ce03641ac8994818314ac016805904f60a2406080c387620912060c02d05120a4413d852b00b2030c02581b90f1a262c72880c105ce07cc2f441b98a5600b402c8155048a0bf408983b306823c6c19941b183620024016828f05220e6c01e8c7f0c0e06e41d8877317ce2ef405e80f6837300f463f860706860ecc06c877307c6237c45588c906ae2f9c5de8e59194906c6016852b00120bf417087070d5e0f3a0d5c3851e4d03667c780d917c610bc62940d9885a10cc5f440c989ea3aa406c4009819200244cf8143005a0a4413d813f022e0a242958c7f073606ac02c8244835720bc0d540c980120324295802d05e231741d88e130226013425181b9033603343b4855f076604fc147829105120c3409d8f470eea1ddc3ad87c1056a202c21787d303620b6c3ee40c9828600260648009005a09ec147829105120bc406681fb022e079a0fdc52b05e231ec62e82fd0736055c19282030e0e20bc5e78bbd16622f9c6db81fb1701080e17880cd03cf1da412240c9805a044c02682f10a120024148828f0512198c089804d09460ed41d9849905e20ec42958c7b0de23174186834d0412055c3ff8e5101921fec3e287410a6a32c475140098a5600b41788c5d063e0aa46ef83eb05221bc413d8289041200240f38c7b069a10341d7820311be1d7c12486c700d208a2101c4f50b821c0c38286b3078a14d421a850d11c1079e29582f118ba377c18680cd048a01643b481b30e0e080c25f842280b7143428588f2801300b40a98291051e0a2402681130946066c0dc800917862e445ef867f17a90026295802d05e2317418682890522377c18f81530766044c026855f0946066c0dc876d00b61f4c00487d50092331405a8b4516822d4c33f8b4c80b70ecc08982f11bbe0c7c3b687d316c2313462180b500b5029e7b8840a805b00b40a680a68173341c0f181e716dd029e0168143105a00b40aa802d014e31ec20540a78172336408d82f5075a25ac05343ad88e202e212bc083078d03d64d78708814f0c34366839b014e2f6c5a580b70759029e0538baf16a22f1405a8256814f02ec05380f502b5029e05d8b8b174e2d0c0538e8281eb18dc31286d701ea1e2406b8b3a875b2e445a58bc30f322eaa170ceb5075a3c1205cc0b9105a0b82211c4c105690b8601682f1079e044c749896b1afe0e6c2608c2517822fac5d280bb104502e6016814d02aa14ac01682e10846185c0a987a500660ec43f087330f2602e40838793136a10c460e867718a9108e2f3840b04fe050c21142e1805a055430b8733005a20b41d881530fc20c34016814d07360b843c94617805a0554416802d0286053405c869885a73b2c47d405b8092016a01ec03d0815))))) (q (q (q (ReplayFast.packedGroup 6 0x902003c02d0026010c0028603000e003408c84e309ba0f3c14c83ac800f00140038b2d001a002c15584e909ba00b401b8145066228e4065818506262c5201bc005165a191c006811900160aac27184e914be355c6b183cf077a1b1c2fc82f107362c241948b15030a0f241a983550092279c47a81090e3a236c2138070802705b4006c00b055611d423c800d00c6013c02886430026247c54c87fd030638ba009c00d00c2018c032806708f2004c0c183cf0c860144027800b08ea2aac55e847b0ff9004e0068643009a29d4081804f00a20c940298041001600dc2b38cc4801b019c002800b055601f4006832905e225ac002800d00160aac04e807d06520bc41208067079e044c09f80e4801b003403e8067000a0ef463f8606801b001454a800d00fa019c23a83bd1aae358c1cd8293165a004c04c807b0bf20bc458487091ea229cc08180498092002c0028b2d05be00dc1c3867d0be206a42b3817315590266005800505262cb416f803701fe045c08d811314be2b9c53980d3035e05ba03ec067000a002c15584750132004c03e8241008602941fd83ed0e0e3874665847513ee198425089ea814b002c155800500fa026439d86c681332c8c002800b055611d425b873b00fb001403388d70085019e04c806700fa138c02884e9009611141a5407d8c86002c02180a506e601f459180a707fe0ac440340a7803e00742e387cd09421f0a052c64300a2013c2b184e3014a2c8c11b8abd0251026640a806680fb0144321804f08ea2af43d34067814e01f406e8099016e116c26e84e30a8e02fc17884eb0ac615c423a84790226019a05bc00500160aac26e8cc708b61114274856f000a0f840ba40a780fa11d425b84dd01ba116c3b78ca28133037403e845b005901f606e842b000a002c01b82ab09c6137423a8477065204b404c8e45014e3d2417389c702ca0f0c029807d033e2a645478a65016e0c441ae80450a92392410a868d018a27fc2fe81bf0799067e002800b05560ca403e80531c8a00dc27184dd033e02dc2a48e49042a07ac06289ff0d9a06fc1e68994833f002c1558e45162e29d41888efa830b11d426d8999140a2672053ce3f0132138c26e80dd088e1514096800500160aac19480a702eb02dc443409981ba1dbc04c412d800a0374215847508ee2a5458a800d025a2cb40ba8e3f1e92271c1cd8a7302060574081800b05ba003423a863d0c761a04254836082eb00142238b2e825b002c0028b1505ba0034215803708ea12dc17a852b1cd63bf4573819b036e042c55f804719c9037659385e5164e04b42258043000a002c15584dd198e13a42b7800507c211d425b80dc82cb00142b78c7c825b001400582ab0652010c23a84b70c06037659180b788ea0b4c36383c907fe0fd44c640a7800a180a021c005163d00b65978005829a0014021806100ca0f3c002806302aa05d40168291009e190c58d804d0dee014419280530082002c01b82ab198a0c3a016c005009e190c031817500a200b2052c64308ea20044068a05164500160a9814d000a3924053815505220292053c289000b13a4002856f1e4e029c02180b701ba07ec20540dd8ac6138c2ef85e6814f02dc0968005008613a42b78f27014d02de06e8155016e002c01b8a9b166e298c23f82df036a05cc56380470f150376021800501ba13a42b786e91f3606f4793815509c6158c2ec8b351f522b6c33940dd89c613742a583af166a2c642188a9a800b05340a98005052203740028e4902aa029654d8aeb1566298c0528a3e81bb0a2400240bf819a0bc40df400582a602fc021800501ba05540a1856309c615bc2b8856909ba05942a483b1067a13b20b2c27f0bce059473b87ce82cb138c1de8599081503760aa847f1ac605d205fc043000a001e17a8d631df9001602183eb00160aac23c8b27017e05540a1814d016e037419c828d030a0c3c0028d95033e11d434d8165098201245864005851a067c389840b07a205940ad8049000a001c31b8e8714f5059634c869c81bb158c27184dd0a92029c2f385d71c0502fe5938043025a029c1e883df02aa0534713828d152628dc52e8aab0e5a090c11784b28087010c2278455164d010e0aa80dd09c6010c228800b09ba11d405f876f0a8a2cdc58c8a3f07920c4c25240bf82aa138c021845109ba0d2423a84b708f2061423f404382da054c021409989c6137423a84b71342152a021c1550856138c26e80991c920a4414480bf0e261c5423a8657096e0ba4295820f00862a4c00582ab001a0d8c289872715c502fe2a2867881331c4c0aa87150856002c1558479017e0614399828d13420694187869102ca00145698a370c72338c04d809903ae144a399c4e309ba11d42a584b708fd1b1e23a8e390e651a460058037001a2652252c4db13310d8e34884a502ca18f434083630d8d1a46005803700ba26543488363151d1cce23a89ca87fb1ecc3dc899307fa1e8218fc00b063e0f1c58f47078e0e002a016c00b055611d4413802c8d3b002c01b869c82eb158c2b7856902e91a7666281070216296223fc00b05561a72021c04303d611fa121c00d14ba090c53e472d801a29746df8a7c816f003454280b7144d1c1e1c98a5c814f002c15584e909ba029a05fc00d151e02fc54246998d32002a252ca81033a2a0a0d2c707094a) (ReplayFast.packedGroup 6 0x65619d8c1a83130b643b34175817a02bc60e833d16e105be56e810b0206041c60f8c15175e2e4c086823d046a0eac0cf416586423c5209ac42f0c4501e618681c100f2305c18b812f813e2d4203cc30d00f20afa094c3151c69046e47483fb1159034e069839301d9031628180c50ca6076208ac04d1a11032628585b28113163c6af85b10af60de4354869501120f5c064822509a21b8a044c3790d521a541ec83d71402022406b86311c7503f64398051032903c62bb858b0ac103762c680dc81c71ab41e286a51c4a10dc21a84fb1985032620783811abe0fb46c88396818b140c2de40b78b3e39a2056c58d0aa500160028206814b0d9c74440a387d620bc641801280df0db4014806f19de024e1e083c309d501be1b6806f19de00a2037c44f005210242a6849d087a0fac051812f0b1601ba039c5771c0901be24e83b318de36ac09780fd053609bc13583a4807336445d1402980523a7c7a2843d017500a601480bb080a102407e807300de0fac48885c30e061c0432886b1007208840528093014e05bc09a850d0b5209440eb409390ce059447c884d0c2e0c4c064403987d603f448885c30e021ac401c80a702de04d47a785a5093a093444e88bf0316233201cc8f9015a3c04062402986da00a4233811b016e06e4206840507d6024c01c40b784321b54138819703fd024e0148467081a10241f5811501e100a6227843d080a10241f58175025200a405b80a501fa1c043588093014e04d42d2849d09be146c1a34093831223aa014c12900e601bc0548e510a360a940148027004a024c1c78f671e9202dc05280fd0ff6060c2cf87010a02290427086b108da067c1118189014e04d42d4832b1ed212040714189837e05920bac11702e904a609482191d1615320b7c16f119d05d61e582f509c905ae2bb849d1c09058620a886e82371034202840907d6046c0b080f1881203f4206841d01e105860cc89b11352260c0fa85110a02352208dc41d07d6102405d843f081a058408ac37b0b02045410c86d50a9a13c424e82950b861c0c582811b1aa222920b0c409080a038a01cc039110a23540b08858807300e44bb416184da108a01cc9f912aa00e44994115852a0292078c895195e229a071c0f1113102ee05d85e300aa02ee20280bb11a602ec20288cf01c602ec27a850d080a10241f5819913fa1c0c38086fb0d661ac463488a9113223442c58e1b04d622141368859022a22e47a781751199045642c81151e9e127412688cc81c702ec20288d4817710144fd840907d60624220845501c602ec45188b505f223dc2868d39118a13dc448837b11f607ac16988f102c2386c6368ee50e1a098c133416189ee0be41bd81610d4e3bcc75341618af6162c27b87590eba1a4c36c86ed1bf207e42d585a706ae0d4434f884b044a05aa05dc20d1e3e02ec44f889703d622747a788a0817708344fd80ba81ff0b2c1db40bb9e521c0c65285010b0210ac05d888d02de07ac476846f0a2232f4130861e81773ca437d8c690e021ac438186b30a023c7c2c080bb03d6143446180a71106386c136826b01fe215a05dc50d1e521bec63487030d9e329418e850105f216043bd80bb041e222c090812304c20584368420f9e521bec2808f4f1d4e0984447420d912a22c445980371ed23d3c0f588ae81c723fc0c484550882102421588b7114a0dec32583eb0a02346418e8ca50e021ac444988f911fa04840918f4f11e607ac47e876301c6231c0568eed0b1e058425a854f0c4107ae2908c6f1bfa0b447ba83890991062620483eb03d60834451820d116a23dc47d818911d10836106889f0a1a13d444a85811e3e170c38186b3112e107469b834d06d60dbc29a825b0412075c2c588a0841b083c14a840d082a34dc1a6820d1e521c0c343831905622392106c50105f214346528f290e061a1c3598dbb0a6214d4040849d035a08540e5820d164a36b210ac88319361674447420f8a0222c42868037081a34dc1a6836b06de096c459858b0aee075c68c82091d5107ae20483eb114a22dc47c88fd031223aa064c50f019106262bd82f9056212ac1938189081a3ada0ebc29b04d6365a0dfc2b1116d0016002823e837b00141fc41b7800a39fa0dac0051d5906a600285ee834f001422640e1800a03820d2c00509dd067e0028574830b03ec2a14175830233446f782cf0c8905be47a8db11181059645288fd116e231c2358f28826b228443c88d10c16230a05bcd83016d038e07188fe825f2284459843b11cd04b6462841511a504a610c8f9c823721244738d7b10f10296452885310d621fc44a889704da029207fccd1030237bc0ea853e81cf217c136888a81cb142c24540e3914a23f446388b70b9a3ca206ec46f094e17da065c24d1115031605680bf9f3223f205dc0e71c3623ba05bcd89114102b647e88a511fe231c08a88b6814f162c2c988c2814b089426240a3914a22dc475843b11fd02762098c5a81331454170407d866a0d0a038c573025d019e04b80ac80a702ec18d40498aca038a021c44f014500de1fb8cad0dfa154417c85591ad60f5a016c6c91009004e12e87c8801b140c2aa400b8b0a1722003c1a70cfd0016003806500c2004c1e7800700860014009800d00160aac18f87f9048204d46654007800e00143018013001a002c15586070296)) (q (ReplayFast.packedGroup 6 0x34e439b40cf80a2013c0258209040202940f2877e814b012c5be40a38586023c048840d199a1c3c35885910146106c05280b58aee3d62052cccd0e1a1fc42dd87cc81470b0c0478091081a3334051840d083610743f187d9199232b43cf40a38586023c0488511014605fc20d85e50fdd028e3a9809f99921c8a048c2c30122107c41840918bc60b0c048841d0fd1024604788290586179440f87d7094e275420d87f4811f0b0c0478051009e148475c408f881a204420f841b10361fb42c588131a961f1a041c5770af61f4203fccb9085101ee2c58c671c35019e7a688f680a71adc377839d199d011e2c48ee680870c14763851b036a328a019c0bb08c100c635e80908043168466881970302148c0c981d5059e126c11480fb1b09000e02280b30005005e00b8b7305162da400b8b73009e2dbc0268b6504f20a245ba8053001d005e0268b65002e008401889a716c500c60108017009e01345b781a116ca0414018814502722da45b3862d061100c659c803100a22de4011814700ce00cc16d82d7170a398c5bb40338042013c0268b6f03422d940828e170bf5008601080630066060c5b54033802e01345b28105045e2d8c0a3814f0276054c5b48b390f962d9c5c08083136e0c24319862707de205a00bcb7f07363e1a008c4df1ecd003e60f80111842003c0a68bda80230044007828b17b500460078bdb00222ebc1f58017028e0bb45c987971345005e019800f17b6046413e86c902d1003e03d8043178a003c3a78016801f010c5e2813b172601ec60e804716a202d40b7800f0286308418a8f9301b501ee03d807f175d01ee0218bc500f604f45c9804716a202d479d8f9480f7308403d842f18460cf45b8804716a2370c610804716a2307c18683170cea305a03dc00f1369011e021813f1789010e02381550085011e0238663175e035c5a8816f00f603ca023cb9302de011c03f8baf1cc203546d1407f983e044c00789b5079e3d441788dd48087011c021811f183e05bc0ac800f184201fc5a881570cc62ebc06b80d3010239bc18b86051c6a18bc1f6812680ff01fc5b88c21008e047c60f800f105e004c05183d111c60e34769855f175d01fe610811f02de003c04f830d05fa20bc1f2833d183a1d3c0c4863e808f047c00780bd016a02bc0ba8c1d16a22dc4611833703760292021c16f008e02f405a80af183a2d445b88165008606ec19d8c171726308404f8c1b061a0aca023cc1f011e045c0238c21183e003c455899f0e9d011e0478151011e198c5d780d702de2d4403d812b183e023c08b800f008e38b460e839b047101ee312807e808f2d443958725001e22ac0688b711c2e307c047811702de05641a6834f06a6033c02388b1065e01ea068c08f183e05bc0078043183a03440a88b5102560c4c069c2c7182d0346021800f18421d3c4554043983e047c0078337067a308c02180a598420f94404408f8f0e2e4a03fc63718c901e60818da6808f02d40cd81a28067003c6b140118022307401982f1183d00ce60f810f001e0f3a008c1471726043c0078137178a03541458c150212052c0a68b5118420c5433d86090c3a03b43cb8f1b183d003e008816d17b6003c5d78107008d00460078baf183e00cc5e28e67002205b45ed842b08ca01e45b886230c6e339c740813f16a101e606f8337011e360437f81308067307c0078baf022600cc215816d17b600442228c2300fe2dc400a819b18420f4c08f8ef506ce0cec39887351132306c03c8c2505b602944ca407f815e375a019c01102da2f6c6108c1d038618dc673842b02522d4405e84651b4a2dc40c4863f061a027a008c199085600445e28141027a2d445c9803300fe2dc2019c011178a10140078f47175d00460b78405081210ac0198e3716a205445c98b51107620fc4258839013e3ca414a8b710e0600443438dba8067003c5d78033008f198c5c94033881202940b7842b02c600cc02340a5816a02bc5a8809f16e1011e023815516a1011e0ae86370c5e035472b858902b2020471a81250a0a08940e481d919e619341288c8d1bea0a6a019c0d5006605bc204800f175e10ac0bc822f02ee30540aa8b51016a020471a8e57014a011c11d8c02814b057431c89950bd60b54157829d0572305a008c10704ad003e0b6800f002230742278c1e802300440b6800f02a22d44008816d17b602f4081800f0856057431c8ce301a23a1404d8c17061a3a2460d80d318460b9405240d382da003c21e8c1e81a305b40078081014b04f45e2401182da2f6c05e810308563cf45c9400f801e03442228c1e801f2f6c610842b1846118c232800f0022305c052813b1725029608185ff01a500460978b71014a10ac008815f01ea2e4a052c39f032900460978b710206308408b8139002a2d440cd8031016a05f431e80a518360e7c008878900f23092097c103184204d431b8ce7025e3a045a8412f9842040c09a86370c4a02bc09c8b931cf21b5c3cb839f1d62306a068cbdb0206308460e8465038618dc31c862519c603445e2812f16e23a6c5a881391c762e4a097c189020630840e1863d0d0202f4215835d061a0c5409740d197b6307405e842b1cb1003e5ed8bc518421114611842b07a6003c172855f18360cec5b8400f81ae040c0578b710676306c1cf860d001e03420ccc16d17b5) (q (ReplayFast.packedGroup 6 0x127424f88190ca2093400c878080db13cc2e187010cba1c0c3288b05044a05ec0e4814908e617043328233095a12bc401400b811621f42c3846d0b6201b41bd800b0f6a1ec4489897309fe05ec11281c9014602ac686866503ba06b405280a1013603a430482330892192432f865b02422c146468601090637c415685ed02e2078c05740ab844a05ec1bd85870c9e197407782310b462692052c1c9044a05ec27f837b0b0e17f430480a501560774327865d01de08c42d18802815f121c0c640ab8142026a052c1c9044a05ec27f858708920e64091809a814712c44d240a181020bec050400b80da0dec43e83f3014605ec00540a380da0fcc27e887d0b0e24a42e187010d2e028a045c8a5116e0dec1f9808a81470dec1f9839481430dec0e48225089209a4336866f160a1ab4638839307b9027e2bd857d0af2251a04ec09303622782049c4111369023e2cd8f5c811b0fc41544089881a00c435c40858d1e0222041c36d19dd01fe0e480c480df1794037404f806a06041388e151bca0ea4167856d03aa013a03ec41d006101d628a85d080e306046f782cd009501be220845508b21144000403387e215dc0464001800200ca010c00100410196000806e80c700040494061800202ea014c0010051017e000807080bb00040b3405580020f9a028c0010945013e00081a8809b00042f4404b800208a2020c00105fd00de000851c806b0004284402f800213aa00fc0010975006e000802e802f061c0f840038a16129c0728e010a61000600b875f003600041b3836d003e000c3a980370e45005e39b801b02da005c030804f009a101420d8c0f0ae61594058824b0506353a00fc0170006007c20a872e803f1cdc206801b00060004028804b06da0d9c18286c309ce1d4c38f872b191e1a0c38c875f0e9609b40698618803b13cc784401b800600041a689b5003600d42c98413003e1ef41c087f90039007e00189b5003600d42c9801f0fe23cfc410401f8ff200041a680030826007c1bc8593086a1ad46a187f2806b005c0018001069a1eec3f287d906f60fb42c58411003b07cc21a401b802e26d40018001069a006c206801d0f761f9400f87e6803b000c2c9801b081a26d4000834d003a0f1c357843500461ad428a8c690b9e09ac052877f0efa11c43bc401d8006171400b89b500c2000411c840706d2179c62b875f07f61caa00dc9b500060074209801a803b005c397401b803a000c2e28017136a01840008239069a01440278c5b181a311c2f385410036316424487c71022007e2c083fb0859007600b89b500c2000411c80030b8a014402787e7082602746068c470bce150400d8c590912204a00bc75f0082012c000801f006a005c0b6804d003a01441dc844f07361cdc39583f517ce2ef405780f68083007c026801d000201441dc844f18fd007e028804d003a1bac1dc401d803e007402a8041082e04c2020c0410ebd015620e840d00061714027875f008237ac03f885a80831034001804f0e46108465c873704061d2a01ac45b08960452011cc8b0b95006e028804f0a82125a001c08300060144025851f0bc6178422f89b50e961d4c3af875707223d3a001c00300aa020a001c0830a3e018c03286f1097a3e24028804f0de61d2a000c01b0ea6008c00082710e310006011808f006a0b0c206804b002e018402f8051009e018c032800100063024605876101660b64562850f04d616bc7b087110e1a19543678041001e0784297852d0dbe1b4c150808501420b12020c26b04120a140f78bd7039a0172001c001011e012c00b805103ca003c142828100822f845f18bdf05b2068408280028083023c02580170a72040c24c4001811e012c00b8051009e01040268bb9175a2edc19980b305b2003c142828117562ec43cd81a1000210ca011c0230096023c00d805f009e018c03a80b90442003a03ac0230e3101760818432806b006c047805100960d0c3a98035084e01d44da8525019e1c8c1a98c4e806b107c161402380a2012c3b2401b811e01f43af801b013e0c340118eaf0bea103421280a30e5d008e38f804b00a238ac055806100be018c032876104da1c6200dc08f00fa006c2cd851880371d7c2d6807d011e0144027804b0036332471587b705ee0c1405585010fea1e0c41485771efa005c57a8c0703d21c0a00dc07d011e30c43af852b004601946818bf500360aec616401b809e301c0ce803500a230bc0258017009a2ecc020829f0036277c5cc401b85b202cc080801b0dce01741af85810d0a1c2c162407d80a2012c03e840d068501f603e82730107018402f806300ca1d8203ec08f04d63324025805100fa12747158305010620843e687f1052a1eb2041cd870b16020c63340d38e460ffc39540cf80a2012c3b840a38eae1c8c68b8736811f1d5c3af808f0586028c2f385d50aee1034028804b084a109c1a282fd07fa033c4fe8705078a034c3d187eb1a2e1f6a069c51f01a23d3c3d340d186a610d2067c7a90fde345c3f140a5809e012c1c540a3811e1784028804b07761e3c7154091844a0262047c0a3011e179440e408f81462084161841d0836018c04784850122019429584bf01461034666870f0d621c4435986cf0a22111c21586cb091a129c0678ee10a6e131c27b84f30fbe0b6477780a501660d7434586410802) (ReplayFast.packedGroup 6 0x3b4c62d400d84f60a441478009051209140d9800d175600941828035027e02145a58b691d02184c3148e3b172201445f2403587d2017c752400d85220a3c4da8039001a0ed40aa832c801b0a3c13d8289052226d401c800d048a002401e84950d7200d201ec28f04f60a2414889b5007200343cd8245036600240aa805902e61f2c0ad86370c4a01e4066879504420c3475e81df0d7200f203cc6e1018201e42188bbe801b09140d98097022e054c0064051827a035c062403985220a3c4da802f002100d60b982f3007100be00483bc8023050c1da400d876a014406c4009936a0034008800911ea038404e80c3116223dc4678d6d11f100361488289051e0ed4006815301f20472006c291051e14ec0068035076a03841b2840a801b0a44147827b186e0ed400880e102860ad40068c5a80230384148828904f60a3c00883b50a7603ac01780f90171004610e821f04320a44144827b0022044c01882bc802301442fc8cd9002103ae1b8840a81d3033433b409d813a23e206fc9b5116e0fec05ec01911fd029602e809b8aee010c1fb8d190df61a9c0b68be708560db42328c51081a107405e83db052a345c63989b707062ef472b810d174100a60a6802880bb179447e805d1186010c78f88b280bb17941b6800f02da1074232404381360174021855d115222e475088ca8137010c02e809b0aee01f42ae80df115223343818b0512f6232a02ec55d11a5010e02e88a30086234a02ec55d113215ac69d88d501d20aac45c809b0b1615dc660849d05de029402e8cfb081a169445486f50dda2c14634868f199a172c7b788cd098614541608d350302217202ecd011982070402e40a5814a00a42298b29064503a6204873a8087141c021409b8aba234204ac8fb11fe21ec2c581e680cf21a44448149106d006647488fb012a1acc74f88f70032219428784f30956019c2994095812a15ac4da4095812a2244336801910ca1b7443d40959d3e23dc04a852506b61aec35586a304d639dc46288fb0b36026c2c78e03081a234c66188b50f2235cc30a8436812b14f404a88d30d7633b445a40958d7610d41f5827319ad006674f88f70032228c2938c950bc626d476a88c5012a109446940199eaa006476a88c48033006446980e90aca09d2074c0191ab2234a06ecf0111e1006647d8e9f11ee22442c789b5116a0f4441783810b6221ec06e80191dba23c203dc16d0bca34aa027c87b00f6219403488b50af622442c583c3078208940278ecb11e2169423786ef1da230cc469407b80d222d42bd88f7112209b403d807d05a50396430888d0e7a21da071c8c1081e233a046c90d011a21e2070c3050355037e7948f7d1151036e5f28c4f017a0f8c0a1815302aa2f345cf8b5b020e04ac1868e890e35033e1fa8d7880071634001408d849e1c346d48cd318ed022635485f3011901a601088f480cb10441f8825e806f01bc2f340258d72033a007c16d00c90036295840d00c226d4006809311fe0fc40108f4f060d003600686f111aa143446989b5081a0024438853b069a1e1404484a71f09003620686f111aa1434469828f001e20fc1058859110a0034135828b0012052c2d080bb004a01a400d803701fd035e08b805081ab16042dc403980722efa01ecb5f007a2e0a069c0e11da5033e2148be8803b127c37c86bf0039032e2d78c691aba180200cc40f003102ae1bd83811289023e24e84a7049a21d203ac07d11d9008644788fb01d613d406585c30df631a401088dd011e23f410888c301563e14666807511de1af443140ab811e23f429588fb01d6032c01088dd0422230c79280aa819723ec01080cb11b9023e47d802111ba023c065c3fb1165023e796859b0196008446e88fb01d6230c27a85c30e0a0f1437d86a70e021a843818651011e234420783810d8a135c06788490872038c21b85950c2a23bc79083a2819f230c065808f11a21494431838111f603ac27a85c30e02008446e840f0e0a0f1435087030d66038c21a84370b2a0d6c30a88ef07460b04249849d05d62122065c02111ba23ec07588c30a4a13d42e186fb0d4e389446884250135008643c88fb111e14ac01088d1080a3bdc05540218ad623f447d888f1d461bec63488d91186323438186b309ea072c43182250a1a21240658271004223bc23785910a9d02ae47a8879109213d405540019e060002065c1c907aa09a2044c0891199031606c8465136902ee11381d0817316846ce82488167183c47c40b1825a23fa012c025005616840c240af80521192055c1c9040902962218441083a00a2021c5b70085028e2bc85968017002c47540a190fa21a4136884e813709cc25c40458206035c02280bd1bb101860308462812f054c1da408583ee3aca038cde500db075403840198dde0214376400b80160064283806d06e6102417e8dd3198e0b8c71586111ca101b60058019116e026c03687030df62c1432886a7012e1034050409786f60f5c26b80a305563c5c04b887d0ce22132051c37b07ae131c360808b090502861b482fd0a0e0c0c1718f7081370fb44dc408b90fa05ec426406d9a9a23fa00cc06d003222dc0458981125e25fc1fa847d121d022e00c897c80db21f400c88b713020fd44be890f0292127424f80ca803321f447c88b70d82213447f84f307ea170c0a4806d0e06)))) (q (q (ReplayFast.packedGroup 6 0x400e884f0a2a0094011401d803a001c2c580010aee00c42de80230e021444358887504e201c2018c001004b140c41a40238b1600042bb89b5054e382c437840d01260384438401d8b1600042bb89b509ea14340328259054e21c420680e110dd006600085ad11e6231c02388b6801b3c1c000c031017a23ec2c58045001a32a42e5840d004600647b58053009e016c01286bd11e222d40b6800112920d34451801d11d1016e01180bd0062014c02788fb0b16011400685cb081a05b40304053817a23ec2c58045001a32a47b5803104d6172c2068007006e00e4028803500ba07fc248805e806302f447d858b008a003401185cb0222342a006c8910e1a19a4006887b00ee01ea006c023023e00c44518053116a0dec1e8800d0062228c02d870d0d52018c1eb8059105d018e00683d10062228c05e840d00d2342a018c8fb116a047c3888b05008a008c05e858b18f6234c644840d006223c44bd88e8801b016c47d88b50af61c3405e858b0eba1d64031808709aa073c006405b823e1c3c268807500b6228a03ac02305f231ec46940638e2202f42d780450ab623a202dc8b5004602f447d858b10f6089424080539bd6234a022c023017a145428888650d7a23c2011c8b5017a008c28888f10a2a2194126849d1122132c46288fb0b5e01e445d402380ea231405e88fb0b161d6402988a3116a016c03189b50026104c01f802319021c3c1a786a10d62357c7768eef035e0112031cd3d00e9016e45a8053114602f447d858b0032234c0588c8880a723a446288fb003202f445a805311a602c43338d9b0e1e1ac403180a311e1014e45a88e900ea047c46280bd11f6162c2db80530e1e274c2e5405391f602f42c586b11dde028c694849d11e2016c031840d00a501ee112826880eb224403a8079844a21ea021c037008501d603a866b04d201de0e4884a80eb231405e88fb0b161ce443288b50d6223ec05e85af0af60de47778d7701b90166003803d006e0162004c0a50011013e295804e800f001c004404380860022034c07b0011003e007800880c314ac03040639082002202fcf67001101761d9800880b707ec00440599e62002202bce9f00110106020800880a7069c00440519946002201ec51b001100ee28b800880730db400440378bca002201ac54d001100ce7b4807d115d00be0178068805315dc1f883810b1e00cc6d78ed7074e10dc21a82db021608aa004c8b111ee00241fd80291a9a2392014c02911f200d42c588f4806b1bec63487010d4200a447c8009111a23dc79f891d119e218401a8ccd11da06042ed82c11922230201ac0290012223421588f70b021034059838510ee359c112811f06b2211a014c2730b3600a470188ce80530f44139874d0ea2002447b85811cee230407188f5195e33542dd858f00a500361bd837f06fa18d2004c9b511ee00341fa83ff119e227c20c888d118223d42b588f910ee089407280090e020352006c9b5111a23dc2c085ad11ea15ac47c8877044a35a407287010012230461988cf06f635dc03a40098d6223dc2d680471dde3c044764007852200242838219043e0a3c0038373081211a418080a90a0e146c7c18cc705463b6a004c27b000e0a447bc8035001202f401480a511490026147827b0432001c148800d006a00dc206855d1ef200242c180290072029c0f3803b0136214a01dc8c31262062c4994039814a21fa004c8910432002446189370b26079a004c22504323dac2958008806f0db47bc80af005e2194448873d017900d6003806305220a3c041400d84f6001c7bc82910432003403180a1186d003643c809f04f6001c7bc8291043200342ae8035015600dc01c816110f900e66a88951195e250a01bc3f700ad00d649c890712561c5c4ac400d84f6001c7bc82910a5600344b8894b129e24ec4a0851504da174c2ae8956805f017447d40258a5600da008c89310fa21342c18358801b25b410c892c8013361c38686690b16026475d8265099e072473d89250432240a003c009005e00940068219000e10340088937012221e2008c219081a0044480826d0119004610c82090e2e21e40088934801300942c5802f001a08640048007081a08243fd81e710ca20cc008885c805f00940068007081a08644288515106e223c1858890804b002405e864b0412224c42688eb011601fa008c57f002100360068068802305ec03f400d800e00242068209001a02f4425889111ee13e404a895310ca1c443598ee101ba07e2006c007001226d420682090aee003400888f9109a224c27a84cd03921c0c38086510d62076c012850f10ce093435e849d1dd2231a012c577099a1c0c35986550e8e37ec24e8dc3049a02dc00b886680230824003840d001200342bb858b04b2001c4da8291051209ec14780e50426085c22b81810e420ce406d400d8aee003447688f9108e16342888e0c801b016c27a80c91cf623ca004c2911ac1001e148827b0bba0a44144828f001226d4003800d005e0ed429d815302aa00ec5ad8be5179a2ca404081bd08662dfa006c143077a0ed2003c009001a26d4148828f000e1a242db80111ace15940db80d301d201dc29d8ebd06e900464da8009001a0a441478010800f002400689b505220a3c00380119b020042003c291021a2e8c1448c2b17a2001c5fe8db90056) (q (ReplayFast.packedGroup 5 0x185c1f880d1093a370c00b80b6800b09cc73b862b0a4a166c2da818103fa065c19f82cd052e09dc0248247000a0754016401b800215dc09984a71dd2229a00ac001117e1d1401488cc8027000400e85830062004c00a801b110a16fc201870310b22c14126883f093a35ec465401b802a004c2428001003a160c4da85bf0e021bec6348c8d007a00ec012859f00360894201821b10c6008c20983a10db500960098015007e0004012824c807f00741128001136a004c00a803d000e160c2df86fb191a31a43818b05060a01142c98413007e2fcc06584cf04d60ddc03d811f03fa0fa201ec0010c36176c4418403008e215a00dc8510a2a00fc2ed8882802b26d400083fb110226d400e800107f620ec3948c7900d6046a009c015105e26d4000801d009e164400a83fb003600f411283eb0b06014c009811f06b220ea009c041002500f6112873910a9006e4da8001002a0fec4404015809e16442888001003a160c4da85bf0e061bec32886cf18d2333465d803f081a0054182801b003e31ec08f804b106e013438086b1007a3d6c010404d90a2071c02682c1091e078c6868888809b0d2c0638340809700042c182250e720d64419401f91060adc42b401b936a013c000801d0b0616fc37d8c69199a005418285b7081a144401f859108de14a400d81a509e2007c441883d044a153c1ac83771b79007e4da8001003a013c28885830b7e1bec634803f199a005400d8305081a1c0c3678591070a013200dc3050002160c2df86fb18d233342068c8d038a074c0ea801f023e01ec44180010b0616fc37d8c690222333200ac9b5009e000400e85830b7e1bec6348ccd197609ac20687030d9e1c042c8851108de00c42e285ad110a20fc34482250e72140c0e486e510b213641bb852905ee01340e981d5003600541a0401b8b420b04165848f0096006c0c38ebe802b14442c8804d0b420edc27383bf0226358c00a404d8a52168402d83b706960efc1a0811311b600540c7804c80b714a416082c9091e061c026405380021644237858309ea09642a7840d0aad013e0188001003a160c4da88cd111608940278413117e31ec08f83591089013e00089b5009e0fec457404f908a000400e8583111626d42df8705078a1c0435882250e8a1d2401888cd06b2047c63d88ef117e3b5c774825504a610d46b28436806326d4000801d0b06382404980890e1a33341f88031008e23bc000858b1e7e22ba023c0010b0616fc3818b05008b093424e86bd107a35ec45e40318002160c2df8703160a00c42018833193a12746bd885c806300044418c9b004b1274033402390be176c42b401d90f2) (ReplayFast.packedGroup 4 0x23c6198eef10dd004e002802f000215dc002801303da005c00a886f00fa21d200ac013000215dc0f6858b0cb21bec6348cab04d6005400b837b0e021ac434b87030ca213d400285ad0032006c11685a9072e134c11781d9107a01f4422401b800a05b400086590e021ac42bb82090a5e16a400280010b5a094414d822d00de2c7422d8b12803300042c584f500e5005e7a78000802b000432c87010d6215dc00288a700fa3d6c457401387a2162c0008577000a0fd4436883b18f2096438086b11eb600ca008c4f102d5001600280130022002c46a40118026001400888f30bb600140098893000a004c46388fd0b1e21f41128001116e037c1bc845d11d500460008005002621f42428893044a005c6b4870100320014009887d0002224c112801518f6047c0084017800a004c06f401588de001400988d511fa163445b89b500020fc4002801310fa16b41bd822d0e02033a002c00100ae09cc0108577136a13d42de87030e021c1432886550d661a8435883c51ac218ac73b8425081a006c00a8005002e3ba424e8873016e0b040c38daf10b220fc0e3850f0416185c6fd8f90802f26d4000805704e600842bb84f50b7a1c0c3598d610e021a843588705078a39dc3158425081a006c00a80050caa194441e885711720bac0e3850f0416))) (q (ReplayFast.packedGroup 3 0xc43e88b7000213d4002802f002601f4463858f06f20032009c005000621f4017800111e602fc2c682871d4500362a788928007000427a8005005e162c00980151d461c043588003115222140e5822510b2003445c807d016a2332006c6b107363bbc780800c80070c140008ea30e021ac438186b30d9e15dc2c58259081a03c4135850d09ea005c44086db0a52000c457806d19a1005e000858b01e209ac00b8305000a01546078f6d0092064400f401780023a8c38086b101e209ac00280ad1dde3bb424e825100aa303c013802b0aca03f405d80e6802b004c438886d000200140178577099a03c438086b10142) (q (ReplayFast.packedGroup 1 0xbc00180430016001c01b8001112a003c00440078b16001401b800700020fd401c8051002200d2005c0050006002c02140038006003423688ea801b) (ReplayFast.packedGroup 0 0x50ad600140018059000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19479 : (runProg 6 (evenMask 217) (s19479,get4 s19479 0) p19479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h64 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124) u126 126)
  have good : Claims4 f s19479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4680 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1178,Z5843,Z1178,Z1178⟩,⟨(R Z2374 u14 14),Z7576,(R Z2374 u14 14),(R Z2374 u14 14)⟩,Z3357⟩,⟨⟨(R u1 Z180 1),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1637 96),Z6294,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2582,Z3647⟩,⟨⟨(R u4 Z548 4),(R (R Z5070 u86 86) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 Z1907 117),Z6622,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2761 53),Z3876⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z5586 u93 93) u126 126),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u57 Z2095 57),(R Z7033 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2952 57),Z4251⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4724 u124 124) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1231 u86 86),Z5958,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u103 Z2438 103),(R Z7684 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3418⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4999 u15 15) u79 79) u124 124),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u1 Z1672 1),Z6358,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,Z3719⟩,⟨⟨Z618,(R (R Z5182 u86 86) u114 114),Z618,Z618⟩,⟨Z1963,(R Z6678 u44 44),Z1963,Z1963⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z4074 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z5701,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2210 u44 44),(R Z7169 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4484⟩⟩,⟨⟨⟨Z88,(R (R (R Z4914 u15 15) u79 79) u86 86),Z88,Z88⟩,⟨(R u91 Z1381 91),(R Z6028 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2483,(R Z7816 u64 64),Z2483,Z2483⟩,Z3477⟩,⟨⟨(R u68 Z361 68),(R (R Z5025 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1765,Z6438,Z1765,Z1765⟩,(R (R Z2718 u114 114) u124 124),Z3775⟩,⟨⟨(R u78 Z687 78),(R (R Z5361 u90 90) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z2024 103),(R Z6747 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2902,(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5778 u106 106) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2273,(R Z7292 u64 64),Z2273,Z2273⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4933 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1461,Z6162,Z1461,Z1461⟩,⟨Z2502,(R Z7851 u64 64),Z2502,Z2502⟩,Z3583⟩,⟨⟨(R u65 Z427 65),(R (R Z5041 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1837 4),Z6502,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2741 117),Z3833⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z5405 u90 90) u114 114) u124 124),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z2055 u39 39),(R Z6883 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2929 57),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨Z1132,Z5819,Z1132,Z1132⟩,⟨Z2342,(R Z7473 u64 64),Z2342,Z2342⟩,(R u96 Z3299 96),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4690 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1182,(R (R Z5855 u114 114) u126 126),Z1182,Z1182⟩,⟨(R u78 Z2389 78),(R Z7617 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3375⟩,⟨⟨(R u1 Z193 1),(R (R (R (R Z4973 u15 15) u79 79) u93 93) u114 114),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6314,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2623,Z3677⟩,⟨⟨(R u4 Z560 4),(R (R Z5081 u86 86) u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1914 117),Z6638,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2806,Z3880⟩,⟨⟨(R Z938 u27 27),Z5675,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2125 121),Z7042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2956 57),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4728 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5974,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2450 u79 79),(R Z7729 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3425⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5013 u15 15) u79 79) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1706,Z6378,Z1706,Z1706⟩,Z2673,Z3735⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5192 u86 86) u126 126),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1971,(R (R Z6688 u44 44) u64 64),Z1971,Z1971⟩,(R u117 (R u103 Z2848 103) 117),(R (R (R Z4083 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z986 4),(R Z5763 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2217,Z7191,Z2217,Z2217⟩,(R (R Z3075 u44 44) u64 64),Z4500⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z4918 u15 15) u79 79) u86 86) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z1390 91),Z6054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2487,(R (R Z7826 u44 44) u64 64),Z2487,Z2487⟩,Z3501⟩,⟨⟨(R u68 Z373 68),(R (R Z5029 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u103 Z1796 103),Z6450,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2725 53),Z3782⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z2028 103),Z6787,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2908,(R (R Z4103 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R Z5782 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7387 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3231,(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1472 u30 30),Z6186,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2506,Z3591⟩,⟨⟨Z456,(R (R (R (R Z5045 u15 15) u79 79) u114 114) u126 126),Z456,Z456⟩,⟨(R u68 Z1854 68),Z6526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2747 117),Z3841⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5411 u90 90),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z2059 103),(R Z6945 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2939 121),(R (R Z4134 u86 86) u93 93)⟩,⟨⟨Z1141,(R (R Z5825 u114 114) u124 124),Z1141,Z1141⟩,⟨Z2347,(R Z7487 u64 64),Z2347,Z2347⟩,Z3317,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4700 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1207 u32 32),(R (R Z5862 u114 114) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2404,(R Z7629 u64 64),Z2404,Z2404⟩,Z3384⟩,⟨⟨(R u65 Z213 65),(R (R (R (R Z4977 u15 15) u79 79) u93 93) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u94 Z1647 94) 96),(R Z6329 u44 44),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,Z2649,Z3696⟩,⟨⟨(R u68 Z580 68),(R Z5134 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1935,(R Z6654 u44 44),Z1935,Z1935⟩,(R u53 Z2817 53),Z3884⟩,⟨⟨(R u91 Z954 91),(R Z5684 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2145,(R Z7081 u64 64),Z2145,Z2145⟩,(R u57 Z3010 57),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4732 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1310 u30 30),Z5998,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2463,(R Z7786 u64 64),Z2463,Z2463⟩,Z3443⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1729,Z6394,Z1729,Z1729⟩,Z2680,Z3756⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5255 u124 124),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1975,(R Z6700 u64 64),Z1975,Z1975⟩,(R Z2880 u64 64),(R (R Z4089 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),(R Z5767 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2222,(R Z7247 u64 64),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57),Z4509⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4923 u15 15) u79 79) u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1394,(R Z6082 u44 44),Z1394,Z1394⟩,⟨Z2492,(R Z7839 u64 64),Z2492,Z2492⟩,Z3531⟩,⟨⟨Z387,(R (R (R Z5033 u15 15) u79 79) u124 124),Z387,Z387⟩,⟨(R u103 Z1808 103),Z6470,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2731 53),Z3801⟩,⟨⟨(R u78 Z696 78),(R Z5389 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z2042,(R Z6828 u64 64),Z2042,Z2042⟩,(R u57 Z2914 57),(R (R Z4107 u15 15) u79 79)⟩,⟨⟨(R u53 Z1043 53),(R (R Z5788 u106 106) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2295,(R Z7396 u64 64),Z2295,Z2295⟩,(R Z3235 u64 64),(R (R Z4584 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6214 u44 44),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3596⟩,⟨⟨Z493,(R (R (R Z5049 u15 15) u79 79) u126 126),Z493,Z493⟩,⟨(R u68 Z1862 68),(R Z6582 u44 44),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2753,Z3860⟩,⟨⟨Z833,(R (R Z5417 u90 90) u126 126),Z833,Z833⟩,⟨Z2068,(R Z6981 u64 64),Z2068,Z2068⟩,(R u121 Z2943 121),(R Z4186 u86 86)⟩,⟨⟨Z1152,(R Z5830 u126 126),Z1152,Z1152⟩,⟨Z2351,Z7520,Z2351,Z2351⟩,Z3327,(R Z4640 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1217 96),(R Z5868 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2428,Z7671,Z2428,Z2428⟩,Z3412⟩,⟨⟨(R Z249 u14 14),(R (R Z4994 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1652 96),Z6342,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2663,Z3712⟩,⟨⟨(R u68 Z590 68),(R Z5165 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1945,(R Z6670 u64 64),Z1945,Z1945⟩,(R u117 Z2834 117),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z966,(R Z5694 u114 114),Z966,Z966⟩,⟨Z2161,(R Z7144 u64 64),Z2161,Z2161⟩,(R u121 Z3037 121),(R (R Z4410 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z1373 91),Z6014,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2478 u64 64),Z7801,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3470⟩,⟨⟨(R u4 Z347 4),(R (R Z5021 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1760 u106 106),Z6422,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2714 u114 114) u124 124),Z3760⟩,⟨⟨(R u78 Z683 78),(R (R Z5332 u90 90) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z2008 103),(R Z6730 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2885 u64 64),(R (R Z4093 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R Z5773 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2237,(R Z7282 u64 64),Z2237,Z2237⟩,Z3175,(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4929 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6126,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2496,(R Z7846 u44 44),Z2496,Z2496⟩,Z3550⟩,⟨⟨(R u65 Z415 65),(R (R Z5037 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1825 4),Z6486,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2736 53),Z3826⟩,⟨⟨Z758,(R Z5396 u90 90),Z758,Z758⟩,⟨Z2047,(R Z6876 u44 44),Z2047,Z2047⟩,(R u57 Z2921 57),(R (R (R Z4113 u15 15) u79 79) u126 126)⟩,⟨⟨(R Z1098 u30 30),(R Z5802 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2318,Z7428,Z2318,Z2318⟩,Z3258,Z4592⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z4949 u15 15) u79 79) u90 90) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6262,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3635⟩,⟨⟨(R u91 Z529 91),(R (R Z5053 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u53 Z1879 53),Z6606,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2757 53),Z3868⟩,⟨⟨Z875,(R (R Z5564 u93 93) u126 126),Z875,Z875⟩,⟨(R u57 Z2086 57),(R Z7021 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57),(R Z4216 u106 106)⟩,⟨⟨Z1163,(R Z5836 u124 124),Z1163,Z1163⟩,⟨Z2359,(R Z7551 u64 64),Z2359,Z2359⟩,Z3351,(R Z4668 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4682 u114 114) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1179,(R Z5845 u126 126),Z1179,Z1179⟩,⟨Z2376,(R Z7577 u64 64),Z2376,Z2376⟩,Z3359⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4970 u15 15) u79 79) u93 93),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1639 96),Z6298,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2585,Z3649⟩,⟨⟨(R u4 Z551 4),(R (R Z5071 u86 86) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6626 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2762 53),Z3877⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5664 u106 106),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u57 Z2102 57),(R Z7035 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2953 57),Z4252⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4725 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,⟨Z2439,(R Z7686 u64 64),Z2439,Z2439⟩,Z3420⟩,⟨⟨(R Z304 u39 39),(R (R (R Z5000 u15 15) u79 79) u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u65 Z1689 65),Z6366,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,Z3721⟩,⟨⟨Z619,(R Z5186 u86 86),Z619,Z619⟩,⟨Z1965,(R Z6682 u44 44),Z1965,Z1965⟩,(R u117 Z2845 117),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),(R Z5702 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2211 u44 44),(R Z7171 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3061,Z4488⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z1386 91),Z6042,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2484,(R Z7817 u64 64),Z2484,Z2484⟩,Z3489⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1787 u39 39),Z6442,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2721 53),Z3776⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z5362 u90 90),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u103 Z2025 103),(R Z6763 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2904,(R (R (R Z4100 u15 15) u79 79) u114 114)⟩,⟨⟨(R u68 Z1016 68),(R Z5779 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2275,(R Z7306 u64 64),Z2275,Z2275⟩,(R Z3183 u30 30),(R (R Z4568 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1464,(R Z6166 u64 64),Z1464,Z1464⟩,⟨Z2503,(R Z7852 u64 64),Z2503,Z2503⟩,Z3585⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1848 68),Z6510,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2742 117),Z3835⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5407 u90 90) u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2056,(R Z6900 u64 64),Z2056,Z2056⟩,(R u121 Z2936 121),(R (R Z4119 u15 15) u79 79)⟩,⟨⟨Z1134,(R Z5821 u126 126),Z1134,Z1134⟩,⟨Z2344,(R Z7478 u64 64),Z2344,Z2344⟩,(R u96 Z3300 96),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1186,(R Z5856 u114 114),Z1186,Z1186⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z7622 u64 64),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3378⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4974 u15 15) u79 79) u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6318,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2634,Z3690⟩,⟨⟨(R u4 Z563 4),(R (R Z5087 u86 86) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 Z1917 117),Z6642,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2807 53),Z3881⟩,⟨⟨(R Z941 u27 27),Z5680,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2126 121),(R Z7052 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3000 57),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4729 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1290,Z5978,Z1290,Z1290⟩,⟨Z2454,(R Z7731 u64 64),Z2454,Z2454⟩,Z3427⟩,⟨⟨Z334,(R (R (R Z5014 u15 15) u79 79) u106 106),Z334,Z334⟩,⟨Z1712,(R Z6382 u44 44),Z1712,Z1712⟩,Z2677,Z3738⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5200 u90 90),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1972,Z6690,Z1972,Z1972⟩,Z2859,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z987 4),(R Z5764 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2219,(R Z7201 u64 64),Z2219,Z2219⟩,(R (R Z3078 u44 44) u64 64),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z4919 u15 15) u79 79) u86 86) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1391 91),Z6070,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2488,(R Z7831 u64 64),Z2488,Z2488⟩,Z3505⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u103 Z1802 103),Z6458,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2726 53),Z3784⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u103 Z2029 103),(R Z6792 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2909,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5783 u106 106) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7390 u44 44),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3232 u64 64),(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,Z2507,Z3593⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5046 u15 15) u79 79) u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u68 Z1857 68),(R Z6530 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2748 117),Z3854⟩,⟨⟨(R u78 Z799 78),(R (R Z5412 u90 90) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u103 Z2061 103),(R Z6958 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2940 121),(R (R Z4150 u86 86) u106 106)⟩,⟨⟨Z1146,(R (R Z5826 u114 114) u126 126),Z1146,Z1146⟩,⟨Z2348,(R Z7488 u64 64),Z2348,Z2348⟩,Z3319,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4704 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1213 96),(R Z5864 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2407,Z7641,Z2407,Z2407⟩,Z3385⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4978 u15 15) u79 79) u93 93),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z6330 u44 44),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,Z2660,Z3707⟩,⟨⟨(R u68 Z581 68),(R Z5137 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1937,Z6657,Z1937,Z1937⟩,(R u53 Z2819 53),Z3886⟩,⟨⟨Z956,(R Z5685 u126 126),Z956,Z956⟩,⟨Z2154,(R Z7117 u64 64),Z2154,Z2154⟩,(R u57 Z3011 57),(R (R Z4382 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1313 u30 30),Z6002,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2469,(R Z7787 u44 44),Z2469,Z2469⟩,Z3445⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1734,(R Z6398 u64 64),Z1734,Z1734⟩,Z2681,Z3757⟩,⟨⟨(R u78 Z679 78),(R Z5289 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1976,Z6702,Z1976,Z1976⟩,(R Z2881 u64 64),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5768 u106 106) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2224,(R Z7264 u64 64),Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57),Z4510⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4925 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1409,Z6094,Z1409,Z1409⟩,⟨Z2493,(R Z7841 u64 64),Z2493,Z2493⟩,Z3534⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5034 u15 15) u79 79) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1815,(R Z6474 u44 44),Z1815,Z1815⟩,(R u53 Z2732 53),Z3803⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z5390 u90 90),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z2044,(R Z6838 u64 64),Z2044,Z2044⟩,(R u57 Z2917 57),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),Z5789,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2299,(R Z7397 u64 64),Z2299,Z2299⟩,Z3237,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4945 u15 15) u79 79) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6218,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3611⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5050 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u68 Z1863 68),Z6594,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2754 53),Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5531 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2070,(R Z6991 u64 64),Z2070,Z2070⟩,(R u121 Z2944 121),(R Z4187 u86 86)⟩,⟨⟨Z1158,Z5831,Z1158,Z1158⟩,⟨Z2353,(R Z7534 u44 44),Z2353,Z2353⟩,Z3331,(R Z4644 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1218,(R (R Z5872 u124 124) u126 126),Z1218,Z1218⟩,⟨(R u103 Z2429 103),(R Z7672 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3413⟩,⟨⟨(R Z250 u14 14),(R (R Z4995 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1657 96),(R Z6346 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2665,Z3713⟩,⟨⟨(R u68 Z592 68),(R (R Z5166 u86 86) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1948,(R Z6672 u64 64),Z1948,Z1948⟩,(R u117 (R u103 Z2835 103) 117),(R (R (R Z4058 u15 15) u79 79) u90 90)⟩,⟨⟨Z970,(R (R Z5695 u114 114) u124 124),Z970,Z970⟩,⟨Z2189,(R Z7162 u64 64),Z2189,Z2189⟩,(R u121 (R u91 Z3038 91) 121),(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1375 91),Z6018,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7802 u64 64),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3471⟩,⟨⟨(R u4 Z351 4),(R (R Z5022 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6426,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R Z2715 u114 114),Z3761⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u103 Z2010 103),Z6732,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2895,(R (R Z4094 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5774 u106 106) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2238,(R (R Z7286 u44 44) u64 64),Z2238,Z2238⟩,(R Z3179 u64 64),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4930 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6138,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2497,(R (R Z7847 u44 44) u64 64),Z2497,Z2497⟩,Z3563⟩,⟨⟨(R u65 Z418 65),(R (R Z5038 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1828 4),(R Z6490 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2737 117),Z3827⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5399 u90 90),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z2050,(R (R Z6877 u44 44) u64 64),Z2050,Z2050⟩,(R u57 Z2922 57),(R (R (R Z4114 u15 15) u79 79) u126 126)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5805 u114 114) u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2319,(R Z7433 u64 64),Z2319,Z2319⟩,Z3259,Z4596⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6266,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2576,Z3641⟩,⟨⟨(R u91 Z535 91),(R (R (R (R Z5054 u15 15) u79 79) u124 124) u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u53 Z1891 53),(R Z6610 u44 44),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2758 53),Z3873⟩,⟨⟨Z882,(R Z5568 u93 93),Z882,Z882⟩,⟨(R u57 Z2089 57),(R Z7026 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2949 57),(R Z4242 u124 124)⟩,⟨⟨Z1165,(R Z5837 u126 126),Z1165,Z1165⟩,⟨Z2360,(R Z7556 u64 64),Z2360,Z2360⟩,Z3352,(R Z4674 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4686 u114 114) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1180,Z5846,Z1180,Z1180⟩,⟨(R u78 Z2378 78),Z7586,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3372⟩,⟨⟨(R u1 Z188 1),(R (R (R Z4971 u15 15) u79 79) u93 93),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u96 Z1640 96),Z6302,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2613,Z3651⟩,⟨⟨(R u4 Z554 4),(R Z5072 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6628 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2763 53),Z3878⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5665 u106 106),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u121 Z2121 121),(R Z7036 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2954 57),(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4726 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),Z5966,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2441 103),(R Z7687 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3422⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z5001 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u65 Z1692 65),Z6370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2670,Z3722⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5188 u86 86) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1966,(R (R Z6685 u44 44) u64 64),Z1966,Z1966⟩,(R u117 (R u103 Z2846 103) 117),(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z982 4),(R Z5706 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2212 u44 44),(R Z7172 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3073 u44 44) u64 64),Z4494⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z1388 91),Z6046,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2485,(R Z7822 u64 64),Z2485,Z2485⟩,Z3493⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1788 u39 39),(R Z6445 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2722 53),Z3778⟩,⟨⟨(R u78 Z689 78),(R (R Z5373 u90 90) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z2026 103),(R Z6778 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2906,(R (R Z4101 u15 15) u79 79)⟩,⟨⟨Z1023,(R (R Z5780 u106 106) u124 124),Z1023,Z1023⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7342 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3211,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1469 u30 30),Z6174,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2504,Z3586⟩,⟨⟨Z436,(R (R (R Z5043 u15 15) u79 79) u114 114),Z436,Z436⟩,⟨(R u68 Z1851 68),(R Z6514 u44 44),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117),Z3837⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5408 u90 90),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z2057 103),(R Z6916 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2937 121),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨Z1135,(R Z5823 u114 114),Z1135,Z1135⟩,⟨Z2345,(R (R Z7482 u44 44) u64 64),Z2345,Z2345⟩,(R u96 Z3310 96),(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5860 u114 114) u124 124) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2401,(R Z7624 u44 44),Z2401,Z2401⟩,Z3380⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4975 u15 15) u79 79) u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z6322,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,Z2635,Z3691⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5112 u86 86) u93 93) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1924,Z6646,Z1924,Z1924⟩,(R u53 Z2808 53),Z3882⟩,⟨⟨(R Z942 u27 27),(R Z5681 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2128 121),Z7071,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3001 57),(R (R Z4302 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4730 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1291,Z5982,Z1291,Z1291⟩,⟨Z2456,(R Z7775 u64 64),Z2456,Z2456⟩,Z3428⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1720,Z6386,Z1720,Z1720⟩,Z2678,Z3739⟩,⟨⟨(R u78 Z632 78),(R (R Z5206 u90 90) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1973,Z6694,Z1973,Z1973⟩,Z2875,(R (R Z4086 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),(R (R Z5765 u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2220,(R Z7226 u64 64),Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1392 91),Z6074,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2489,(R Z7832 u64 64),Z2489,Z2489⟩,Z3527⟩,⟨⟨(R u68 Z379 68),(R (R Z5031 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u103 Z1803 103),Z6462,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2728 53),Z3786⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5381 u90 90) u106 106),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z2030,(R Z6805 u64 64),Z2030,Z2030⟩,Z2910,(R (R Z4105 u15 15) u79 79)⟩,⟨⟨(R u53 Z1039 53),(R (R Z5784 u106 106) u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2293 u124 124),(R (R Z7391 u44 44) u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3233 u64 64),(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1568,Z6202,Z1568,Z1568⟩,(R u57 (R u53 Z2512 53) 57),Z3594⟩,⟨⟨(R Z462 u14 14),(R (R Z5047 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u68 Z1859 68),Z6570,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2751 117),Z3858⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5413 u90 90) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z2064 103),Z6964,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2941 121),(R (R Z4178 u86 86) u124 124)⟩,⟨⟨Z1148,Z5828,Z1148,Z1148⟩,⟨Z2349,Z7501,Z2349,Z2349⟩,Z3321,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4705,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1215,(R (R Z5866 u124 124) u126 126),Z1215,Z1215⟩,⟨Z2413,(R Z7642 u64 64),Z2413,Z2413⟩,Z3386⟩,⟨⟨Z225,(R (R (R Z4992 u15 15) u79 79) u106 106),Z225,Z225⟩,⟨(R u96 Z1649 96),Z6334,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2661,Z3708⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5155 u86 86) u106 106) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1939,Z6658,Z1939,Z1939⟩,(R u53 Z2821 53),(R (R (R Z4050 u15 15) u79 79) u86 86)⟩,⟨⟨(R u91 Z958 91),(R Z5691 u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2157 u44 44),(R Z7123 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u57 Z3013 57),(R (R Z4398 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z1370 91),Z6006,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7789 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3446⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1735,Z6402,Z1735,Z1735⟩,Z2684,Z3758⟩,⟨⟨(R u78 Z680 78),(R (R Z5300 u114 114) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z2005 103),(R Z6706 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R Z2883 u64 64),(R (R Z4091 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z5769 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2225,Z7270,Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121),Z4511⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1410,Z6110,Z1410,Z1410⟩,⟨Z2494,(R Z7842 u64 64),Z2494,Z2494⟩,Z3540⟩,⟨⟨(R u1 Z392 1),(R (R Z5035 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1818,Z6478,Z1818,Z1818⟩,(R u53 Z2734 53),Z3806⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z5394 u90 90) u124 124),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z2045,(R Z6868 u64 64),Z2045,Z2045⟩,(R u57 Z2918 57),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u117 Z1065 117),Z5797,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2313,(R Z7410 u64 64),Z2313,Z2313⟩,Z3245,(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1588 96),Z6226,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3613⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5051 u15 15) u79 79) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u68 Z1864 68),(R Z6597 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2755 53),Z3862⟩,⟨⟨(R u65 Z845 65),(R (R Z5550 u93 93) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2082,(R Z7008 u64 64),Z2082,Z2082⟩,(R (R u121 Z2945 121) u122 122),Z4206⟩,⟨⟨Z1160,(R Z5833 u126 126),Z1160,Z1160⟩,⟨Z2354,(R Z7538 u64 64),Z2354,Z2354⟩,Z3337,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4716 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1226 96),Z5947,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2432 103),(R Z7677 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3415⟩,⟨⟨(R u78 Z263 78),(R (R Z4997 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1659,Z6350,Z1659,Z1659⟩,Z2666,Z3716⟩,⟨⟨Z595,(R Z5174 u86 86),Z595,Z595⟩,⟨Z1949,(R Z6673 u44 44),Z1949,Z1949⟩,(R u117 Z2836 117),(R (R (R Z4066 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z973 4),Z5698,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2200,(R Z7165 u44 44),Z2200,Z2200⟩,(R u121 Z3039 121),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1377 91),Z6022,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2481,(R Z7810 u44 44),Z2481,Z2481⟩,Z3472⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6430 u44 44),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R (R Z2716 u114 114) u124 124),Z3762⟩,⟨⟨(R u78 Z685 78),(R (R Z5353 u90 90) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u103 Z2012 103),Z6734,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2897,(R (R Z4095 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5775 u106 106) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2240,(R Z7289 u64 64),Z2240,Z2240⟩,(R (R Z3180 u30 30) u64 64),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6150 u44 44),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2498,(R (R Z7848 u44 44) u64 64),Z2498,Z2498⟩,Z3566⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1831 4),(R Z6492 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2738 117),Z3829⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5403 u90 90) u114 114),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z2052 u39 39),(R Z6880 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2926 57),(R (R (R Z4115 u15 15) u79 79) u126 126)⟩,⟨⟨(R Z1101 u30 30),(R Z5808 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2320,(R Z7439 u44 44),Z2320,Z2320⟩,Z3261,(R Z4598 u114 114)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4951 u15 15) u79 79) u90 90),Z175,Z175⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z6274 u44 44),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2580,Z3642⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5055 u15 15) u79 79) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6614,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2759 53),Z3874⟩,⟨⟨Z885,(R Z5583 u93 93),Z885,Z885⟩,⟨(R u57 Z2091 57),(R Z7029 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2950 57),(R Z4244 u124 124)⟩,⟨⟨Z1176,(R Z5838 u114 114),Z1176,Z1176⟩,⟨Z2362,(R Z7565 u64 64),Z2362,Z2362⟩,Z3353,(R Z4676 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4688 u114 114) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,(R (R Z5854 u114 114) u124 124),Z1181,Z1181⟩,⟨(R u78 Z2383 78),(R Z7604 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3373⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u96 Z1641 96),Z6306,(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2622,Z3675⟩,⟨⟨(R u4 Z557 4),(R (R Z5080 u86 86) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6634 u44 44),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2782 117),Z3879⟩,⟨⟨Z917,(R (R Z5670 u106 106) u126 126),Z917,Z917⟩,⟨(R u121 Z2123 121),Z7038,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2955 57),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4727 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5970,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u103 Z2444 103),(R Z7722 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3424⟩,⟨⟨(R u103 Z323 103),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2671,Z3733⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5191 u86 86) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1968,(R (R Z6686 u44 44) u64 64),Z1968,Z1968⟩,(R u117 Z2847 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z984 4),(R Z5761 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2213 u44 44),(R Z7187 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3074 u64 64),Z4496⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z1389 91),Z6050,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2486,(R Z7824 u44 44),Z2486,Z2486⟩,Z3500⟩,⟨⟨(R u68 Z367 68),(R (R Z5028 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1789,(R Z6446 u64 64),Z1789,Z1789⟩,(R u53 Z2724 53),Z3780⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u103 Z2027 103),Z6781,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2907,(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5781 u106 106) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2290 u106 106),(R Z7382 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3230,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4936 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1471 u30 30),Z6182,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2505,Z3589⟩,⟨⟨Z440,(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),Z440,Z440⟩,⟨(R u68 Z1853 68),Z6518,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117),Z3839⟩,⟨⟨(R u78 Z797 78),(R (R Z5409 u90 90) u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u103 Z2058 103),(R Z6931 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2938 121),(R Z4122 u86 86)⟩,⟨⟨Z1137,(R Z5824 u114 114),Z1137,Z1137⟩,⟨Z2346,(R Z7485 u64 64),Z2346,Z2346⟩,(R (R Z3311 u124 124) u126 126),(R Z4616 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4698 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1205,(R (R Z5861 u114 114) u124 124),Z1205,Z1205⟩,⟨Z2402,(R (R Z7626 u44 44) u64 64),Z2402,Z2402⟩,Z3382⟩,⟨⟨(R u65 Z212 65),(R (R (R (R Z4976 u15 15) u79 79) u93 93) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6326,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2639,Z3692⟩,⟨⟨(R u68 Z577 68),(R (R Z5114 u86 86) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1929,(R Z6650 u64 64),Z1929,Z1929⟩,(R u53 Z2810 53),Z3883⟩,⟨⟨(R u91 Z948 91),Z5682,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z2131 u106 106),(R Z7077 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3002 57),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4731 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1302,Z5986,Z1302,Z1302⟩,⟨Z2458,(R Z7781 u64 64),Z2458,Z2458⟩,Z3441⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1723,Z6390,Z1723,Z1723⟩,Z2679,Z3743⟩,⟨⟨(R u78 Z634 78),(R Z5234 u93 93),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1974,(R Z6698 u64 64),Z1974,Z1974⟩,Z2878,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),(R (R Z5766 u106 106) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2221,(R Z7237 u64 64),Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1393 91),Z6078,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2491,(R (R Z7836 u44 44) u64 64),Z2491,Z2491⟩,Z3530⟩,⟨⟨Z384,(R (R Z5032 u15 15) u79 79),Z384,Z384⟩,⟨Z1805,Z6466,Z1805,Z1805⟩,(R u53 Z2729 53),Z3789⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5388 u90 90) u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z2041,Z6823,Z2041,Z2041⟩,Z2911,(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5787 u106 106) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7394 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3234 u64 64),(R (R Z4582 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z6206,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3595⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5048 u15 15) u79 79) u124 124),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u68 Z1860 68),(R Z6581 u44 44),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2752 117),Z3859⟩,⟨⟨(R u1 Z814 1),(R (R Z5416 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2065 103),(R Z6970 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2942 121),(R Z4185 u86 86)⟩,⟨⟨Z1151,(R Z5829 u124 124),Z1151,Z1151⟩,⟨Z2350,Z7510,Z2350,Z2350⟩,Z3323,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1216 96),(R Z5867 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7666 u64 64),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3390⟩,⟨⟨Z228,(R (R Z4993 u15 15) u79 79),Z228,Z228⟩,⟨(R u96 Z1650 96),Z6338,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2662,Z3710⟩,⟨⟨(R u68 Z587 68),(R (R Z5156 u86 86) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1942,Z6666,Z1942,Z1942⟩,(R u117 Z2833 117),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u91 Z961 91),(R Z5693 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2159 u44 44),(R Z7127 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u121 Z3036 121),(R Z4406 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z4907 u15 15) u79 79) u86 86) u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z1372 91),(R Z6010 u44 44),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7790 u44 44) u64 64),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3469⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1736,Z6418,Z1736,Z1736⟩,(R (R Z2713 u114 114) u124 124),Z3759⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5310 u124 124) u126 126),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u103 Z2007 103),(R Z6710 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2884 u64 64),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5772 u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2236,(R Z7277 u64 64),Z2236,Z2236⟩,(R u121 (R u117 Z3148 117) 121),Z4512⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4928 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6122,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2495,(R (R Z7845 u44 44) u64 64),Z2495,Z2495⟩,Z3546⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1822 4),Z6482,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2735 53),Z3823⟩,⟨⟨(R u78 Z700 78),(R (R Z5395 u90 90) u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z2046,(R Z6873 u64 64),Z2046,Z2046⟩,(R u57 Z2920 57),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨Z1088,Z5798,Z1088,Z1088⟩,⟨Z2316,(R Z7422 u64 64),Z2316,Z2316⟩,Z3247,(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1597 91),Z6246,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3620⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z5052 u15 15) u79 79) u126 126),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1871,Z6602,Z1871,Z1871⟩,(R u53 Z2756 53),Z3866⟩,⟨⟨Z869,(R (R Z5563 u93 93) u124 124),Z869,Z869⟩,⟨Z2083,(R Z7015 u64 64),Z2083,Z2083⟩,(R u57 Z2947 57),(R Z4214 u106 106)⟩,⟨⟨Z1161,(R (R Z5835 u124 124) u126 126),Z1161,Z1161⟩,⟨Z2356,Z7544,Z2356,Z2356⟩,Z3341,(R Z4652 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4720,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1228 96),Z5954,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2435 103),(R (R Z7681 u44 44) u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3417⟩,⟨⟨(R Z277 u86 86),(R (R Z4998 u15 15) u79 79),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u1 Z1663 1),Z6354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667,Z3718⟩,⟨⟨Z599,(R Z5177 u86 86),Z599,Z599⟩,⟨Z1961,(R Z6674 u44 44),Z1961,Z1961⟩,(R u117 Z2843 117),(R (R (R Z4068 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z976 4),(R Z5699 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2207,(R (R Z7166 u44 44) u64 64),Z2207,Z2207⟩,(R u121 (R u91 Z3040 91) 121),Z4480⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1379 91),(R Z6026 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2482,(R (R Z7811 u44 44) u64 64),Z2482,Z2482⟩,Z3475⟩,⟨⟨(R u4 Z353 4),(R (R Z5024 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6434,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R Z2717 u124 124),Z3763⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z5355 u90 90),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u103 Z2021 103),Z6740,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2901,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2241,(R Z7291 u64 64),Z2241,Z2241⟩,(R (R Z3181 u30 30) u64 64),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4932 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1459,Z6154,Z1459,Z1459⟩,⟨Z2499,(R Z7850 u64 64),Z2499,Z2499⟩,Z3568⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5040 u15 15) u79 79) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1834 4),Z6498,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2740 117),Z3830⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5404 u90 90) u114 114),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z2053 u39 39),(R Z6882 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2927 57),(R (R (R Z4116 u15 15) u79 79) u126 126)⟩,⟨⟨Z1129,Z5818,Z1129,Z1129⟩,⟨Z2325,(R Z7443 u64 64),Z2325,Z2325⟩,Z3263,(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u94 Z1636 94) 96),Z6286,(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,Z2581,Z3645⟩,⟨⟨Z546,(R (R (R Z5056 u15 15) u79 79) u126 126),Z546,Z546⟩,⟨(R u117 Z1905 117),Z6618,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2760 53),Z3875⟩,⟨⟨Z888,(R (R Z5585 u93 93) u124 124),Z888,Z888⟩,⟨(R u57 Z2093 57),(R (R Z7030 u44 44) u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2951 57),(R Z4248 u126 126)⟩,⟨⟨Z1177,(R Z5839 u114 114),Z1177,Z1177⟩,⟨Z2365,Z7567,Z2365,Z2365⟩,Z3355,(R Z4678 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19479 ok19479)
