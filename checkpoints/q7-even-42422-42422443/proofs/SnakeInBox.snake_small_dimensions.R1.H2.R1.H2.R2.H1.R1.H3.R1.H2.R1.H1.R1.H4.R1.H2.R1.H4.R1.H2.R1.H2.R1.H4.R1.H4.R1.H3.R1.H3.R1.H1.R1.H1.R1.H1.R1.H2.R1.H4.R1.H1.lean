import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007707) (lf 7969714093854136991758) (lf 90117)) (node (lf 105014166282391) (lf 95661135872005) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064438813) (lf 125355869110316) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389238813) (lf 1022407284762116108) (lf 8389238813) (lf 8389238813))) (node (node (lf 1646725) (lf 3326229) (lf 6936696430122569564182) (lf 1646725)) (node (lf 3288670245) (lf 14362001415) (lf 3288670245) (lf 3288670245)) (node (lf 118211393167559) (lf 9150611980239078457396) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 124805575901210) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3162439) (lf 747687704405524516) (lf 3288473613)) (node (lf 61026184060967) (lf 1144050653720461432) (lf 61026184060967) (lf 61026184060967)) (node (lf 936861435992506508) (lf 131955086458956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484325) (lf 96763667791920) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972959257) (lf 3539321) (lf 972881979425620030) (lf 5972959257)) (node (lf 101716973740197) (lf 1144031961552699420) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933397) (lf 8486529206778466173004) (lf 5704933397) (lf 5704933397)) (node (lf 2056419) (lf 6493929530858903093260) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1138823) (lf 14093884496544902529086) (lf 5903633724897170210836) (lf 1138823)) (node (lf 88521290481808) (lf 12080701492) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 102266258800686) (lf 1564735) (lf 1564735)) (node (lf 1777825) (lf 124804099424270) (lf 1777825) (lf 1777825))) (node (node (lf 11476770955) (lf 3178789) (lf 972859989193064470) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 16912523388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 16107044918) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 127558583386138) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3178841) (lf 792724800190939174) (lf 1204243)) (node (lf 7010555477762724118670) (lf 98961684070428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 16107044948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 1022431477239513148) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 8925921287) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930791) (lf 94568603549726) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 9150566958536455831630) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 936825693675929612) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1220741) (lf 2040049) (lf 8560009907512451268628) (lf 1220741)) (node (lf 88255274414894044227608580) (lf 125353251864630) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139650795946142) (lf 9298140893534214635566) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 124804502077460) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3408175) (lf 846777889042399258) (lf 918813498284261508)) (node (lf 1417261) (lf 981897977524863054) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1117010363385823286) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1022408385884373028) (lf 909387) (lf 909387))) (node (node (lf 83417800140907063963435012) (lf 3391845) (lf 7010609521500759752752) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 15301640220) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434513) (lf 139652607492186) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 124807723860036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 33537319477269) (lf 112159112134684) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524279119913) (lf 126454441230366) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1035953265466703956) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 7674674273965792755724) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 598023) (lf 3195149) (lf 8560117993903508357140) (lf 598023)) (node (lf 88859811084653856798556166) (lf 1026922978548154426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 126455917625396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 1022405086409916438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113811198713999) (lf 3277113) (lf 6936768493214165762080) (lf 113811198713999)) (node (lf 130304812916909) (lf 1035953267547095140) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921869) (lf 139650460008506) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 1022431475763118118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118208171548823) (lf 3375473) (lf 855785090578890808) (lf 118208171548823)) (node (lf 12148170915) (lf 1026933971449659420) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 7896134317226884448332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958547) (lf 127558583386206) (lf 958547) (lf 958547))) (node (node (lf 52229017165847) (lf 1134993975837704199) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550665770) (lf 8486484145493424947230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 9150621013826612281444) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456473) (lf 6936651389728249266190) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 155655) (lf 2056411) (lf 6936768483318561112078) (lf 155655)) (node (lf 104464343359638) (lf 837765192095219719) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723570810925) (lf 139649520484396) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 828739303894351884) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1384601) (lf 3277079) (lf 738672808569372694) (lf 1384601)) (node (lf 7046832169) (lf 15301910628) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 9371981916323250487348) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243881) (lf 124806918242330) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436219409) (lf 3293511) (lf 7231916400593078714404) (lf 5436219409)) (node (lf 61026049777679) (lf 927828389891653660) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027648652) (lf 13825114190) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484269) (lf 1022421581366280248) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393367) (lf 3391869) (lf 972886377472131142) (lf 12416393367)) (node (lf 103916265447573) (lf 1144034160575987740) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7231799293808627335180) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 17114783983) (lf 720657306387431444) (lf 1335435)) (node (lf 11208532131) (lf 1135006071070359604) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 11677630510) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 1022408384407977998) (lf 827491) (lf 827491))) (node (node (lf 909820592747806859) (lf 3309861) (lf 846764694902669338) (lf 909820592747806859)) (node (lf 3959808043) (lf 17046741118) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 112155823800374) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803273) (lf 828750299010629664) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5570207763) (lf 3293529) (lf 8560118003799113007142) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 112155286749212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 119861129461846) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1044959920737026108) (lf 16175194319) (lf 16175194319))) (node (node (lf 85232590957989897477251082) (lf 86863432089607) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 30239992635415) (lf 8412526032412612132894) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 9371981930616901648462) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 6789122472035066576908) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 122887) (lf 3227907) (lf 6494001592850987663380) (lf 122887)) (node (lf 99517413531813) (lf 136348368306230) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 1022413882368851988) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3244337) (lf 101161378447386) (lf 1171471)) (node (lf 33538393350157) (lf 117656670355540) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 1135039055815114806) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443))) (node (node (lf 99516071190675) (lf 3424615) (lf 7969840213335401267248) (lf 99516071190675)) (node (lf 132503030849681) (lf 16912449564) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226540220432) (lf 138553766936676) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177961) (lf 1022435875957178438) (lf 16175177961) (lf 16175177961))) (node (node (lf 4093911069) (lf 783713199668314119) (lf 4093911069) (lf 4093911069)) (node (lf 11511308765289616048152) (lf 139648580960286) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 1117019159478976596) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 855760901323079692) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 598033) (lf 3162383) (lf 891794096388620308) (lf 598033)) (node (lf 127005338443943) (lf 1144016568389681159) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 139650057355316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 1022420479572934678) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113811198828687) (lf 3440955) (lf 7969822190140798730272) (lf 113811198828687)) (node (lf 130304812884109) (lf 1117018060839911524) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315529805) (lf 981886979388637242) (lf 7315529805) (lf 7315529805)) (node (lf 7584194637) (lf 1044959919260631078) (lf 7584194637) (lf 7584194637))) (node (node (lf 963853893275631750) (lf 3482023) (lf 891813887597920312) (lf 963853893275631750)) (node (lf 1482805) (lf 1135020364117164060) (lf 1482805) (lf 1482805)) (node (lf 5704933443) (lf 963882476215369804) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 6789041407241773760524) (lf 974899) (lf 974899))) (node (node (lf 17044242358287) (lf 11543814188) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124557991190806554) (lf 9298185920734395400222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16779010250) (lf 9298240003512342544486) (lf 16779010250) (lf 16779010250)) (node (lf 16712114393) (lf 747675606019424270) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 286731) (lf 14020088513050675347516) (lf 7010591488410552565774) (lf 286731)) (node (lf 10625473221738958618640) (lf 11678048302) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 981879282807242796) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1022424876948422668) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1138699) (lf 3195163) (lf 6936804516513626652694) (lf 1138699)) (node (lf 12416524455) (lf 16107217008) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 981886979388424246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 124807320944666) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456911) (lf 3457359) (lf 8560118002699601379364) (lf 11879456911)) (node (lf 105015240155303) (lf 1035914782559158300) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 131955220676686) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 1022431476971077688) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 3539325) (lf 14563877013) (lf 14563877013)) (node (lf 134702322458773) (lf 1135032458745249820) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721043) (lf 1117005965339295822) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121131109) (lf 675616916227932172) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597603) (lf 17114833137) (lf 936830091722440724) (lf 1597603)) (node (lf 8338730055520019054755) (lf 442373) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 136351119769646) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 1022421578547707918) (lf 1859779) (lf 1859779))) (node (node (lf 80999653353768227677749252) (lf 3260711) (lf 1044923081459761178) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 112159112200268) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 981897974504865846) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 1130507970812559392) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 3473755) (lf 891803991993270310) (lf 12013707411)) (node (lf 62125695688745) (lf 138546787041308) (lf 62125695688745) (lf 62125695688745)) (node (lf 936862535504150670) (lf 136353804124246) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911023) (lf 1022435875420307518) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214830107) (lf 98965106622492) (lf 2214830107) (lf 2214830107)) (node (lf 93696104703966975552176150) (lf 1035914782559354910) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1080981565829988436) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 6493992581253686394892) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1171591) (lf 3514795) (lf 6936768486617095995412) (lf 1171591)) (node (lf 8412490009117514285188) (lf 139646432886791) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 102266661453876) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 1022425976996937748) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 43433863667727) (lf 3424565) (lf 107758448312346) (lf 43433863667727)) (node (lf 103915728511147) (lf 126452763508820) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 12482936890) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 124805576376356) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 3228009) (lf 882802290296651824) (lf 98966248267908)) (node (lf 1080961229026328720) (lf 981896874993221660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 138553901154406) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 138001997611078) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4093878285) (lf 10604306462) (lf 4093878285) (lf 4093878285)) (node (lf 136351858458792) (lf 9371873817837565493278) (lf 136351858458792) (lf 136351858458792)) (node (lf 136903762043081) (lf 9298140915524447191126) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 972854491634925580) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605869320014184452) (lf 3293455) (lf 792716001010728982) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 13825515598) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 927840484922605620) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1022425977131155478) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581174406) (lf 3350935) (lf 855771896439357472) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 1144039658604183652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 8486529196882861523002) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1022420481317765168) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 3424627) (lf 855787289602146364) (lf 1677910037)) (node (lf 31339638464533) (lf 125351037141020) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1080976068271833164) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669))) (node (node (lf 52228882915343) (lf 1026915281966759980) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 98967589650476) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389353557) (lf 124805710831654) (lf 8389353557) (lf 8389353557)) (node (lf 136905641107641) (lf 855761998686928910) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 548899) (lf 2089087) (lf 891790797853736974) (lf 548899)) (node (lf 1297054836638023696) (lf 98964972421172) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 138551150198964) (lf 11677384750) (lf 138551150198964) (lf 138551150198964)) (node (lf 12913148743045081579550) (lf 124803965763596) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 2885804043) (lf 3211553) (lf 855766398881218582) (lf 2885804043)) (node (lf 15637749925) (lf 16644087928) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 14362001462) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 124808529051674) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14026940557) (lf 3260753) (lf 891802892481642532) (lf 14026940557)) (node (lf 105015105904783) (lf 11677319196) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 14362001492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 1044959920468590648) (lf 8523735143) (lf 8523735143))) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 1117024657037197340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 8855401038958056620110) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566549) (lf 828739301008424972) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 172037) (lf 2089201) (lf 6789122476433113088020) (lf 172037)) (node (lf 55528894341157) (lf 113254932594695) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015844126878) (lf 927837186387722286) (lf 105015844126878) (lf 105015844126878)) (node (lf 59930162274341) (lf 1022431474152505358) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81000834017453136398098436) (lf 3391789) (lf 91265773649946) (lf 81000834017453136398098436)) (node (lf 12550791339) (lf 1035940073541779532) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 136347495596086) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 1022435873407041568) (lf 909421) (lf 909421))) (node (node (lf 945853788350218387) (lf 3277151) (lf 7231952435987167510576) (lf 945853788350218387)) (node (lf 11215841098488869093392) (lf 13825064988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071970524325265550) (lf 126458467762266) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 1044959920871243838) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025421) (lf 229381) (lf 33537051025421) (lf 33537051025421)) (node (lf 31339772813337) (lf 10603888670) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 1035947767908483156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6936768482219049484300) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 57349) (lf 3227913) (lf 7231952420594004721684) (lf 57349)) (node (lf 1368103) (lf 927843786745823290) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 12080283700) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 137998642167828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590043142) (lf 3522871) (lf 127550328913946) (lf 81605370723245044590043142)) (node (lf 103915728511141) (lf 136348502523988) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 126456320278586) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 1022420480646676518) (lf 1958059) (lf 1958059))) (node (node (lf 84023517438318590189256710) (lf 3359083) (lf 972874282844225584) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 1144026463994478620) (lf 3959857203) (lf 3959857203)) (node (lf 16174948557) (lf 139654083887216) (lf 16174948557) (lf 16174948557)) (node (lf 16174948529) (lf 1044959922079203408) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636831121435) (lf 981871586225405959) (lf 34636831121435) (lf 34636831121435)) (node (lf 1116994424494424216) (lf 8412679154799943008286) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 9372081014206750490710) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 666610816484802574) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1646727) (lf 3195157) (lf 936831191234068502) (lf 1646727)) (node (lf 2751782949) (lf 688135) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 8855419039062914973748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 137998776385558) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731791) (lf 3227973) (lf 8560226086891635212320) (lf 2214731791)) (node (lf 26941189349415) (lf 1080990363466727526) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 117661435084876) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 1022424879364341808) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797333) (lf 3375481) (lf 972880879913992252) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 138546787287068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380672499858) (lf 8486466156383682871372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 7674512144379207122956) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431767) (lf 1080958476085460999) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548349) (lf 113261241024556) (lf 1548349) (lf 1548349)) (node (lf 8389353501) (lf 1022398488668962828) (lf 8389353501) (lf 8389353501)) (node (lf 136904835801273) (lf 6493974567954688507918) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 286725) (lf 1007675) (lf 720654012013346830) (lf 286725)) (node (lf 105014166282383) (lf 95666437537838) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 131952938975276) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567302153985949724) (lf 1022408384273760268) (lf 1567302153985949724) (lf 1567302153985949724))) (node (node (lf 1253521) (lf 3162391) (lf 7010483406417541988374) (lf 1253521)) (node (lf 3825541157) (lf 14362402902) (lf 3825541157) (lf 3825541157)) (node (lf 127007486189767) (lf 9371972909123995729972) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 124805710135322) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3211591) (lf 6789194542823244169252) (lf 5435957261)) (node (lf 34637904994319) (lf 810734797835190300) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 136353133035596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 124806381682736) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155865) (lf 3187075) (lf 1044939574134685758) (lf 5973155865)) (node (lf 103915996995749) (lf 1026940568519524380) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 8855464088253328293964) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 6789077436038792790028) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1204359) (lf 14093884496544902398014) (lf 6789077440436839301140) (lf 1204359)) (node (lf 2617548835) (lf 98964972666932) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 9371783754641110941742) (lf 34638576148527) (lf 34638576148527)) (node (lf 1712289) (lf 137998238957582) (lf 1712289) (lf 1712289))) (node (node (lf 13624254603) (lf 3195173) (lf 1044917583902130198) (lf 13624254603)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 16643981366) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 1022407286104293408) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3211609) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1135006070465789980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 16643981396) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 1022435875286089788) (lf 7449731119) (lf 7449731119))) (node (node (lf 85231410240267290920763402) (lf 113258623778823) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638441930775) (lf 95668115193886) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 9298140911126400680014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 972854491231764492) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1351813) (lf 139654890193136) (lf 6493992585651732906004) (lf 1351813)) (node (lf 99517413499043) (lf 126452763508790) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 9371927869829187059758) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1022405086275698708) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046280383705464964) (lf 3457327) (lf 855785088431357978) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1035941173053407310) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1080983764853276726) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022418281489170468) (lf 909355) (lf 909355))) (node (node (lf 83418980732527781374738436) (lf 3424613) (lf 7231970450385677025328) (lf 83418980732527781374738436)) (node (lf 97318524526737) (lf 15435874332) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716465226540220488) (lf 126459138850916) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194345) (lf 138001863393348) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214830101) (lf 131948911755271) (lf 2214830101) (lf 2214830101)) (node (lf 11511025036863824265240) (lf 131951999451166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865737) (lf 1080989262411497556) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 828739303558807564) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335877) (lf 3244301) (lf 846758100114833428) (lf 335877)) (node (lf 88859811120682653817520134) (lf 1080966174076698682) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904068) (lf 131953475846196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 1022407285433204758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96217938911371) (lf 3309881) (lf 7674638256163890004000) (lf 96217938911371)) (node (lf 103915460010125) (lf 1035953267681312868) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 927843783457488954) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1022435873809694758) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 3408241) (lf 7674728341350577111096) (lf 118208171532435)) (node (lf 12148170899) (lf 1035941170838618140) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8043708269816829296716) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 5460875833932270125068) (lf 958515) (lf 958515))) (node (node (lf 34636831121423) (lf 1134993976576671774) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 9298140884738121613342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 9298194966416557129828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775456441) (lf 7010438366023221690382) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 286727) (lf 2056379) (lf 7674638246268285353998) (lf 286727)) (node (lf 104464343359630) (lf 11677319173) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570810909) (lf 8043699245025388494892) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451407) (lf 1022418279878557708) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1646745) (lf 3293463) (lf 747680007824130070) (lf 1646745)) (node (lf 7046897705) (lf 15436128358) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 9150666023434607001652) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 101163324604442) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 82209907429036952849072140) (lf 3342663) (lf 792723700679311396) (lf 82209907429036952849072140)) (node (lf 91277957943850287122169894) (lf 86867055984668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 117661569302606) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 882806688678707256) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 3416479) (lf 972891875030270032) (lf 14563877015)) (node (lf 101716973625493) (lf 1035953265466703900) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 9150666036628746534988) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 7305586270103599759372) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597579) (lf 17114783935) (lf 792714901499101204) (lf 1597579)) (node (lf 12013838499) (lf 1144013269854748677) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705567) (lf 117659421818926) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 1022413881966198798) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3162407) (lf 855771894291628058) (lf 1155085)) (node (lf 3959775267) (lf 17046683655) (lf 3959775267) (lf 3959775267)) (node (lf 7047094345) (lf 963882476215304246) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803241) (lf 1022418281220735008) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812127763) (lf 3342681) (lf 846767995719483430) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 5637586972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 125358687682646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 1022424880303865918) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888236565) (lf 95666437472284) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307581975) (lf 9371756724247253647390) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 9372062995410194464846) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 6936696424625011425292) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 188423) (lf 3260675) (lf 6789149498030877360148) (lf 188423)) (node (lf 125905692598437) (lf 136347495350279) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 837768490630168628) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1022418280415428628) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 25840603766799) (lf 3260721) (lf 1044936275599491098) (lf 25840603766799)) (node (lf 33538124849165) (lf 117656804573268) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1144052852273938486) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 1022425978070679588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83572884127876) (lf 3457383) (lf 846773493277622320) (lf 83572884127876)) (node (lf 797232803100295312) (lf 17046683676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540187664) (lf 139653278580836) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856721) (lf 108858295697478) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537050976269) (lf 86865042718727) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614280873) (lf 7896125284738862252062) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601361141784) (lf 1117024657037197396) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114783975) (lf 882782499087351820) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335897) (lf 3211535) (lf 936830092662407188) (lf 335897)) (node (lf 127005338427555) (lf 13691297868) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 918833285667848244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288167) (lf 1130506870629826582) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6420178585566483398790) (lf 3473723) (lf 828750298675085344) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 1117018059967332359) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448781) (lf 1080966172667183162) (lf 5436448781) (lf 5436448781)) (node (lf 7584194605) (lf 828759095103651888) (lf 7584194605) (lf 7584194605))) (node (node (lf 963857191877664902) (lf 3539313) (lf 7969930289725995352120) (lf 963857191877664902)) (node (lf 31339638579237) (lf 1144027563506122780) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933395) (lf 981896874993287244) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 639588119208902668) (lf 811059) (lf 811059))) (node (node (lf 34636696870935) (lf 11543085063) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559987) (lf 9372062969021915398174) (lf 105016045559987) (lf 105016045559987)) (node (lf 137453652033738) (lf 9298276032309361573990) (lf 137453652033738) (lf 137453652033738)) (node (lf 16712114361) (lf 792711602964217870) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 548875) (lf 16980549821) (lf 7969822180245194080270) (lf 548875)) (node (lf 10625473221738958618640) (lf 927837189810274350) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 8855419034664868462636) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232641437727) (lf 1022425976460066828) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1006739467) (lf 3277083) (lf 7674674279463350894614) (lf 1006739467)) (node (lf 15637749927) (lf 16107044871) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 13690830902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 138001460477978) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940559) (lf 3178833) (lf 846766896207855652) (lf 14026940559)) (node (lf 97318524477583) (lf 1116979577059786780) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 136353267253326) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 1022435875017654328) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 3359103) (lf 12416458905) (lf 12416458905)) (node (lf 6936804533563976614036) (lf 1080990361923141660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 1135020364117213262) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131093) (lf 8559964867118130970636) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 7158066364012550996100) (lf 2089213) (lf 972858889278275604) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1089590) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 138550143057966) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1130507969604599822) (lf 1859747) (lf 1859747))) (node (node (lf 81000833945388945089052676) (lf 3309863) (lf 90166262005786) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 963882479503720524) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 1135020364117164086) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 1022424878290599968) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161191059) (lf 3490139) (lf 936839988267057190) (lf 14161191059)) (node (lf 62125695688721) (lf 139646432886812) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781587041621250719886) (lf 138552827412566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 104460249186366) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944730714125) (lf 8925921308) (lf 15944730714125) (lf 15944730714125)) (node (lf 93696104730988573316399126) (lf 102265185058846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270019068102) (lf 1117010363385823316) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 738667311011233804) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3383707) (lf 792714904586289172) (lf 1237127)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9371783757939645825076) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1022431474555158548) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81604190059559036492267526) (lf 3522869) (lf 108857959956506) (lf 81604190059559036492267526)) (node (lf 103915460059301) (lf 126452897726548) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 117660227125306) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 1044959919126413348) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3260777) (lf 891809489551409200) (lf 1237015)) (node (lf 1080961229026295952) (lf 1026932871938015260) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448521) (lf 139653412798566) (lf 14027448521) (lf 14027448521)) (node (lf 16175145169) (lf 1044959921408114758) (lf 16175145169) (lf 16175145169))) (node (node (lf 1302559) (lf 927828393717252126) (lf 1302559) (lf 1302559)) (node (lf 136351858458776) (lf 963857187447930910) (lf 136351858458776) (lf 136351858458776)) (node (lf 136903762043033) (lf 9371927891819419615318) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 666610811921399822) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1187975) (lf 3326223) (lf 828744798566563862) (lf 1187975)) (node (lf 1035923583082487942) (lf 13825531982) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 1080962874132299828) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 1022431474689376278) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842271574514024582) (lf 3547567) (lf 882793494203629600) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 1144039658738401380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 9372062984415078187066) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 846773495223779376) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 3473779) (lf 882808887366418492) (lf 2214797335)) (node (lf 64325255864341) (lf 126450682986524) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1117004865827668044) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267))) (node (node (lf 52231030431771) (lf 1026915279751708679) (lf 52231030431771) (lf 52231030431771)) (node (lf 1126004373065261226) (lf 11543167020) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6107602973) (lf 124807724097604) (lf 6107602973) (lf 6107602973)) (node (lf 16712016089) (lf 972855590743392270) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975096895) (lf 936826794127523854) (lf 77978150488493595035746308)) (node (lf 1297054836503805968) (lf 98959670804487) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150198956) (lf 981880382318624814) (lf 138551150198956) (lf 138551150198956)) (node (lf 12913288357382577569822) (lf 1044959917515800588) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 2885902347) (lf 3244321) (lf 882787996645490710) (lf 2885902347)) (node (lf 12416589993) (lf 16643981319) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 14630469686) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 124809065988122) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 3342673) (lf 972867685774458916) (lf 11879587985)) (node (lf 105015105872015) (lf 927837185984806940) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 14630469716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927759) (lf 1022421581634715708) (lf 7449927759) (lf 7449927759))) (node (node (lf 50029859676187) (lf 3473791) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857884217955877012) (lf 1135039055815114780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9150548944137946316878) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 846753699786342412) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 303109) (lf 16980582641) (lf 6936696429023057936404) (lf 303109)) (node (lf 88253503491431971867082756) (lf 113258757996598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 9298086850338686091310) (lf 139650796044462) (lf 139650796044462)) (node (lf 64328208785445) (lf 1022435872199081998) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 112711552835723) (lf 3457325) (lf 828759092217905178) (lf 112711552835723)) (node (lf 11745452171) (lf 1080976068271767559) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 981902372551442486) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 124805307940896) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3318163) (lf 7674674293757002055728) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 688156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 131956025983066) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1022425980218163268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1946378253) (lf 1089564) (lf 1946378253) (lf 1946378253)) (node (lf 66524279136309) (lf 117658348077086) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270018969750) (lf 1080983764853276756) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800663) (lf 7010555458514021908492) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 139271) (lf 3260681) (lf 7674674278363839266836) (lf 139271)) (node (lf 56628540153895) (lf 927843783054671879) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 117659824472116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1044959918052671508) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044522893318) (lf 3178809) (lf 738678306127511584) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 138547391594580) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 131953878499386) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 1022421580158320678) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 3391851) (lf 1044931877553291312) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 113255335444508) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 138555109113976) (lf 14027432081) (lf 14027432081)) (node (lf 8892402629997261095088) (lf 124809066037336) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52229017165851) (lf 981871589245796382) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 9298122870339612098590) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 675618011176157198) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1187973) (lf 3227925) (lf 82469680529430) (lf 1187973)) (node (lf 3288670247) (lf 1106004) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 9150566944242804670516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1044959918186889238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3260741) (lf 972865486751203360) (lf 3288473615)) (node (lf 26941189349391) (lf 1117019160485757030) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 119860458373196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 1022425978875985968) (lf 16980517101) (lf 16980517101))) (node (node (lf 3825410069) (lf 3408249) (lf 882809986878046270) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 139646433132572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385299) (lf 8412697194487219961932) (lf 5973385299) (lf 5973385299)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651))) (node (node (lf 52231030431759) (lf 1116987273641295879) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064504365) (lf 11543412780) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389304397) (lf 1022399588180606988) (lf 8389304397) (lf 8389304397)) (node (lf 9187586568371679461560) (lf 6789122473134578204686) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 548869) (lf 2072827) (lf 8560009904213916385294) (lf 548869)) (node (lf 105014031999119) (lf 95661135872007) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860061) (lf 136350985551916) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938767) (lf 792710506875322380) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1384593) (lf 3211543) (lf 720658410059857942) (lf 1384593)) (node (lf 7046766629) (lf 14630821978) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 8855473082258443518004) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 124806381305882) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3227975) (lf 6936768495413189017636) (lf 3288604689)) (node (lf 25841409253391) (lf 837756396002066460) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697804) (lf 138552156323916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 1044959919931719728) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 3219847) (lf 936856480941473860) (lf 10268893333)) (node (lf 103915996995733) (lf 1035947767908483100) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385285) (lf 9150611993433217990732) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 6936651388628737638412) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 14093884496544365527102) (lf 6936651393026784149524) (lf 1335431)) (node (lf 2886000675) (lf 1026919680013271092) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148511) (lf 112161863598126) (lf 34638576148511) (lf 34638576148511)) (node (lf 14497218720) (lf 1022405085873045518) (lf 14497218720) (lf 14497218720))) (node (node (lf 11476787339) (lf 3227941) (lf 792721498568917018) (lf 11476787339)) (node (lf 3154485291) (lf 16912539772) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 16912449590) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 1022408385615937568) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 3227993) (lf 7010591501604692099110) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 102258474139676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 16912449620) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 103360737558588) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590831888008332066826) (lf 131950321729543) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 31339772698647) (lf 810734797969588254) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 9371927887421373104206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 76972122390540) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1613957) (lf 3162371) (lf 7231862348601457147924) (lf 1613957)) (node (lf 125905692565667) (lf 131950321729590) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 8855473078959908634670) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 1022407285298987028) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918828891447050372) (lf 3178801) (lf 936849882931986458) (lf 918828891447050372)) (node (lf 33538393350181) (lf 1080977167783411719) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1035953265466703926) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1022420480512458788) (lf 811083) (lf 811083))) (node (node (lf 83418980840614172431630340) (lf 3457381) (lf 7305757426680649449520) (lf 83418980840614172431630340)) (node (lf 132503030849709) (lf 16107044892) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396576851988690042896) (lf 131956697071716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175194321) (lf 1044959921273897028) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537319477261) (lf 138547391594524) (lf 33537319477261) (lf 33537319477261)) (node (lf 94300641405253634983526424) (lf 136350046027806) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691760790363645214744) (lf 1117018059967332436) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114800375) (lf 846753702068322316) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 204817) (lf 3260685) (lf 8560136008302017871892) (lf 204817)) (node (lf 88859811120685952419553286) (lf 1080966172666970119) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840344261) (lf 136351522422836) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 1022408384944848918) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113810124955787) (lf 3359035) (lf 792721501656055840) (lf 113810124955787)) (node (lf 130304812884133) (lf 1080989262411497479) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448837) (lf 8043708259921224646714) (lf 5436448837) (lf 5436448837)) (node (lf 7584194661) (lf 124805710594086) (lf 7584194661) (lf 7584194661))) (node (node (lf 711652314142883974) (lf 3441009) (lf 7969876246530466807864) (lf 711652314142883974)) (node (lf 12550824099) (lf 1080977167783411740) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8855365009061525962828) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 5534662810227242549260) (lf 974947) (lf 974947))) (node (node (lf 52229017165839) (lf 1144001175697211422) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550600218) (lf 9371927861033094037534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453652033738) (lf 9298240002412830916708) (lf 137453652033738) (lf 137453652033738)) (node (lf 136905775325369) (lf 675618015739559950) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 548871) (lf 2072701) (lf 792711606051405838) (lf 548871)) (node (lf 104464276177038) (lf 11678031918) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570745373) (lf 8855355984270085161004) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232909873183) (lf 1022420478901846028) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1646761) (lf 3326231) (lf 6936768487716607623190) (lf 1646761)) (node (lf 11342766245) (lf 15435874311) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 12482723894) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 124807186710554) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956877) (lf 3457357) (lf 8560081973902582349860) (lf 9731956877)) (node (lf 91277957943849737030778894) (lf 963857187447488540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 119860592590926) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007367613317292) (lf 1022424879901212728) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805780629) (lf 3441021) (lf 1044949469739335760) (lf 10805780629)) (node (lf 134702591025317) (lf 1080989262411497500) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 963883575726997582) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 7674521151578461880332) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 17114718399) (lf 828743699054936084) (lf 1335443)) (node (lf 11476983971) (lf 102263507337270) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672815) (lf 119858445107246) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 1022418280012775438) (lf 1876195) (lf 1876195))) (node (node (lf 42333143965709) (lf 3211559) (lf 972865486348091418) (lf 42333143965709)) (node (lf 3959775243) (lf 17046757502) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 113255335444534) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 1022420480244023328) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5570256915) (lf 3391835) (lf 855775194974240806) (lf 5570256915)) (node (lf 1450033) (lf 117653515976732) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 126458199326806) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 1022425979815510078) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236557) (lf 98964972404764) (lf 18143888236557) (lf 18143888236557)) (node (lf 93696104730989123407855654) (lf 10603642910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 9372081009808703979598) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135043461982748852) (lf 720652912501719052) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 319495) (lf 3326211) (lf 747678908312502292) (lf 319495)) (node (lf 125906229502117) (lf 138547391594550) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 12080037940) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1022420479438716948) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 43432789811215) (lf 3309873) (lf 103360401735706) (lf 43432789811215)) (node (lf 90673421238059478307651620) (lf 125353251864660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 112162668904506) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1022431475628900388) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 3539303) (lf 8560136023695180660784) (lf 810731505810817156)) (node (lf 1080961229026328744) (lf 927853678659469340) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226405969936) (lf 131956831289446) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 124807858077766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946329101) (lf 10603446277) (lf 1946329101) (lf 1946329101)) (node (lf 136901614280857) (lf 8043699237328807100446) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711885015) (lf 8412697199984778100822) (lf 16711885015) (lf 16711885015)) (node (lf 17114783959) (lf 891789698342109196) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598041) (lf 3244303) (lf 972858889681436692) (lf 598041)) (node (lf 783718705347707014) (lf 13690830855) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878448541828) (lf 8043699249423435006004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 1130507970141470742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 846764697184600096) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 1117018060974129252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167947789) (lf 1116994970223018042) (lf 5167947789) (lf 5167947789)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 963857191810515078) (lf 3359091) (lf 936849883871707192) (lf 963857191810515078)) (node (lf 33538930286629) (lf 117653516222492) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1026932871938080844) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 52228882915351) (lf 11543830572) (lf 52228882915351) (lf 52228882915351)) (node (lf 105016045559979) (lf 9372080983420424912926) (lf 105016045559979) (lf 105016045559979)) (node (lf 137453652033738) (lf 9298276037806919712880) (lf 137453652033738) (lf 137453652033738)) (node (lf 136905641238745) (lf 828740400520052750) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 286739) (lf 16980484285) (lf 828740403070435342) (lf 286739)) (node (lf 1297054836638056472) (lf 95666437783598) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 139100905971885) (lf 98967723868206) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 1022431474018287628) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1812045835) (lf 3473695) (lf 828744801116946454) (lf 1812045835)) (node (lf 11879653541) (lf 16107233392) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 13825065014) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751488355205487591464) (lf 124807723647002) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10805715085) (lf 3211601) (lf 855774095462613028) (lf 10805715085)) (node (lf 105015240155279) (lf 1144001175226662940) (lf 105015240155279) (lf 105015240155279)) (node (lf 43435743043599) (lf 138552290541646) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 101161714303032) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563942553) (lf 3383707) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759972) (lf 1117019159478976540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 8043744299713359953998) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 720652908340920332) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 17114800369) (lf 81370168901652) (lf 1089541)) (node (lf 29140078338083) (lf 442375) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866527) (lf 139649654702126) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 1022424877082640398) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3326247) (lf 792724797103849498) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 1026932871938015239) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 117653516222518) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 1022425977802244128) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013723795) (lf 3539291) (lf 6936804530807277813808) (lf 12013723795)) (node (lf 62125695672361) (lf 12482723868) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074416656526) (lf 139652339056726) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718383) (lf 124807321206846) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025429) (lf 3624108039) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1135024762163740756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 747674510265991180) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3178761) (lf 6936804515414115024916) (lf 1368199)) (node (lf 8412526040113556504708) (lf 12482723847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 112162266251316) (lf 46734412161093) (lf 46734412161093)) (node (lf 8707908163813707907236) (lf 1022435872601735188) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81605370651179753903570950) (lf 3424567) (lf 114355518177306) (lf 81605370651179753903570950)) (node (lf 95119232770189) (lf 131950321729620) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 119859250413626) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 1022413883576811558) (lf 1958115) (lf 1958115))) (node (node (lf 47832447049751) (lf 3309929) (lf 8560181059691454447664) (lf 47832447049751)) (node (lf 1080961228892078224) (lf 1117004865827602460) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948559) (lf 136355548954736) (lf 16174948559) (lf 16174948559)) (node (lf 16175145137) (lf 1022435876628267088) (lf 16175145137) (lf 16175145137))) (node (node (lf 18144022454295) (lf 86870478979102) (lf 18144022454295) (lf 18144022454295)) (node (lf 1116994424494424216) (lf 981871586225848350) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885001) (lf 9298194958719975735382) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 5903624714399380570126) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1253511) (lf 3408145) (lf 846759197344481302) (lf 1253511)) (node (lf 1035923583015338118) (lf 688133) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 1116991671688134708) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 1022435872735952918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3178821) (lf 891800693458386976) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1080990363332509798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 113263388508236) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 1130506872374657072) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 3539315) (lf 891816086621175868) (lf 3825410071)) (node (lf 33538661720085) (lf 131948912214044) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 1135019264605585484) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 6789068428839538032652) (lf 2007251) (lf 2007251))) (node (node (lf 34636696838159) (lf 1035922479140667399) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126003273486450858) (lf 102266124582956) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8389353549) (lf 127558583541864) (lf 8389353549) (lf 8389353549)) (node (lf 16712016057) (lf 78071634018318) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 972855591146553358) (lf 1204357)) (node (lf 10805829785) (lf 12080685108) (lf 10805829785) (lf 10805829785)) (node (lf 1135011022429913260) (lf 1035923578652377134) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777873) (lf 1022398488803180558) (lf 1777873) (lf 1777873))) (node (node (lf 5033385995) (lf 3277089) (lf 891795195900248086) (lf 5033385995)) (node (lf 15637815465) (lf 16644104312) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 15301640246) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 15234482202) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027071633) (lf 3424597) (lf 6789194543922755797030) (lf 14027071633)) (node (lf 131403384938639) (lf 98959670804508) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 15301640276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 1022424880169648188) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738724379) (lf 3506559) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424645268) (lf 1135043453861691420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470535) (lf 9298122896727891165262) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564565) (lf 882782497342177292) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 565253) (lf 2072825) (lf 7969714097152671875092) (lf 565253)) (node (lf 88255274378863047984037892) (lf 8926167094) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044446) (lf 9371873826633658515502) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280644) (lf 124804099981326) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552868493) (lf 3522861) (lf 846773490995822618) (lf 112711552868493)) (node (lf 12550758563) (lf 1117004866834595916) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1035945568885194806) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 137999447474208) (lf 892971) (lf 892971))) (node (node (lf 29139004497941) (lf 3342687) (lf 828759094768107568) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 14362001436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 136354072559706) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 1022431477776384068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4093878299) (lf 229383) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 119857371365406) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108003719927611542) (lf 1117012562409111636) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800631) (lf 792710506539778060) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 204807) (lf 3293449) (lf 7969822183543728963604) (lf 204807)) (node (lf 56628540203047) (lf 102263507550266) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 119858847760436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 124804636295190) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 96217938927759) (lf 3211577) (lf 747685505382268960) (lf 96217938927759)) (node (lf 130304007577765) (lf 1026938371845161046) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 136351925076026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859755) (lf 1022424878693253158) (lf 1859755) (lf 1859755))) (node (node (lf 87421443301523) (lf 3457387) (lf 846777891324133432) (lf 87421443301523)) (node (lf 3959873587) (lf 963883575726948380) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 139654620758136) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 138003205570648) (lf 974965) (lf 974965))) (node (node (lf 18144022421519) (lf 1080950779503951879) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638710399003) (lf 9371909846634584522782) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087579) (lf 9372063002007264231514) (lf 6376087579) (lf 6376087579)) (node (lf 16712130793) (lf 5903633721598635327502) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1253509) (lf 3277077) (lf 1044917583901573142) (lf 1253509)) (node (lf 3825541159) (lf 14362001413) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 8486529193584326639668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 124805307432986) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3293509) (lf 1044923081460269088) (lf 5435957263)) (node (lf 34637904994343) (lf 1144046255204073479) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 125358016593996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 1022431476434206768) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893717) (lf 3424633) (lf 891817186132803646) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 981902372551442460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 8855419052257054507084) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 666609716973174796) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550765582) (lf 1135001672419213319) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064504349) (lf 117659287601196) (lf 33539064504349) (lf 33539064504349)) (node (lf 5704884253) (lf 124803965206540) (lf 5704884253) (lf 5704884253)) (node (lf 1024123) (lf 7010483402019495477262) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 90119) (lf 2089211) (lf 6789194530728616263694) (lf 90119)) (node (lf 87971601760398) (lf 837765197128482862) (lf 87971601760398) (lf 87971601760398)) (node (lf 33538661785629) (lf 138550008840236) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451415) (lf 1022413881831981068) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1646737) (lf 3227927) (lf 8560009908611962896406) (lf 1646737)) (node (lf 3825606697) (lf 14630469639) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 9150620987438333214772) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 101161713991706) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436088337) (lf 3260743) (lf 7010555471708161441828) (lf 5436088337)) (node (lf 34637770711055) (lf 10603446300) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 139651667968076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 1022420481854636088) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 3375485) (lf 972885277960503364) (lf 10805780631)) (node (lf 103916265447589) (lf 1135026961187029020) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385237) (lf 8855473095452583051340) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 7010438364923710062604) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 675621314274443284) (lf 1204363)) (node (lf 3422871587) (lf 1080962875541815348) (lf 3422871587) (lf 3422871587)) (node (lf 69823216705591) (lf 113261375242286) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1022407284896333838) (lf 1859683) (lf 1859683))) (node (node (lf 13624270987) (lf 3260709) (lf 828750296124751898) (lf 13624270987)) (node (lf 3959791659) (lf 17046683653) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 17046683702) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899561) (lf 1022413883174158368) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422724115) (lf 3277145) (lf 7231952430489609371686) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 442396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 17046683732) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 124807186989116) (lf 17114734831) (lf 17114734831))) (node (node (lf 85232590957989897477251090) (lf 139646903238663) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 65424767508519) (lf 6862999530218191224862) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 8486529207877977800782) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 6493974566855176880140) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 3195139) (lf 738671709057744916) (lf 1105927)) (node (lf 125906229436579) (lf 131948911968263) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9298194936729743179822) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 1022408384810631188) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918828891648401540) (lf 3211569) (lf 972878680487821338) (lf 918828891648401540)) (node (lf 26941055082509) (lf 1117005966346223694) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 1080989262411497526) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 1022421580024102948) (lf 811051) (lf 811051))) (node (node (lf 83418980840616371656237060) (lf 3359079) (lf 7674692308155511570480) (lf 83418980840616371656237060)) (node (lf 132503030849705) (lf 16643981340) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901283135817486237712) (lf 136354743648356) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194289) (lf 1022431477910601798) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214830093) (lf 139646432673799) (lf 2214830093) (lf 2214830093)) (node (lf 11511308765289750265880) (lf 138549069316126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 1080990361923141716) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 8560136003903971360780) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 335889) (lf 3326221) (lf 855765299369590804) (lf 335889)) (node (lf 127004935774371) (lf 1135009369605242938) (lf 127004935774371) (lf 127004935774371)) (node (lf 918844288368394372) (lf 138550545711156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 1022413882503069718) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113811198697611) (lf 3391803) (lf 7674674284960909033504) (lf 113811198697611)) (node (lf 130303739076749) (lf 1080989263955099748) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 963872580610719802) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 137999850127398) (lf 8389533805) (lf 8389533805))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 882806688343162936) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 1117005965339246620) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9298086866831360507980) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 639588114645499916) (lf 974931) (lf 974931))) (node (node (lf 52231030448159) (lf 1144001175831429150) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178115550791936065562) (lf 8486529181489698734110) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16779010258) (lf 9298276031209849946212) (lf 16779010258) (lf 16779010258)) (node (lf 16712114409) (lf 720654007852548110) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 155659) (lf 8389566525) (lf 8560081961807954444302) (lf 155659)) (node (lf 1318945) (lf 11677319175) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 9298086849239174463532) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451359) (lf 1022421578413490188) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7379454317793767374980) (lf 3162395) (lf 792716004097916950) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 15436144742) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 963872580610506806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 138001326243866) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715087) (lf 3440975) (lf 7231952429390097743908) (lf 10805715087)) (node (lf 97318524510351) (lf 981871586225405980) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 126457662455886) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1022425979412856888) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3473789) (lf 1044953867785846872) (lf 12416393365)) (node (lf 134702591025301) (lf 1117018059967332380) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 7969669056758351577100) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597587) (lf 1148555360443678910) (lf 846758097832853524) (lf 1597587)) (node (lf 12013854883) (lf 102258474139655) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672799) (lf 131953073193006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 1022420479036063758) (lf 1892579) (lf 1892579))) (node (node (lf 42334217805837) (lf 3227943) (lf 87967238717466) (lf 42334217805837)) (node (lf 11745468587) (lf 927853682484691020) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 963883575726948406) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 1022421579755667488) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10134659219) (lf 3440987) (lf 882796792738512934) (lf 10134659219)) (node (lf 62125695688749) (lf 136347495350300) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074416656582) (lf 131955757547606) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911055) (lf 1022431477373730878) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 98959536390151) (lf 33537319477275) (lf 33537319477275)) (node (lf 93696104730989123407855638) (lf 1026907583170396190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 981902372551442516) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8560009903114404757516) (lf 2023543) (lf 2023543)))) (node (node (node (lf 581639) (lf 3416479) (lf 6789194534027151147028) (lf 581639)) (node (lf 6641602578041397330052) (lf 139646903238710) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1135006070465806388) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 1022424877485293588) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 43433863553039) (lf 3326257) (lf 104459913379866) (lf 43433863553039)) (node (lf 90673421238059478307651596) (lf 125353386082388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 113262180548666) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 1022435873675477028) (lf 1941731) (lf 1941731))) (node (node (lf 98966046916740) (lf 3211625) (lf 855780692532379696) (lf 98966046916740)) (node (lf 8855234388183685070992) (lf 112155823800348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 136354877866086) (lf 14027448525) (lf 14027448525)) (node (lf 16175177905) (lf 108859906310214) (lf 16175177905) (lf 16175177905))) (node (node (lf 4093878293) (lf 10603446279) (lf 4093878293) (lf 4093878293)) (node (lf 101716906541208) (lf 9298086841542593069086) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384921) (lf 9150566962934502342742) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 936825694615896076) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598057) (lf 3260687) (lf 720658405899059222) (lf 598057)) (node (lf 8486285992611741450374) (lf 13691314252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649892996) (lf 8855355988668131672116) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 1022424877619511318) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 8560136014899087638560) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 1135032459483644004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 8855401027962940342330) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 846773493613166640) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 3391859) (lf 972878680890736696) (lf 1253401)) (node (lf 33538930286613) (lf 119852807913500) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 1035940071327039564) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 666609712409772044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636696870927) (lf 918828887084204039) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 95669054717996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107603021) (lf 124805576613924) (lf 6107603021) (lf 6107603021)) (node (lf 136905641238713) (lf 846754799297970190) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548883) (lf 1139548161054703804) (lf 855762000834707470) (lf 548883)) (node (lf 1297054836638056464) (lf 1144009971319816199) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 103916332548268) (lf 8412526041208705155118) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364353055) (lf 1022435872064864268) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1812062219) (lf 3178785) (lf 846759199626461206) (lf 1812062219)) (node (lf 12416524453) (lf 16643981317) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 688182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 124807857881114) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456909) (lf 3244369) (lf 882795693226885156) (lf 11879456909)) (node (lf 96218744414351) (lf 11543085084) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 139651802185806) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 124806918553656) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139161) (lf 3408255) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424759956) (lf 1135033558256893980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317923927) (lf 8412679181188222074958) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566565) (lf 792710503452590092) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 106501) (lf 2089209) (lf 6493974571253223391252) (lf 106501)) (node (lf 55528894308389) (lf 112159112134710) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551768223) (lf 9298077843139431333934) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 1022425976594284558) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017453136196747268) (lf 3375405) (lf 855775192826560538) (lf 81000834017453136196747268)) (node (lf 11745452195) (lf 1026932874287022156) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 119852807913526) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 1022431475360464928) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161207443) (lf 3342685) (lf 7010591507102250238000) (lf 14161207443)) (node (lf 62125695672337) (lf 13690830876) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071971074416623758) (lf 125358956118106) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040714415) (lf 138001460740158) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946378261) (lf 102263507337244) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813353) (lf 113260301500446) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068054) (lf 1026940568519524436) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147447) (lf 6789194529629104635916) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1630343) (lf 3211529) (lf 7010591491709087449108) (lf 1630343)) (node (lf 8412526040113757855876) (lf 918836587491065914) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 113261777895476) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 124804502634516) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723237347941498886) (lf 3473719) (lf 118753564753946) (lf 81605370723237347941498886)) (node (lf 103915460059277) (lf 131950455947348) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 125356808634426) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 1022418281623388198) (lf 1958091) (lf 1958091))) (node (node (lf 84022336846697872777953286) (lf 3342697) (lf 936845485825196080) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 1135019264605519900) (lf 3691421747) (lf 3691421747)) (node (lf 14027448465) (lf 138554572243056) (lf 14027448465) (lf 14027448465)) (node (lf 132506789224625) (lf 124808529166416) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18144022454287) (lf 963857190736281630) (lf 18144022454287) (lf 18144022454287)) (node (lf 136351858360472) (lf 8043744273325080887326) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711884953) (lf 9372062999808240975958) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164280) (lf 6789068429939049660430) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1384583) (lf 3178773) (lf 855766396733440022) (lf 1384583)) (node (lf 1384489) (lf 1089620) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 8412679166894570913844) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 124804636852246) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140973581) (lf 3195205) (lf 936836689732173856) (lf 1140973581)) (node (lf 1433647) (lf 1080990361923141639) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 13690896460) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1022421580829409328) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 3252619) (lf 936852082894962748) (lf 5972893719)) (node (lf 64325524299813) (lf 136347495596060) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698569875) (lf 8043744298613848326220) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 6936642381429482881036) (lf 2007219) (lf 2007219))) (node (node (lf 52228882882575) (lf 1080958477495304236) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004372998078634) (lf 112161729380396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6107537437) (lf 1022395190134030348) (lf 6107537437) (lf 6107537437)) (node (lf 16711884985) (lf 1044913185855062030) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 1044913185855619086) (lf 1335429)) (node (lf 10805829777) (lf 12080021511) (lf 10805829777) (lf 10805829777)) (node (lf 138551150149804) (lf 1135002771930923054) (lf 138551150149804) (lf 138551150149804)) (node (lf 14564335777) (lf 1022399588314824718) (lf 14564335777) (lf 14564335777))) (node (node (lf 9597722763) (lf 3326241) (lf 936831192174034966) (lf 9597722763)) (node (lf 15637881001) (lf 16912449541) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 15435874358) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 16845094938) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 3424599) (lf 6936768496512700645414) (lf 14027202705)) (node (lf 131404458745999) (lf 12080021532) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 15435874388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 1022425979681292348) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738740763) (lf 3539327) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772796967) (lf 1144052852273938460) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 9371909873022863589454) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 891789696731136012) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1155205) (lf 2072817) (lf 720657310548230164) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 119855693643830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196232862) (lf 8855419035764380090414) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280612) (lf 1044959917650018318) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 774698310208405636) (lf 3359023) (lf 96763331870746) (lf 774698310208405636)) (node (lf 12550758539) (lf 963883579015348302) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 1080981565829988406) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 1044959918857977888) (lf 909411) (lf 909411))) (node (node (lf 46732801187861) (lf 3375461) (lf 8560118009296671146032) (lf 46732801187861)) (node (lf 11216124826914660876304) (lf 14630469660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 138553095848026) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992432) (lf 1022435875822960708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18143888187405) (lf 1105948) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136281) (lf 125354929586206) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 1135026961187029076) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7231952416195958210572) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335879) (lf 3326217) (lf 828743701605318676) (lf 335879)) (node (lf 88858040197222780681601030) (lf 963872583764852794) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 125356405981236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 137998775828502) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113810124972175) (lf 3227961) (lf 6789194540624220913696) (lf 113810124972175)) (node (lf 103915728511117) (lf 1080981567373705302) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 138550948364346) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1022425978204897318) (lf 1663147) (lf 1663147))) (node (node (lf 118207768879251) (lf 3285391) (lf 8560136028093227171896) (lf 118207768879251)) (node (lf 12550840499) (lf 981897974504865820) (lf 12550840499) (lf 12550840499)) (node (lf 16174948497) (lf 139654889193596) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 1044959922616074328) (lf 958563) (lf 958563))) (node (node (lf 34636831121431) (lf 1116979578067157022) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576115739) (lf 8412697169198452523038) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 9372081016405773746266) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712130777) (lf 6789077437138304417806) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1384581) (lf 3293461) (lf 6789122477532624715798) (lf 1384581)) (node (lf 7046766631) (lf 14362386518) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 8855464075059188760628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 137999446966298) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 3342661) (lf 6789149506826970382372) (lf 2214731789)) (node (lf 26941189316623) (lf 1135043454465704056) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 126457528238156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177901) (lf 1022435874480783408) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825475609) (lf 3449251) (lf 936853182406590526) (lf 3825475609)) (node (lf 103916265447603) (lf 1135024762163740700) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 9298140910026889052236) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 6124994649384040972300) (lf 2023603) (lf 2023603))) (node (node (lf 88521357582479) (lf 1144008871808172039) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 119858310889516) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389304349) (lf 1022405085738827788) (lf 8389304349) (lf 8389304349)) (node (lf 1040507) (lf 7674566188674247294990) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p33987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429481b81b31f4d48ae39485550a6d468e15491a285a30b443704993902248ac4c9491192d22442472c607103d214e42988e4a5cb141c53552e390060aa421183e0a5c300fc0218345055e0bba96fc8c311d547068e0876ea5bb09e477452b7a56e01c296dc30f062a0fda96cc071256e02e24e2c13f138943fe021804521fe44a431b912692931c9433a490f929225fc487494592d2251296bc80710160c5421f52d597664b4e2178c8ca5a31c6432f454b8a96086448c895f113921664bb885900e1227e48d821311e2227a959c071256608ea967c189011d4b3649088839306220a2ebc5d7011d25be4c5896f0edd4b06038885912ee232419e488784264b0444352cb924621e64c28878a59312942e552b7a576215a438c8cd127621c28f0c12302b1332e40391e090c3062c0b241a983522182624d2b71996312246ac97f11a94b1e3cf897192fe25c43b7492592ee2492962c89710d3260c43452c3924a4b064bb889aa54f4b049538dd0a583181c3088da2a5734ae466f52bf929623aa665c42319954af648a92bb930a218295cc42719494ade2138429183d4ad608e808e9b2f181c3058d96a567228c42b52b18be22e0a957c5cb10b701c442d8926a55b24944bb891695e70da41e748a592ee2292578caf115e6023a955c113011d4aa60cb808ea54f182c6ce52a5868a4a8e395832691df0f9447785e2a54315bc227848ea53f0a0411d45e590121ccc26a882f0efa179294ec36706ca4952477c8ef11e624d294dc803084e49aa945c7c32515247e4bf891ea53323cc47748d791ae252e4b4894aa463200c2139230a52f1234339499393262394410c7ff10421da41f05295a376261a949c32d064548ce31592329f770b2c7dd52918f721c6440f528f822203b2946c6db0f0a17aa945c15507654a2623b865ea50f132c27f52858976023a8cac80b24fe0fd48ca836506ce495a447c983111d4a0e44e928190b601c293fc80b0dbe0af415f919291bf25dc46f48e39276238a93ec66d0d652576389881e8d972574365527b8b0e460263ac80b0bce1e241fb49898f3231d2427c84f131149e629e874090a7214c4c38810a4ef0ae4370527590160ae42198735105e1dfc1fb527381d214d2933d267123d49c640582b908661cd41f7877f105d20963ff8824a4df1c7c412526d8e5247f2935c7bd104516ee4058435105d0d4606f834a869b0d44042834c8b6b16ec3be85b4a4d31c843ff87bd085a2082933c97f1331499626b84d30065498e3ff87b90e322082331c62b0cc54986317872f091a1f3c33d525f8996491a92ec293051a194a92dc62f0c6609ba4acc85312b21b2a499c6cb130e26544ac485190a224ca92cc98b1259495e26d84d90065495626884cd006546e68dc892c85db104c38482eca4a719fc3305251a46e2662927c6310c6600ca926c7bb0c22207a486c9691219492e4c4898b12c549268cb8960917f1bac91a873f117e26544b052478e1647f2922c71324871ffc41052418c5a1e9c3808652a47f08bc13a523d81d20ae42188326a47718b438291fca47348ac4c9523792fe252291ac2a5065e0c2a1e9c3d30d9548ce23b8662a36b46d4413523186ba0f8217dc6bd0d921d0417d851ca45f0aa41ae83e8a45b15942d0481f8ffe207a915c995130d230e4b488c2a45303cc07880270106059a913c26d0e6209c242dc95f10b548962238490873b010c146822904a50e4e1c98777073902fe01f82df017d488e0bc812502820854910c8790353261444c41a78ade179a007c1a9001e069a90fc0ff0421487609981310f15486e0038009034548661af83eea42f01043d28150a42b1dfc3c485b2a42701040c7808ea42319b425a91eaa41f18bc33786e0a41b08a4128824f24171eac1cb520984520942903c39707261e943d582990d65481602b844d0996123a901c28f051a0bb2900c7030dfa1ac28ffc4af096213fa8fec80b05661b828fdc72f23f3132c3704001802600042c5845ca3ef00fc17384fb018547ae02a91eaa3eb0154148808ea3e70a1c1e151f19012474c06091ef855e1c2c8f6c4cf0dc147ae1388031092547a60c98220a3cf015c25a808ea3cb0f5434d8252a3c70b7c1aa51e1901610f28efc38d07a21e8c12951dd87ae0f3c3d2839aa3b7474c060870b05d9476608a8220a3af1fd43aa83d701161ad28eac4bf0fea1d4c35a51d3807e02fa451c9851145472e02a91caa39f0a348e751d18022000411d86f1047d473e02a822904e1473618891c8a39709c400f808ea39301541478272a38f004c003800100e211e442a8901930624028e2c7ff0f7a10bc41351c38ede0f848e0c97112fe23a28dfc12f029d46a640491a8a37b1cdc29c51bb932a23928dcc84f132d46de3ff84290e420aa441291b5a34a0f928d0c6290f3e1bc48d051b386be0e6a328c62d0ca146c6119832d059946be40484cf0bd546b63ff842b0332100415383e4a357067c1f451a989aa17922f6c8090bd9469e3cd86f5081220428d2c99711cf262c47351a386b20f828d0c2390c81467e25d86b492b721a44c189128bdb13542b785ec87a7262c4ad43d187a602241e8519d86ba0f9a8cdc36504e1466622384af0f4611aa8cbc995132546562f5878907e9464e2f585750aee00ca8c8c44d092d1abe041808906a91ab6356808d0d5d) (ReplayFast.packedGroup 6 0x123a9a0c811252a0f8a99fc72d0f9612cc2608672a67b0a4c136533b845e09b299cc45d11fe01c299bc5c10b414cd68d187d52667251c4bc533192de265a997c2b906554cb61da8394a65706240b25329853e1ac2993c7910d021f5a992c29b079d4c8e42b88b304bd4c861938329056e09c298fc8cd10ad4c6e0c7814ca60f0ae41f752db8d0248d63779234a5b3220c42652d18a9e132c297529f822603c2944c29d0d610cfe42b88cd067d49ae2da85b30ae60592929c56f0bd548d622d863ca45f0a7435a5229923e1682911c11101e114c636b8530a41b111c24951f18b821f528f2c03725b123be40188ee85f71c8c17d51e3852e47928f0c051263522fe19788bea3bf06ac91151939012464a8edc0432419475e01f91f0a35700fc8ed51a38f7e4a228cec29723bd265614d91d69317200c8d549858c564c1a4c1c80b25b525fe40191a292fb012c8f049778c564b424bac03b253d25ce0c483ce92db1c5c91a496980a648a24b3c423245d257e3ff926a82a300fc0a84957822e478a1f2c80307c918f6314863c828300e40a0465f8c56197a11ec03b047908fe01d823e847700ec11d445f807a117a22ec03d08b9118601e8460816b00dc05a40b7806e02da058c037016102ce01b80b2817300dc05c415b8096056a0acc04b02b1055e0258156828b00e40a240d38092034a06bc04901ad035602480d481b7012406d40d980920362130c04d04c1098e026826284bf013412f41478072051a231c03d08c5090601d824084cb013413241438072050a4a9c803233911ee027847a88fb013c23e4479809e11e223fc04f08fd208e3ff88228cc318ac33048b9931622e24a0c98b128121764ca885c928f26544a3484b92be212a47dc95f11f522c64af88b0914f257c453486592be21924a8c95f12a5232e4af88ca90df257c437491992be2462483c95f120d21264bb8848920b25dc4a848f992ee23e2457c977115d21ee4bb887a91e725dc48248d991e62362469c8f311a522f647988bc8d9725a4365495592d2259a4a1c97f12f923464bf88d0923b25fc48e493d92fe250a478c8f1127924de478893691ff23c447f493b91e2255a495c8f11255246e478891a921723c448548f792762552466c93b119922ce49d88b2915324ec4544847930a211a455c98511ed22464c28890908b260c4224875930622aa3b7c9750edd217e4b9876e90bb25b43b7410b90ea042a038c85f00e1215e42e807090ab215c038484d90aa01c200dc84d0035212e425801a9093212400d4847908e006a8dac4290e421ffc0ce82a9236924b6388862b24a51da6307842b033e0f8c3b687ff07ca1b243b486c3104e265c4c5892d0bc549be3ff926e87c3200c1f043e990060fa21f1c80307c50f9e40183e6904f1ffc41345e39002178a31fc6290c7d19063148640a603015c980530380ae4c0a97fc05125fd21860298860a51f014494749498c5e252297dc55125f54bb637e92eca543015c95052a5855e4a9291fc055247d489e02a9226817f045c05f525d8c5a4972912c05724490bb615982eca47b1cdc91e524d8e3e49320d3c809034d48664059218a4130a349045211852648428fbc11923ed475614f91d484db0154136426f80aa09ba138c05504e109d602a82748927015c249449780ae125a248c0570921123e02b848e892b015c24a519180ae4642417c807105d09ce02a827284a3010c128519b80aa466a2f4c8090bd1179e40485e687ef202c1fb45eb901217aa062c03f0189030601f80c0846318cc118414f8082053a0a5c041029503be02880ee81e70144079467b8c5e19ea8dfc041237d059e029816682d3014c0b4416d80a605b20b5c05302d503c602880f081d7014407540ed80a203b2061c03f0185031e01f80c6829b01040a6416580a6059298ec04102a1194e31686528caf18b432b46798c5e19e233bc62f0ced19d631786748ce718bc339424f8086093a12bc04304ad094e021825284ab010c12a4469808a11a2233c04508cd11b6022846c88d70114235446f808a11ba1f7c80b07dd0fc640583f087e7202c1f943f590160fd28d3c7fd234d195631686548cb318b432c4817900a205a982c051260900960218024a5c31bfc970528d90124a3292dc05524b546660229198908b211400d531b81d6029498cc0a70dc14c5e038814110f2215a98acd5718660cbc6035313892618c4227878aa6231e2c09c930aa61f1b7415f82bd0f164c362b8857300654c2e36e86db0152493a984d11f226a0e9484644dd88a213740138578a60f1c6433053058226149497f53038a464c062268490a5ff029c076529780a201541924d9d9b3a184430b8bda9b3b2f3c30a8d9c859b1bc411c82cc8d3f1f24394862f0d3e4a5a6bfcd7f25fb015c2da4dd58f721eec6ea4c478e421c646234d7f8f9216d42db844f092135d626b80e50151175e2ea85d696f32de45ab8d750be635fa97dc72925f3132c29a4dbf8386071c7be4b87a1b640fc1b890ea804b01dc012825296f32de42fe85f71b7d2de65bc85ef170d214e3fe8852a5ef18ac38e87c125ed4bd621492f4a5ef097433052f58e42264e3fe8992a5e7295c2fd8a5ca5e31e5c37688118ffa2042977c2b305dd22ee4b488baa5db00fc02285590a114bae2fd8a76a5d311dc7a651b38082010c3d291b2a5cf)) (q (ReplayFast.packedGroup 6 0x176293ec29324f92bae3e9863715d55366223846aa9af003402e80610b8a1184a6ac8fb124d534e3388270a9a3135429a54cf8b5e16c43c554cd90f20502a65c63508d553261488270a98f04bc0c28168a98b08a412754c3822e474aa60c253073a0a6433a54bf8cf64cf433954bd8cb20a6432854bb8e160bca4bdc79112f53f167e29113058e452aa5cc1150a0952de93f83f4a96b133c2f454b38f7a490a9c3d38712f152c64bc87d8a95f21444ce924ca95b4d2440f51a38c56468aa55c7330b7552a624693ab294a16f433d8861052600b413653358e2a18ac3429334a94f251c4c354a5891a1f3c2d948e58f762392a51c70505e1528634687d4a3f718bc8fd549fa532267c921496b92d618faa4ec2950695526e43180b0a933040419c80b12576231aa4bc96b0fa9525692186c307c115fe468894312e20dec2bf87d8a9271f5c4a18964a923256445b548f8d96217aa46d3d524854d369a68467088e16caa45c35710b9522634d87faa90f11dc92686111336244428c5485854e0f82943c54f250d4cb64cd8999128a250c31f87d704664cb2a41c77f072951f6a3e899aa90317fc61449419282258a9f6d3ed133151fe346863f12d61f5a4bdc68d0c7925ae4a0897a917b22f44b5547d92aa1cfaa3dc77d0ff551e62028b18a70f465c40f52498f360ffc408494da492207a46cc705270d0ece97b825d129a23641d9533b8d464cec33d5477826a04dc3f05421a842119a3f0c7ed0fc21e2aa04c1bb03d25022a3ac02d004e057c9ee5473a43a5162a38c37104754efe249848f240a4efaa37c16928db04dc09a878aa8d7027c08691d301824ff407584cb0e6e50d2a34c90b10e5519e07e80b310c623cc2888478a8cb09ac3988322a8c7514442654618b12517e0918144a7171ac49c586b68a1314243688500913f041c44f8544a8bb0d9415e83f4a8b705041e188e310fd50ce24d8443028650cc22e5459831a052aa2bc65d04c1515600380b2a8a7062414883d4916b1974130847f121622d28fcc46b08ce1c0c8fc5451910621d40ab825f03a60bdc075544f806e040c426544d89761494370864309ee11a2a25c6650a5a1242a24c6690b52124aa23c0ff006e012c091885510f2510aa22c6d30dbe1412a21c1bf0285510609281ab028508de11b8460a87f1eac32c5201896a19b490091f9092150f6485888c8a6f1624221845c8a6314c429b543b809e012c84e4a178e5a20ba504c857119a0cea502ca171412109c50253b381124ecaa1cc4b509294be639992f8a86f1b3436b8504a86b1c2c9cb543391fe2202a18c4a110b150be0468352a85b1c243d4881689f713cc27d86e0a8570a0c01d804b02ea4a02a14c17d0246166c0ad54278a4e03baa12c94b10bd508e1b183d4a843153c247541f8246050aa0ec22b04a5506e14c802d243a0e44a0cc64904a5505e146826ca82b16ac0b454138ff20f52a08c64b08d5503e09281b3028524e64378938a81b124434c8560a81722a443f54098126035405992bb10d5501e38286e105aa194aa02d3b50165500e1b8814110fa219445380b3002208faa00c44708cd035e04980d6a7ff191c23553fd813e04340764821a32e46ec41053fb90061d9436588eb133620823b2c7650ed64fe692193f7a34a0f829fac29504a54fce14b8250a7e3088c11f82630c6a196c3595285808a4a129f7d28100e22224485815b002e11e29f6c9430fad438e07d80f921c54fae0c7838907b1411604b80d49ff3041c07e8ff88a9300e401e803b2089150e2a180690a914fa62548f58a7cf063c1cd53e59e923b8c32e8f5ea7c7161c0a153db810a4f6a9f0c18907ad4f7e37a879910214f7698685b6a7b7020c1eb53d981160f5a9ebc4af24194f564a18998a7a7088c11d42db85b609429e8c401163d4f3e9e783fb07fa2c5a9e7cbf5080e2cd29e6c31502220d2a9e5c40b162d4d561fa935507e14f260c8931ca78f0acc1f9435b8eee0fd211ac35b046a0df29e2c115018d4f0e0c3816aa783043c07853bf8e5e1b829dec10d018d4eee39088269ffb07a47fe53b991a20dea9dbc13f06f5168e2b285a28c831bbc32053b590ca21f29d9c08306a54ec63d88822a75f4af405a53ad86ae0eba9d5c72f0f9e123433953a989821ada9d3c2390f3e18fa9d2c42f12bd4e8e1ab8970a7431b241f4539f8c5225c29cec3ff12fd4e6e3908824a7330abc1935397855e1b82606c6f318194e5639a8433105d190622d8640a72718d422f53918f9e1e2a9a7c72f269d4e3e3d18678a71b027c019538b8f8e19ea622c7211889168e0aa85c10b454e260c28164a70f09343294c0d8dea30329c2d25125ed235e46b83aca7070d7c1f842bf857e0fca9c0c67d0ce94a0e9418210a6ff2164436537d8dbe0bc29bdc35d07c54de60c5816aa6ef1c0c1285375852209ca9b9c67d0ca54dc60c983d6a6df06641f1536d86be0e5a9b5c2e50dc14da60c38164a66f159499b5367849a4d963828658a6c71c0c23553618822205a9afc35907cd4d7615383e4a6b71cdc370535985660fba9abc35f0f154d5615c8440a6a70acc90c53518142474a33cc7c70cf14d3e246852ea69b112c2335267a4ce168a9a5c8f3122d4d1633e84710ce519e634d86730cf21b34398925d268a09b29a4d23910214d1e3988672a68b08a43295343888e) (ReplayFast.packedGroup 6 0x8c04755b9ab72052aae0d21d02950e061c683810f1556fe24e850f0a8956f627680b2ab77012c0ea9282ab73485c90e55b78f921f1c24955b5809e110c99c55b38702094aad8c29f0d6556be0f0950cab5b155c2eb55ab8e5e19d298dc389263551060bc94408143028405186e0ab53192c23455a78a26079406a541189765042ad2c30701a5531614694c4ab47144406a55a183d20bfc069559f83d24112acec08902d5553601c954cab3700e40be84a92a9956660ff946aab2f110c32e847aab2b0b841a655938126139c05a4b1596122c3c3058b14ab2304348e953af807e04540474547894603f42738093275e151aa16c5250a521b826b5c733105d2de620a942c96df2de4ac88b6f0bfe17ec5a84b6fab222dbc3008d6aab2317e42f885f5169d563e295852d0dc1563609281b70b1650caac5c499010e23d429b84df018156262cd8158ab0f04941b88140ab0b0224045866d0d6954fe13e953eab0712d43369300ab03070c2c392c384264b0c2e2557f8c920e72abec85711c60f0aabdc173025607544438156aaf304940db817d0b0e55de0a19575a5961712ab9c28307460f0aab8c02b01dd55be01480eaaadb09e4111823eaad70a7c14b8652aad3241c940800508f10c3e052830f01dd559e0e19565842648840a155638fd60f62ab0c31304de557e01480eea72712fc2b086b109be4e4aaaec03d094a4a02aadc09701a555662cd8e7aa5ab0144039832b06a53b0e7618ce1194e10945e44ec3a5aa109c2158bac9c9739147618f0706ea392aaabc0f91c713ae6721817d1d7137063428dc0aaab05c40918156aa7f0e841e14dc58d0a350a6c5c62f2a7e371422d8d8b1b1319fc6c4553f8d1a1a046c3845b1b8d54eea9d8f4509463d6296ed53f25ba3b4aaa9c37527a555463aa86acaa9f06040bc8e54aa9b4a0443e8142aa97043404f80eaaa931dcc40b42f3808600fc179554781fe551604a80b0aa8718b431993f49d8b0614097814a9c9b10dc4174e459d8a39341b68e449d8b0dbc1b88ec4aa831f4c6aa42498112092498e53d98c5e18b414f93d90d654f9e1e893e707ad54fe142827f1d8154f601e803b1d9154ee25584a71e794ace11192b2aa7354e40e081af1c8154e672681ab1d192e4e38487731726205aa9bc62d0c6211b2a9ac0ff020e3852a99c039007a393aa98c111062a0d4aa97c02100e60302a94c29b07ad549604f80eeaa230e6c1e84f05aa223c1413d8ee8aa230a2413f8ed4aa1f51d404754ff9d6606ac74a53298eae4ca2a7bc0ff012a54a2a76c1b11d392e4e5c98415107a0f4263fc50f0b2a36325c9cb930c4231fa6e4c1871b7b08041104ced96ee36f40ce8cec98ff31fc5c98415107a20fc6e452cd8daa1b6c29d852f0f0a17ac73b8e710a1e16546ca85dd1cb93726317862d0d5a3c4c6e48f5f1caa548c8ffc1b71d353726789862f0c5a1ab46e48e5b0b0e2cec7898e5b039a386c1718b9918b13c4e0c6931c9b9318bc3e98dc91a9e3bb633f8d549b9318b46a34dc58c5a18bc6e58d999b8a19fc6e44c7f97261b6c316862f0e1220f441f86230c421ab47888f131e3231fc6cc8f0d09fe16146b7cd731ade1a046b64d999e223c4c78b877b0daa1b6c3c2862d0c6211b423591ff0a0a3c3c29785b305be143c2ca8eed0e763662645c1770b3232060ac92cd0b8931fe316863109be13942368f0c972720fc63f8b931d552e5633f8d4e972718b4317883d0d5a3c646408b951726321e342868d171532060d88e8898ff0b04a87828b2a4a31fc0bf8c810fa620fca8894f705c60b7c0e18e451c92395401d861d1ca612ac39d8a93067d320641f883d29fd31fea92950f082a18b43178e43107a20fca9181cd1bfe0b8c16f94ed1d4e31fc6438c810cfe322a63fc62d0c5e1f4c75c861d1d6e1cec63f8c858d023212a92d50f082a549441e883f29fe1f4ca96d3c91d71549620a950f107a20fca9181b129fe1f4c9e48e9aaa4754445ca551f98b2317c22d8c54aa1f547c20a862f0c6620f441f952329f62c7ca9291bf04e2543aa95c86901a554a605895278352084aa92d4fb1d7e02240a68ea1024204bc73d81d502fe53fc10a83bb112e220c0ab55239d7e396c0e18b1f29fe54861dd8b26aa3f18b4317883d107e1ab2a8ec49d10a9546e25b89b0a9df18b431994eea9ef083ca7b5519804e0302a8bce891d020dc472055158a4e1242a89c6371d6554463178b930d0a2d0aa87ce7b1dd23c641d28b26aa1b05cc0ac550b91f6222219fc105067d54263bd87850b6d2e4e316862f17261a045c655078c5a18cc14c8252aa0b3acc2c48eb8936318b4318846a935b26b44d8808eaa070e9473055018bd634f25ccced31cb60dc478c4b958c5a18bc5c7cb8f173219fc5ca54ff8c5e18b43568d4f168e351c6aa867f29f553f60c7931c87c7265c47383e2a9f753d475f54f99d8618dc78654f7a9ee37fc0d88dfca9ef071c0dd8e7ca9eb06c475054f384e20c8a98fd31f067153c61ce8322a9df0a5c12954ed9d563a8c1b88e42a9d73d347ad859b1ced53a6316862f0116022435854e7884220baa72c7a7102d538e38987b1248523663d588d8a4fb12d493e485b90b617129a5d34b0a8947ce42b88e323e5538624f84430b1211f42e38927920e249aa6fc7050ca150560c59414a9bb062c2d594db8966))) (q (q (ReplayFast.packedGroup 6 0xd8c33c838f20a21fbc1cd941122861f8c8a4819729a71fe41eb47ef871e414433c823706c60da48ce91450a8e423413b802f071a1fba8f1c65b04e11fbe3d5960322861f8c8a4819723b90e3e33c823706c609dc0168ef11dea04cc1c795c50f16447c335c66b04e11f8e2cd806f00d651842c495748cf308dc8ce91450a8e423413b802d005e45348f1828504fe441488f838b04e2414432d87c70f9e19e4128960b2292534c37f870b0fc61fbaa69c547211a46748a28237005a478c8a68285220a09dc13f911f04da0e2c82882710f8e19e4128960b22920abc178937121c2574c2a3908d0b3601bc03580672b011fbe23691428cf300b48ce91e304ee453413f911f04e21f3c3e3865b046e151c1429105071641443b89145211a19e48a186510df21f8cb0491488fc701ac2cd94e10b121a446d84679a29a0a148828237049a00b48ce91e304ee09fc88f82710f8e0f5c016919d04ee453413f911f04e2196c11b8547050a44141c5905106d24514846806f00d6019c090802f0116020c0cb819308ce452487084df0b36096c7dc81bf028221dc43e890110ca571c23e425b804e474a11bd19d04ee00b40178ef11dea1fbc11b914d050a09fc882911f049e094cafc827104da489c3828679055e0f5417886e1011613d423342378fde46748a28547211a01bc13b802d005e3bc477a94132292166c11b863529a609c488f8279220a50448a184430fc641442c4846111ea2404441847d04b650a23f1c18f243a1f8c1ea54d5a9aa1712a69c67907a108de2a3908d04ee00b40178ef11dea094c8828279223e09c432d866b243a414411b9604a827065ca094237888601bc2cd847d120621e445582368fdf4674016877123c61fbc1e851e384ee453413f911f04e2489c339519d84ee00b4a6991e3229a0a14882919d0f461e94129519da9a609dc01691e3229a09fc88f82710f8e09b41429105233a3bc477a921d2c26093c12995f90e0a0abc257893905e202f4ae15613a0a2534c13b802d23c6453413f911f04e21f1c1368285220a46743e88ef11dea0da41c08573217a584c3fb9148ac27151c846806f00d6584c25791430b125184440892b0b95584e2a3908d00d6019c13b8121005e570c247850b01c24024acf886d10f6161c0a251e3a33a534c3e88547211a01bc0358277003a00b40178ef11dea1f8c25a87ef0ff2583490e9149223e414413c91052822450c2c4961323c60da4a3088811256586c2e356138a8e009c011801d005a00bc9ee8492a33b534c3fa919cac1b19b4138519da9a60f3413b801d005a3bd48a6828504fe441488f919d049e094cafc827104da1c1415796151271534e13b960d29a641449b8961321c1586e2a39619a11a585e2cc914aa9a709dc0168ef11dea063c90e83d52b8a534c88f561585e213d49075613ac1645242a3908d00d6019c10c88971106584ab06d60d07a1584e2a3908d2c2304848a585992b5d583e136911e8433086c10c81bf2ba63ee2b06c7750ee23bc477a83810f56441413c8285223e49f48a6560b84ee58260cb83d6846f01bc03594610b1208dab03c1b32bc158168a19603897611aab00c4b5092557e612794df04a557cea668fb8aaff065c3fc84c10bb1151e13b8547226a0624af983cea56b008c00e84b72569533626f81150181151e0979051217a09dc016802f04fa0a0c145911f220a4534138866d228a50448a185470316061c8a490e10356476ca6645478516453413b802d04fa447c138866d228a00bc14191051de23bd4335946d2afe50448a1844306d2196c097905100de01ac0908547229216240a28877120211f48edc5952295151e0178283220a0a2c8a68ef11dea09dc016827d223e09c4335946d2afe50448a187a50c920ed4097813523b60b04336914520a242f426085d90a8e57e40d590e0abff0f543f295fd8fe251b2afcc277005a3bc477a858f299a44d4af983d50f9251b43f787a3229a094c1429104a99b04bc828806f00d609dc090802d1de23bd413e82830516447c882914d04e219b4335865b228a51b4221957f08fa0da4a668902abeb050491082108a8f008c00e808f0d6e4ebc087811d0e723ee480491470a22151aaf9c1892be604dc13b8ef11dea57e488f82792bea4412afcc1892bf24534af9812f026a09dc7788ef50cd657b48ee55d7abae4022afdc11523a557e6af9813704ee3bc477a82850516441489a81892beb0e043e383d6abe709dc01695f3229a09fcaf555f386d204bc828806f00d609dc09080271de23bd4afa946d0f561e94af986b2abef03b480455f5825e04d413b8771072e06243f183d6abe7021c25a84bf098212ec8a291472292450c2c4814510fa23ec29b95f189be139caf7c0c11f7157b609b802d28da0e04a0c55eb84e2447aaf4c1d72179579e2c495e588ce450a49cc447095e119a30dc0fd0a26177406a89390c35578e08184e70165578604a80b2ab9f05e40f095ce9ad71f346b555df893a11e2aeec17303aa221c0ac55dba28e149c80455d98972023aaebc31b22815756259848eaba73bc477a81d303ba5746a359008ab9f048cab355cd813e043406055cb8886167c23c55c9825e08140b34b0f83b642f24f3c5dd03e206ec58749e593ce279404755c7802602caae2c27d04f244d41c59104a863013ca1855c3803a) (ReplayFast.packedGroup 6 0x5f40bd9149226a57b422ac5ad2afd08de016920a82bb00bc11b905100d6423485e81ab02f20e040318121004600740168ef11dea11542a39147097e023c0c5815d22921624905954d01fe03e4ae88fb8a417013c02691452c1a447a2a3c06b211a42f48288107240e45240c584c10a8d481e08381ab02f204849034455a0a242f40d5817907020484043808301ea11548a385472292481e2c48649aaca076c8a54547a0a205e4035908d1de23bd4a3b8381026a414401c8063005a53742ec91450b1e16b4027946d2bda452c4269419240e143c480865b08fd115607a90bd035605e4031812102264024024858b2a990e06035908d005e12642a391450782450c25284a32292451c0c585ab2b86155c247406ba0a2018c0908027003a00bc0a9817100d6451425a83c122860e0425284a32292451c8a5857321c211548f381972726222c45986492012149c24880ef0cb619b417b911f26120992324c171094a452400e81210946451c8a584b50ae6438422a91e72726222443780690c92142cacf90bc8c9300748f384b5005e192222ac1e10946451c0348171022604648048fb9037e024c22a87ef9132084a22ac1bf00d24aec43c80b308aa510a2b9c195023a570a1c0c06b228a0f048a184b520a205c4025803900c6008c016802f0ae651243f7808301ea213442c888310c60e0447f90e1275e04740878fb9228e4024ac982c1049e09441b1920a8703009c011801d005a3bc477a87f92afe4c341c083d48fdf05c4025803900c6007401791e7272622243f79280a7270654870819711ff04848a5815303c256bc0ab858f24224c223f7c19521c212d408380f9228e402429386498b9e123a2b9c06b228a0f048a184b520a200b48a485890ae618d4324824f0fde44d49c986450c6a162425a8171009600e40318121004e00bc7788ef52896118c47a88ab11fe220c491885511025184a1382d501824efc2c7815b0776171aa13cfb905e2040c07b82af228e509c804544b804e137c06084ed1f714e4e2c48171009600e40318121004603d4426807125025534441892b11fe21f42319461283643840df8fb92ba6055c1dd85ca8fdf00b41278635096a05c4025803900c6048401187ef00e2553447f846309be4e4ca0d940da81a4382a0dc083275e04747dc84e7228d50360d590bca72705c40318027003a479c06081931f72511c87047ef896a00740178ef11dea03d48f3819321c203fc08380f91f72451c80482d50a4e512c27d940c8c9315cc324863520a201ac8a283c1228616240b8804b0072018c013801d06d20d8c1269461072e21f447d928108c603d426f91e70186064c7dc80ff21c115ce03591450782450c25a905102e2012c0a9803900c60484016825306d20d8ca30887710fa220c9408573240e19b4984961702b515ce00e80f523ce00b412984b5005e3bc477a8193079a4384359810701f219a48a390090702149c2b9848e80d74144017854700d6452406682368cf3040c8a340cd8b3605c4025803900c60484013802d08861624335946106d2094c31a846111ea22ac4808883019a2152335c59b0096018c090802710ee21f448088832502033623c958901ea142c066838d83a657da035c54700d641440b8804b0072018c0168ef11dea13041e0914308861f8c426866b1202094c1b1838d240e0e5c32d87a508fa163c33c47e382a6008c00e802d01ea023c0cb8195226a4c2487083a304da03e4aeb466b8c6a110c0b8804b02a600e4031802d109a01c448088ff08be137c33587e304e2534c98447e38982196c34d847d0b1e1762335c4c102a6020c0cb913526120e8c138826d2282196c34c831b08f6402428585110ac2451a2a3c49b0782450a035d05102e200e403591490782450c2a386678b3e452a2a3c4430982012c0318121004600740ad8547110a222432d88ab120e4a0423c80f50a16023c0ca90e1020e451c3a993928a8f056ca1e847c871b0d8c26080270046007401687f92afe0e34359930d27210f06017941080d700b4017806b046f50448a1406ba852221443c817100d6518431a836904a501be0b8804b00c6009c25f84bb228e450ca27958b1f71018e016827700de151c8468237226a0a0c1459105229a018c25a84c1097645148a49143078241443f18369076e094c31a806a878308dc89a828b229a0a0c882827d223e09dc0168ef11dea0f02031c237226a0a2c8a68283220a09f488f8277005a3bc477a8063078319aca0d4063846e44d413e911f04ee00b4031827080d7162422194292a161182031c02f046e44d4141910505164534a08914320a209f488f8547211a01ac32d866d228a018c8a487e30b360f04a704063805e08dc89a8283220a0a2c8a69411228609f488f866d228a110c01682770fde094c34d865b20a2151c846806700c6199c2ec819521c242f40d581d52af60edc8ef4667846e44d4145914d05064414016827704a61914127827d223e151c846806f00d60484011858f08fa199c48582f1111a42f40ac81d521c246760ca93ae8fdf00bc11b913505064414145914d2822450c828827d223e151c846806706d20d8c1cb92070ee21dd43d2866d228a1f8c8a485bd0cf317640ca90e10b16573c8a54667805a0abc136438f8cce09bc39586b4846f151c8468277005e46748a2823706d2)) (q (ReplayFast.packedGroup 6 0x450c22184791202242c426944f111a03f42b9cfb912fa40240e9946a8abb143c2cf804b00c6008c00e93af011e3ee407a810f289e471c804886903ee568a2a3c473211a012c035914d08aa451c255819500de018c011801d09664ebc0478fb901ea043ca27900910d2024c8a581f70a260352239c1950046007409b90bd08e6451425993af011e3ee40879009043e179c4f3914a88e742f4035914d08aa451c0ca806f20a200e40318023003a00bc11b9143097205749d7808f1f7203d404a943110c602cc1c6c4df08cd08de02790bd095600e403182371f7206cc04a8103256e578a11bd0bd004e5334ac6406fa0a205bc036817902e205f40bd90e1211a452489a90bd00de3ee40d98095071a450c1c79145088608dc8a38455897a15ca1c7cef11dea12cc2d582f52bfa17621c6c02f1de23bd425c82f528da11ac3d595fe85eb1f949df423789ce578c43188f90b161172037d05102fa45240bc90e100ca01b40b7806b229a009c011802d275e12cc25c84bd228a450c8a3806f299a4d2c221959708f6478c88f406f8a1e452a035d05100460bd4035817902fa43841c6914880d70bd411b806f00d64414828803900c6008c00e838f08aa4524260838d21c211cc04785d901ea043408c858f2012451caf4888712fa42342d590bd228a025c24e937f2b4514de44b821288e7008c1c690e1098208dc01c8063024200b40c58197211a44d41b8814110ee21f443f8869110621d445388e311fe55cc8a291410a6e151c3f1826d25020bdc18d90092bd20364239897c8a8f04840a0887711064384ae981568a6f447c98493f088ab0e3c17a823700de41440318121003a161c0a1887710fa21d447d85470aba137c22a9143094a557429b846308ba451431a8019096a479c93e86b3223e196c130826305ee16a487080f9020e40248a385272a4916a60c3819326111576828806f046e0bd42c395190a8f018c09080f50232566c8a344558242161c0a18881125608dc031802309f2451cacd84a901ea041c2e2928521c2061cb0c438f80de01ac8829051071e151c3e880630242482a1c7c06b00de1fd48289105226a0e4c1b88b2085eb0e3c3f3905100de08dc7dc85a9071e11548a4817d0cf204840a1887d0ee2018c017855d27260bd4aa6959b2aba127c8a39143228a191c24786b70aa211a217ad5c3229205f403480ff020603dc87091472012061c0c9940505ea451233cc0630242126425f86792a994e4e7dc85a900de41441c7845522921dc4011801d2a1e1576090817d028621f411b8063005e03d4acd955d228e450c32386b70aba11a222ac23700c60484011801d005e13043f693ff228611548468171028621dc4419393011e176407a858f2a9a128c8a38573229656bc870539382e2018c0ca939321c2451424d944688ab130411b80630242008c00e818b011e03d422a954d093653748a24455a17a025400e84c10046062c047806d02f205ec87091350ae6506c087957f228e40242c785ab228a110ca33438fa0a23bc477a838f02e205f40bd908d229244d422a946c871f3ee42d4806f20a20484011801d005e050ca0180f500d203fc08180f721c2451c80484bf0ae6023c8a4818703260bd48a2852727de501217ad08d097e22044958877110600e40908027005a00bc7788ef50b365624a1482f50b8e074c98484430fa203b4075838f062e504ea269142a80b008c00e802f0a4e51d424754039f7216a4037812120a208dc031802f2a9a1264a0184df280a1294af25405a0a201bc7dc85a92806137c11b812100c6553424c814310ee220c01791492bca1264090802f1de23bd424d84a3228a451ca24857328da43848a5908d11fe56bc2c7957e88af137c24c863508ae11a48a154038242050c43e88650166025485e53ef8cd212422d4d0510a8e01bc035910520a2018c090802f1de23bd4260858b22864ffc23584670c6a137c2d487d128ee1fe4846913502e20dc40a0887d10fe219445388e3047e0f1400887e3016516a626f84c100de01ac882905100c604847788ef5284e42340b885a9032a065c870913501fe500a2d4d0511dea3bc42609427211a05c426f806f00d644140138023003a00b4ae185d901ea4c342ad91470b521e2ca1190bd226a0254a0295868b53163c828908d02e2012c035803900c600b43bf85a90f9e0e6c8a282712296504c24e93090a1e4fbaa13c18b283351b49dfc5ad0bb1482e3fc913506e205048cec87f11c60f22037d05100de50341e08023071a151e2c39148871b13048ce406fa0a25034828806f02ba4234035838d078307347dc42f5893e19aa175c2eb0da60bd21c6c171220a018c0908027004600b49d7811523a6064c8d582c1226a0abc1b8814510fa229c9e9960e82bb008c85e81ab036643847dc8187275d01be0438499096a12fc26084bb228a451c8a4914302fa01bc846815d281901be260914902fa12ec8a184b5228a110c25f91470932021c09080270b3601bc48088832bbe0e06ac4850b0a220e320aec03900c6009c7788ef5217a06cc7dc95990182402426f838080d7414485e815d036e01aa1c0c0fd2b69057601794110b16450a035d05100d642342a3823702ba43840c3838100c604840138023003a0f04aa6914301ea023c8f384bf228a451ca19810309be57ba2a3cef11dea) (q (ReplayFast.packedGroup 6 0x450c0bb8499097e12c401e914d228a166c22180ad11ea21342c2806e815b00b4480867880df01ac0998131004e00b47788ef508ba118426f86350c6e4414129838b072244d43c580c10fa63ee40568b6d0f922dda035c0630242009c011801d20a200e4035914d00de02e48a484ad019a42f40ae838d030e118c8a3811d256a023c8a184b10b12451402795b52a9a137c0d995ee88c7414405c91490b0e42f482881b7019a0e340c3815d00d6453405c9149095a01bc82880630242009c011801d2a9a050c0278049000e003443e91452012219447d810f011e12bc8a195e32be611721c6c15d01724524037905121c242f40d581210b0e19220aec0b9229241442c3838d228a03d4066806b229a02e48a484ad00de41440908023003a118c047815d031244d43e991db0b51118e0668463071a451406690bd00d6453405c9149095a01bc8288027005a12dc8a184430aba3ee4ac589010c8e19e6335847c8c8f02e48a4838d0b8f476c8a2455d81ea03fc07b940f21c2402443b81ff01da240428591db08f1118e7788ef5228e041c08180fd21c23ee4acc9008871b03d406680b9229241440138587071a057c0b195c3096212048a380ed0c8d0e3606690bd00de41440908ef11dea0e340a19441281e05748708fb92b3212c433c438d81ea0334035914d01724524256806f00460074440892b071a450c257808f031244d41e0c7d30b950e3685e80b922924144017838d21c2481c07c9147201212c4293848e871b2204495887d11f6246406680f500d6453405c9149095a01bc01381872b8612c48a3810301fa3ee480492c9299a07fc9fe84630a161a342a140cd80d6453405c914900de4144090908d019a0e348a185892c2e050c440892b095a17121c6c0cd211a02e48a4806f20a20484b0b83c121c2161c0a1887711060e344be43c1819a01ac8a680b9229212b403790510242008c2ae9145095e0f047dc93af0326161c89a87d30b510f062ae9145095e0334846804b00d6453405c9149095a01bc828803900c6048401785c7226a064cae180f5021e2154aa6900925760f022e3c4ad02421f4c2c385a982864b2c2e3455d819a423405c914900de4144090855d285215ce442887927c51576828806b229a01bc05c9149211a012c066855d095a00e4031802d0cd615cc7dc85a92012221c8a3851101fa11fc4858070910f009c3f445a9805a01ac8a6866b019a423405c9149095a01bc8288121110e447c98485a9075645041e7820306d24ff40a0850b10ee240423f488780d64234238802d244e09c4136831b0ce645043e383a326e244d22b9c02d00d6453433580cd211a02e48a4806f20a2221c1368573020603dc8a39009256a0c6c0c99141074644d22b9c04b0aba12b401c8063004e2134480888308fe25f428581d30ae657da443c0cd211a012c035914d01724524256806f20a200e40318121261216a495a83cf228e0da408193168cd7196c32e95ea8ae707dc8a5455d895a00e40318121005e021c07a8115021e50c4aa68fb92012218c1e0d5e70126137c05940cda11a012c035914d01724524256806f20a200e4031802d0aba45142cd81c321c203348a183c101ea0454087811d286221347dc9009228e21b4480851101ae11fc17b865d2c1d033605c914900d64534256806f20a200e422180cd0cd64414a30836906e244d40c983ce878341440138573228e0f043f4c4f9018115ce035914d017245240379051095a018c2c385728fc7074c110455da11a01ac8a680b9229212b4037905100c6157425884af228e450c2c496170ae7012c01c8ef11dea171442d8921020603f444185728abb42343f1855d229607b485e47e3809601ac8a680b9229212b403790510072018c011801d11122234940892b01ea023c8a58599038643840c991350fa6161c2e34679a28e191e07e90088abb423405c914900de0484239d61702b102e6037806b229a414401c8063024200b40178ef11dea11cc87080b9228a12cc30e9147020e12ac2ae815d037e42347dc804b2ba62134434888302b2055c2c7848f0926142c397864704da0bdc06c900901d251aa323d3090cea065c3f285d88abb01ac8a6861d228e12ac23990e1020e02e48a284b300de414401c8063005e19e4247850b0aba42340c590bd2b86191c80480492bd24dfc822455d8072018c8a581070ab919e608385ab211a15748a54647a1c2041c828803900c6037c8a58b0f13524a0a2aec04b03c24a0a2a3c517229502e605c861d228d0e360f0914a84331fa43ef946c8173013c031806b229a12840379051007211cc8708107250221f4a188863113600bc10c808b0106062c0cb908d226a151c8a181c3071a11cc870810700de4144090802d02820da41b89105049e0b0405c8fb92ba6084a2a3d0510072013c035914d0942018c037810710aa22ac01385468433414401c804f00d64534250806300de11cc870810710aa22ac01382192b8612e48a18547888657c422f804f00c601ac8a684a100de414401c8107250221f4090802d0c6a18dc882825306d2070c0a0421980c601ac8a6806f20a200e423990e1020e50c444d80870a8e0864846454788e64384037905102ba086a239d14b0a8e4514239908d009601ac8a68455228e12ac0ca806f20a200e40318ef11dea167c287855d0972) (ReplayFast.packedGroup 6 0x1762124c48f2b56124a098d617003903363b895b72a2102e604980b8803b00741c6862321c102e607b80b2803b0e348709147003a05dc066406b8e06194a00ec04b000a02140318121004e00bc2399051026204cc85e80ad00d6007405c81591112220c940944f00763ee48e98249220902e60028085004e074c0f495f6803b01ac017847320a204c409980ad217a012c002808500c604840138ef11dea142c00e914308ca0564444888310de4a04ab4944f2b3e00ec8a28fb923a6030480491050a5a14ac27e82d50dc1007603590bd0096018c090801d111202e40ac406ba17a00140428121004e3bc477a810301fa3ee4804946b23a657340e9914b0e16056444688f100d6447c90182af08f603ba035c1211dea03f480481031f723bc41c690e128d6074c0ac888d11e2222c45982032282452c85e83ab00d611ee285855c80d70014042802723a60234031802f2a4a0bdc15782652356196c14c849100d511ce1c690e1000a02140468063024200bc2d48473020603f47dc900927fa54940e9820305ee056485e914b2282222c4428889116621e4483847b223e0eac132825f0cb6006424891450a1e577a239c5a9009611cc444803900c600749409143000a023401784ab093a45348a284910d3a580a2d4d0bd0a16048405c8159111a23c48a5855d8bba1862279c37127a60b048e9447b800a0a441469135220a06dcac3447392fa11960e9838d21c20014230c089010a08821c6d0bd02420754a868883112e06c40b982148717088c12f406f89f60302035d1450cba453200ec03d09464a02002c12100d604bc85e908d00de43840029147071a402407c838b2292115408c8fb9035a00748a286672bb9007603790e100d642f400291470716452422a81191f7206b40c88461071a4024097908d0242008c00e802f08ca163c2ec95ad091d119607c95dc8717118403790e1071a4024035812f211a42f41c5914501f205cc0ea8121005e06c410995dd112e163c434848f0a1641121c5c06f21c20e3480480f9000a451c035812f211a05cc85e81d50096018c0909589093e2224940955d006e450c7dc81190715118603790e1071a402407c8005228e01ac097908d02e642f40ea804b00c6048425884bd096e45148a491432b125574444438d800a451c0358ef11dea044c1c5914308aa45241c68fb908c222144558465228a110cae684a509be161422e44658226009c01784b10a4e5734248952509e61cc4a1a91d288c301ac0029147022611548a4812f211a01bcb0890e0871b01ac097908d00de43840b990bd03aa03fc0d6838d04251156011801d032212f4047438d8716450c01e806b025e423403790e102e6012c031889b113a2164aae849922920644ae1438b800a451c035812f211a01bc8708173217a0754013802f096e06c423387e909be3ee407f80950703549c059400580de4384035812f211a42f4099813100c604840178107015a0e047dc8455007a450c002810d071645240d896172bb90e2e011801d03225762002c455000a0e348a6802f00d604c409980ad00de4384083812f211a42f40ea802d20120e2c8a283910a2221b4479866b08f50e2e22a803d228600bc257846708aa00f48a184af024201ac85e812f211a01bc870802f026204cc056810702e6075426f81b1113e0e2caee4455805e01ac0988133015a01bc8708107025e42340b990bd03aa012c0318121005a3bc477a884d10d2220c0ab81590b1e11548a2846120124114aad850b05ee123c24b826d01164c241eb87c72b711186035812f211a01bc8708173009600bc0988133015a041c031884d08aa451485e83811f72008c00e810d08c245240c884638966023a230c12100c601ac85e812f211a01bc870802f026204cc05681730096041c42681d5110611ca22ac06b025e4234090806f21c205cc85e81d51106199c0ac4391812e568a1c6c02f00d604c409980ad00de4384083812f211a05cc85e81d50096018c0908ef11dea0e444268883071a05648a2858f2b1245240c884c10fc217621c8c02f007a00ec8a1941122090e3625a812100c601ac85e812f211a01bc870802f026204cc05683811f72041c0b981d5004600b4434888302ae05642c7960d091e4c2428592132b3e043480440ad893212ac24e914d015a45121c0c1ad006e041c0b995ba815b3bc477a84a30952450c1c6914880df01ac011818d00de451c05695c3275e0e047dc438da7fe51243c54381821e402407a83808717142c2c7848e870304bc84690bd2296144c275940882bb1f943f8921c815b02b4066c621229102b624c806b025e423485e80ad228a12bc8a180b92c2e04bc846817702420564446892b0b0a171205cc1ed229502b6035812f211a05dc24c808700de451c85e8121004e00b42cd80ad228612ec8a680b91202220cac481d303d2402433580ed0a1611fa05cc0ad228612ec8a6812f211a166c23881770b7e1264043804b217a04cc031802712262484a278fb90182452c2da85e709be119428785dd0a8617243468dcc815b04bc846859b02ee12640438121004e110c056890111060e0423c40ad888600f4097908d0b3605dc025806302423bc477a884d289e03f47dc900928d6452c0e9850f2b1250f4aef406f80d60634097908d0096018c011801d08aa047495a9149011e))))) (q (q (q (ReplayFast.packedGroup 6 0x44d43e9914c819b0074846812f20a242f40d5810b03fe4382061c005016e163c00e908d0112030c8a3810701fa438480481ff02d5030e0178005011a02dc2c7848f01863ee400e908d229616442cb84930cb61cbc036812f20a204d40318121004e00b47788ef50a46149c80480db229a033414b828d048247dc89a824902861b843e9877110fa0b541cb895104aa18d434940cd816e0074846914b0b2e164406d914d000a01b4097905100c6048488280cd052244d43e98371233a0512066c005011a00bc05b858f003a423409781350542033412440db805e0074846914b217a07c404b805b000a023405b858f0926196c247850b00da04bc828803900c604847798eef1de23bd41498299053e19a488f9105226a51b411183710f1a0514098887710fa450c4348875108a229c06d8263088a55b41848305073e18e4a4740c3820603dcaed40b780da0074846812f20a2001409080b7228a02b4061914d05320a7c0ae9105226a45241b881a32aea05120d1c0c3229a02dc8a2815d22920074846812f0b0e4142061c0c3229202dc8a2801d211a02b409790512af242f2061c67d016e451400e908d025e41440028089011a00bc7788ef5071e16ac89a85d9091e124cadb872f28da19d48cc87a30f4a0a348a191050c6e0dc463b40ad803a423409a8137000a023401780ad228e030c8a684ad094e45248a185ab2841030e017801d211a04dc09a80ad228e01a4036812f20a242f4002808500c60484013829305320a7c88f9105226a0dc40ae91490b0e051443e8865114e4f4cab682c108ae581c2528fb9228613e4061415d803a423409a81371de23bd43f094dc816f00748468135026e0014044808d005e3bc477a80b7093e126c2509149228645343f093ff283102de00e908d025e414485e81b7003a42340979051000a02dc88f8291226a0a34882837100da42f40468063005e561c43b887d1202229c8a5815d08f20064221823f2996450a0aec005010a009c285851720120e34076410b803a42340979051217a3bc477a81b328d63ee205bc225226a0574804806d003a42340979051217a00147788ef5016e0a64882810b2b0e06cca0695991f71042e00280b705324414111801d211a04bc8288225226a0dc40ae9009010a009c1c680ed01d61cdc17b850b08e20234031802f1de23bd443b887d120221d4453847904be55b422183a10c6a450c8a084690632132ca26852e816f452c112913502ba40240028085004e013c1c680ed01d61cdc17b850b04b201b400e908d025e414401c808900c60484016914d0542197445a847f0022089c481890912024aec43c88b311ee213413283a1074e05ac8a085ed0632068c120814106d20dcc1dd86930c6a02dc1608254816f4384036801d211a04bc8288005011a04840178ef31dde3bc477a814323f2450c2c1845b12de02dc11b810a844b05748048027000a02141c680eb05ee03b42858063052e0a7c882914d044622d20d1c01d211a0574804838d004e001404280eb217a076c232812f20a206ac17b80ed0a1601b403181211de63bbc239914d2756197445a8bb108fe2f840088225044e0e841d389030bbe21e444881410286068c3d091c288e70ed400e908d009e0574804838d004e001404280eb217a04bc82881ab01da1cdc285806d00c600bc7788ef5053244141c983712b0e2e9443b887d07422404ab4914108f2041c18c84432826451a232c01d211a5674002438d803a42340b181ff003a423485e812f20a243840d5914b026e179c17ac5dd16f905762a3801d211a013c036812f20a200e4031812102ba006423c8903120221e442680f901fa43848a382410286161c30f914884830074846812f20a206dc85e415d809e01b400e908d025e414401c90bd000a0214031802702ba11fc23c865d088645348a18299053e441489a81312502215c43e88a92b0e13cc0d98fb882630014042802701fa03dc098415d803a423485e8097009e01b409790510072001404280630242009c4818901108e213422180fd01ee450c098d1470fd23ee2036c01d211a04bc82890bd000a0224042808d00c6009c7788ef500da01940be817b229244d4148838f05ea0a5c14f911f228a51b4882914d0cba088c3f885d90b1e058c8a58131201207c404b851701aa51a423f413181da03ac28582f7116900760028089011a3bc477a801d0b1e04c40b8817502ee414489a914902ba1762098c01d000a02342c78089026245242ec87df071a44d400e858f000a02340448131229217643e88153010a018c09080271de23bd4120829305321fb488f9309220a48741119051217a0dc41e288db110651440ab81e92011090600e858f000a0234017914d08e60924146910508f600742c7813122920e348a68473000a00bc0468249051a157403490bd220a124c32d9135011217643e8808500c6009c7788ef50d26253c43c88a308ca487482883712b0e09040d982c123a63ee22aec02f000a023400e858f08e645342ae84ab094e451ca1091428abb0014017808d003a163c2398249051a441401d84930cb645340448131229217643e8804b00c6215c47b869308f718d431b846b228511ce00e86672289119600e858f000a02340448131229217640a987750eee1e9498e8138871b00742c78005011a022409891490fee) (ReplayFast.packedGroup 6 0x45926ebcdd7218d1fa63f49432a88741642c2905ca86743ac83f81f71ff51fa63f4909503ca3f7aa14d0a721d607b483f542785660d7c20783f4a6a7103c9a954238992178a93cc71524f1508612e9332a83f153c29a4ded85720fca6f4c5e70bd21e2436f83f49bcb37b46f286811bd137ae3468dea89fb0fdc36c86df105e1df42f544f589ea13f4370541ba7664dbaa0cc6e528fd505e05080c0a82721a4324540d8dca1a344bd89410e7d502626592728893112437050df8d9a1b5c27f50c38e0e4a1a10cc21907e9415e86181b720ad40de81b81c321bd501e38b873ea80b1a6ca01c7c70ce94ffe1238032a7eb091c11853f1886248629f7c071123615129f1c7a30d364e3c9e9c6530cae12bc223870308cd4f46043808b0441437e81b81b7214940de81581b1206d413e3da85c10fb13ede33e82330ca5054685d81bb036206dc7db90df02a2413a9e5c1910299122e02b848b00654efe04685d8a527096494953938dae17aa99dc88d06460cac14a933aa2ab14ec2844947928e25820b3c18b02cd403e807851722a94e26357936f823608829b3c29d06a94d8e08f83548d3b1a7414a865298eb31d436f85e89baf161c8164dab9bba36ac3028dd6a6af485443085bca6971ad43295349a97a1ad43285335a66a023425d824f0ca54cce3d987110d0a198499987d6a33f4974329919f0cb148be38282d90ca6196425d922ea6870f5c1cc533b82220d52085c79302154cd632c94bd049d4c9e1a2923ca6271ec43dd8db2a4e71cdc939530f857210c41fb530989961bf497d89510a094c0e3b89482a5ab19f439f521985724862964c0df0a614ad6097816699731ec43de8cb8a4af1e241b192570bd54aa62f385e90aee136c01952858aea13642f5527d899e491a93dc24304612b4e3178ad3249d49b63469249a7da538a675c7130dca538c346947c96eb33ac5ba819d1b7523be15786ff0dc11d9e307819f104a208c36186c10ece23ba913c4b5091d48963cf868d23b5482e37f84d524d9482638594bb27ea0bc2377c6ef0dca35c2903c32f054a52441675203a9261cfa900c42d23b647e69ea94e2a3c74d2492148d78f82097446b91e2a3ef492494a939ca3c719fc97b51df86b20ff49b743fb86b20feca424dc18d1a37028edc3bb0f6e1f5a8e3c29324011f9637387e48653129419451c382f255928d1c1812b01467603b92d4a33305e4ab3514d82f6516a8a4c77f2675451e3df9334a28b18b4a03514390164c3a8a0c05726251fc63de87f088f712a423d51358256577230dc0970c3503563d880d4a23f025cad050e3835a53da870c07d28e942f609793888ecb1c7ca4343b38f820eca35fc6bf0ec9168e3e185a2917f1c5c45f508d8072477a3f6c35d0fd9414638994b28c3305dc30c43c1895a0f020a3c17b028d40260bd9586872303f41c84ff981fa568a7dcc0fd2b4d3bd625395969de705dcac44eef84f2554a6e9c1112ac1373613f94569b4b0a0ca384c7787f64f42606c40927952f963d9932697c312e42ec46678316199a280c2990a0108962088224852f0a5cad94bdd830a57225e8c4bb2b512ec613c93d292f71b944bd4ba5835a551a590c71b2345035e07b80d685b70a5416d4b0f81fa438a50bc1091ff1279e3738c0c930b1ee44c2497d82e225f24bbc7b912ed259e401896682a306340a849578536255a4d4c0fb067a54ac46245df821a177a4a8c09f2b210c3e088830e924f12bca6c48ff821a549247dc4b9136123d63e58a1691e71eac9b348f1895e4d0a45ac4b1260522ae2579224911b010c90448878e6e03a419547f1884e527c91847ed854e109c1f047e983ba078480a438f86c60e3a3f2d34929651f860be95768d7b1ae435e93f88f4b0abca5f4679899e494a335c29b255119a639886768ccf16b40b4406b88ce01ac23546498952042442646478232031a31cc707102d18662cd812b02b5177e04f93fd0e6e03aa2e4c5950b92249c2e245c98b2a143c23c45c7805a05a22d4c04b02ee21622cbc27f0c6e088c11e455d8f46194a2a3c72906a5148e08880ef061e4c6215dc2bb063a4c62280c64b04a513ce092817d036e4f8a23dc5130a8911ce37f875a8783060c1e0445d807a23e442c800d08b911964ad8544828f0dc40a341a98352086a22bc44908cd1116465889c874f044c077438f86c200ca1c6c03104a10dce11494168653535422e432190164d5a184c11123c10c16318862f0f0a1dec2d982d589621242150c2a117ba2f443028be485430a846cf860d1ba50a8630986091b4909060c68220846f0ca436c8320844f1c04a724225a4321ea410cc6d3102d02de05b84fe83474d8c282415d8a02141438194d8826306340a581330bd5042e3df85c12669036e373924881ab1e3ca5640cda4f6419a061d01d231614448c440b78e16474c28440ad8e4a19ca036c1a5111e21da031c171283d00762338939089214ba002cef11dea00140468089003a423405b858f00c6452410c85d880c70074846812f20a201b42c3806280db127c056914480c702dc2e380b70b1e01b400e908d025e414401c90bd000a0224042808d00c60484017848f0a16030c06690090092025caa68859035621b487087e301a90336061800500da0074846812f20a2018c09080cd02865534440804d1256447c2e582910526)) (q (ReplayFast.packedGroup 6 0xde43ec83af075a09fc0918171095a164c11185c50fc224a449088b3110609840ac871907c50ab63b583f90f2657c421387b706ba2a7c551876f11d21af4a66856b0ad2250c6338d0f0abe355c38994e30afa1fc44cd8d49055a0aac4aa864911b1157e3b583f90f2657c43db835d27f230cc39584270ede159c69f88090aca34cca668c6711d224f433c8d051a1e1bfc15783450892352491a864124f619f41198d510eb60bbc317855f0142475a687c3db08351dae3b5883f0f260fe421387b706ba1dbca66856718ba34ec20a8713268a2ffa3b5d3911a1e20fc3c983f9084e1edc1ae876b0e261dbca6687f10ace3174153841517fd1dae6888d3b0ace1daa687c3f92bea10543d488050f26109c3db835d0ede158c2b28d0f0e3e1fc415381a717f957d61fc84270f6e0d7447486bf034e57d29c8c4d50f260fe421387b706ba1dbc2b185ea9a1f2fe45388a731a160a9c3f885eb0e321b6c26d84d92722343aafbc7930f6e0d7440188d112e257a42b38b3eabeb1e4c3db835d100623444b885652be72cf4af48c5aa73f317462f8567273d24763088d288ed71dac38f860b123957c63db9230abdb1c7c3088826abd31e4c1ae95e8a4630d7421386bd102248c4af655ef855e0c92a12c7cf0e6219d2591c62b284a4bda1fdc4272ba20fec5915391871e4e422d1c42f0b45528e15994a2a75b0a9419782ce8f570eec9d644678f56119aaf6c6bd23c548c64c386c3237648c245fc68504ba22fa9cbc737272d57ae3b885b6abd30eec09f83fd06f5579e1ae83e8a92b1e4ca4a55e5826a05b2324c67d108a49243ea873d0e7e0efc1de8648abbf1e4c22d897aabbb1b5c192495f8f5616322d1c5a30c2a247c4af55db8e261f92aecc8d106f1569e39295a6abaf10b4ac953918ade4e42ae9c4cf0c721dd42f554cd8776109c1ae87b1100623a435f94ccaba310043f6457d8afa538a9a2c2a70fe1168e30a85a2842f131439e93450a31085610a8065042d573ea36816ca57f1a144b392bf25ed52c6a4594b0ab9306240b454978af625c2391c2a90e4551268e7832292f71a34a4b897aa5b7200c15384c5289149ee3c992da8d8b183c36251c1852609ca4c5c25d0cc11b16212835d1006159c0cf927b0bc61b2436291c1131549ee212835d033e49eaae3c7b112b946e68dc88e4ab8b1c4c472544d88020a9c375944cab771084a7155b9a34a538a48ec997104d16362e085650f2624744a195b90b194fe6214872105524fe2adcc65123e10f8e0cc842b07c6490a1b5c68d0dca1ec43c9899b133215f44a289430c7e0dac3eb457d8d1a18a43d887ff0f26266c4cc8945128615f44b847238e4613144ac5229a4522662adbc6d905e156d637f82eeab671bd406a55af8dfe0bc2ad6c681274d56a638c8662a5eb100c15386f525e947ce14391f2ab4f1ed42e08565123e250c2d0934523e14f7e20193dea6971b943655335849e4cd49a54dd3851e374aad1c10f01d95686147834e92bf26644af4467a7fe119aacec3830f15566638f84c527f54ad60c292b4ab2f1dfc417476f8ffe1dba3b5c80311ce1daaac9c7212485564638986e723c55256346897b0b0a1f52474c8e929291dbe35f876f12e24a64a4ac99929291afe36386be816b024c07b80b491df1cac477558d851e0d2a93bc8070e6a49daa17c087285d562e2bf898caa8f551c1fb44fd886a13f2984c55126111dae3b5896eab131a643ad55878f9a16eaac0c5510996140aabdc2330f4e4dca96cd2d902b1522e3db948aaaef1cb433953978e122e4c9cb446f897211baabac7cd1c994ffe02280430cb1119e9ff84669c9b1cd4726549183565242ab9c4cf0a0955a62fd85ff16b146c637c875b2362194aab3c87b122d558605080c4aabb1b6c3c555538a9e1892aa3c2b3083d5136a2683e6a4af0d8492b552b871e1e2aa93c7990ffa51c62b294708ed71b1c3b583e0a3071cec8c1552587ee0fcc1af841e88bf18dc22f547b8eea51eaa8cc5f10bfe2e22a88c7370a69543e322870c8ca319f42298650aa1712ac2a254098a9e5022a7bc2b908620fca1c0c1db070153963e38672a9c31ddc3bf87fa8afb1f542be897aa9bb015402b867aa9b31b7c17748b191622222158c25905615356046826ea9a711c433154cd8f6e0d5c2bf54cb81d214c2a5ec25d12d952ce95e85448cc31c4434287b30cc1527e1238230913f05cc0f0889e8703025407f81ad0701524e0928140a9230494a47c1792be9521e34287b30fad51c63159470a90b48740a7548389aa17a2a3fc4d524e547c63c991f0a09f1e4c827547d8e6e135437051f18f6a47c245ec8bd0e813f067e084e51f7d51de29e873ca8eb1c5434686e508b614f44bd894192821cf2a38c7bf12e14a4e39f92930cc14e06461895506161cfc12c9380a8d319f446c42b186c20ac2a21c72d0f9619d293dc803125e24d44b892990d8e0fa22bfc7930afd45968b2944285630ac493d541f8996507a224c62d0e0a23cc224945a84630adc135823082bb1424257815ca8cf010c01f82ea88cf50fc23386528897112c233546189721892a2dc8f311b2119e25d8466a8af153ca27c4cb0a0951363b586caa3db1bf48f653a38f6e4e8a37bc7cf12910b3e05786f7059d512e04480830695512637b86caa88f0a6c1a554338b0e43ea8b2c5870b16) (q (ReplayFast.packedGroup 6 0x10bc64d4cb199620ab4672562b855a30628fcd1f90ed558a62f885ff16f9589e9ea87a911d958969348c9aa9cf10b46465477a9ce33da5eac68d28ed2f4eb128bd50c0e2f4ab12c60f0c2a36bab11d409185132d61568cb4995b0ab4656454b8302041c2a5561d890e14bab0cc775235e4a6ab06c40516754f563d48d250f5258349ea94e78c022cea9ead61919ed48c63d895c727aa1daa412d239104935ce2019230997358745bb86011ae51c9e39394e692bb32e44ae56218f7a328ab0fc67f164158762fd85ff16a9586e3de9230ac331dd48d75617896a0a6435b54a98e5e52a2b0ac5fb19f9584e38f860b103d58464cd8999128a250cb0453ed8f624fb4ae34c3d8e2a1c5c61e4dcb9a7a1a3469b4dc79b86372c3408dc69b3337046cc560f91da58366928b3b1ba317e468d48ed9ba223b26f3c6850cfe379ab05c36b2b8d58263d89494ac0b1ccc29755ff8966124aafec11b06a957e69da8062abef13548f751bd81d249cc8de8553092557d63d8881ea8fb0adca3e55f386ae1e844b755f1a3e24f5447247c58f8a20ba959c2792565151e04980d286130444184854701e157ae0b581650f9251b2a12c87d0289475e37e85590eb5234eaf58d5f1a4e234c4c091d72ba6341a8ebc5fd169526065a589811a4d234e6938b4b11a626062f98d4091a7349c5a591d707f2349cac48ce12bd6357c2088c690f262d2ca128357276e234c4c091af0ade413c69a55ed84ba354a3a3c747014157aead48b4aa33304a42c09198abb357644c6535b85724d6aaf4c6011a0d575e2fc8d40ab5b03144a88647014614d2ad4c5ff1a4d562615688e91a4d4ade95b8ba4a36346c44085581a482531433a470f88561c3aabdc6f12b59117e253845ea8fb2024a3e51ed901247b223dc0fd08f5186e0f8861aa23f03ec88f50e180ea43825a9c6f916a555de3dd95eca99b1ee4ad454cb8dfa56029d3c6f1274d0a5e1158296a943479c04780510a61518e0269462a65b1e4499647db91a2250c1bc957b0fb536fe6df903f039a3eb2a12c3bb18d124be3e595768d8f09a4a1243e7925e24d44b892990d8e0f9a971c5510a5d23a615688e925c6475c5a553d38be617f467d4dd18bfe17c459f4b7f9ba217cc5bf48e991d217c42ff94b5167d23a6a5a88e9106623b64768d3ea3b7022c8ed53a186e64f4a9cfc22d04e94e5e1ff8b1ea72320cc41c8d56a69b20e469752e390664a6e94d85ff0bf62cda94dcd050bfa2d2293dc70127fd49e603f8043008201f41eb8392a46b1a6432a51ef81d246f28edc0830ac1475e2fe8d06a3634a5436248ed8be62d22474c2ad1a820ab42f98b4a8d8b0d74971456b85520f82239c6e924f10ab6239883f0ad61b14156842729c634ec2f98b448d8b520c23982ad084e1edc921871f29c615f641f8d108ad711cc156842729c615a641f8d2088e715ac2b4857d0be211ca2bec5690ad61e4c21387b7055a490c38f95d724c64a6ca718d3f1aae35446198d150d8a181c2aa857d178d15a62f484d50ad115f6699848d299515ae59d88ed1a4915a621387b7055a490c38f8d1511da2ce2239cb3f11da34fa1fdc34508e50ab6474856907f6265c47382ad084e0d74113883f0ad65744601857d180123a62b4899711ce2cecae88bfa8ad30fec15687090ad21e3440b456987f62de42b4456b968215f45a245698ad60fec213835d11d220fc8d883bb0ad146c64cc856b11d2475c1fd87091286235446882ad084e1edc1ae83af0fb2413c0a985bf236257ca8ebc8d10f6e0d74401939f2bd257dc3148b40a36315bcaf5881691d30fec15682268ad70fec1608b3b0ad62de462c456b9332250c46a84270f6e0d741dd856a8ad3317c2be8c6287f70fec2b488e9080a2c5c1fd856907fe10143c7899912861edc1ae8803163e2cec2f885fb167e2cdc8eb867d11b22d0431489710aca46c28ebd1f1236319e459e43fb87f6265c473899912860ab43db835d10062d24ae88c071a4a1e4c2f98d3f2362352431489710aca34cc33c85fd1a0946c669287930f6e093446c88f30cfa12ec8f887d70faa34cc1da85bf0cf24c0c9a643fb932e239c1fd89991286235421387b706ba319c5a483bb0f2a15ae8ed83af075a09fc2b54d0f888e11a2490c8e724b22482640c7130e792f96404862f0e6247ba5a9c7252b11267e37986ed16a5111622282108ca305dc64044ef8e7a19442774593916609822b5c99912861f644cb88e711a20ff48ef93f906f21dbc1bd856b0b26222c4be4921a742178a476c4050ad123a620185688fdb1e548ed47e190060a9c37586ca8ed71e44a504769900a4e5a3b3c4d70a69190639b86408d7b1af45a4456b844615aa387c769234a1d9a360c6151ba11af60ce8d3e8c930abc395834506450f8e94c899f11da21442b68607104e1b042f142ad87c60ab41fc8d250ad31edc3c792308abf1a1459043e387c60fe415387f10e26157c1568d208abf15a41f1c2ad0abe0f8a320c0e906490f8e15683e30f2a31622b4c3e30f221e343db82ad07f21fb447588bb054e1fc438f87190e1e0d7421386bd1a3a347c68486990aaa46c21f1c3e30ad115ae45988a904c22f9411e4569855a20fc62c841517f60fe415682a70fe21c4c690455f882a2fea1f1c3f90f6e109c1ae876f11d2250c46a88d127f20ab41dd91db06f6) (ReplayFast.packedGroup 6 0x352a1dbc6dd0f0e0fd46cf8f0727b21dec36a87850dba1e1c3178773135239a41db9639072a0e5c8e790bd025e074c1008205249e3a343b78ead1c5e28ac048817f01f20c940698c23188621a40ce8536876f0edc6344a2b8f0e18b431987732c720e541cb82db2ccd26a61db8d9f1e0e1e1c316862f0c661dcc02583a502ea3b641388275063647348e78277052638bc77883951e5203ec5158c8319121a0c96043b79b3e3c1c317863306d20edc1dc8beb1db209c413a831b239a473c04482931c5e3bc47258f2919e639a4746809703d259ac4d44cf3825e540a5f5cd9f1e0e0eec1dc83690c5a18cc1d28e6917d6540c044818504a639125f5c3691b3e3c1c3bd862d0c5e18cc3188773025e3914746950704a63ca4046865d1e3e1244249967902c617b43fd8beb1bba067c679550382ca074c10082051d1a3ab471780f92ab621a444b8211029a54e29ecc05300aa4f62a25c7110e7d3b565a586dd0f0e3b541fa8ce09dab0f6c20096972c4d37c67328e7b0cba39c2331ce831cba0e947444551aa063a92186c62f0c660bdc13a830d08765a4c76d430d85ee0c34317863304ea367c3bd8773155a2aa4b0c95ed1d062d2c0d88ea502365464a25834d0d52145631087fa861b0bdc31796932a0a0fe4a8c862f1aa61f0438e96190c5a352c17b863304ea3b546f886d50f0a1b3c6049669054a20ec6af92f11266263c461894b061a4bdc331867d0a2a1d6c68b91a90aa235042638d06aa331b6c3c28b932a32357ab57c5eb1a81541636e878707e94f6673483a51db1367e9ec95050ef61e1431688fb1362249c045808d096e0f5c42095491ebe3d4c7ac96af0b663d842ca850f1b3d5abe36a86db0a5d5ab6045808d079d59a6b348d58ad535aa475a53e9a7d212b42558f54a7d34fa47af56ab8c5e354ab54cea50cba3afab53c08b13615a9625384ad1e7d5a8e764956d1db95a860cb87f707ad5a7e317863329915a762488f3aad373cec31b8ecaaa0b5414b4cc8412c315526b358d58a6c70a6c9b155059ab259acaa44e43aa0a390aaa4d3d91e8a5524693569797263022b4ac7f707a155269ec95492d2a162c72d5695871253f2aa4d3d90dba1e1c794954907ea589aaa4c6cf2a91544ea898ebeac3358646ae5693abda30d29ecc7f527b1589e67096271abd57b6af68ca6a65318b431784bf26515a460c495c326555a3e6708423194d5a363bd8785040216dab45c29d13255a2670884eb1e795a1eb398b4aad0b37fc75382c71d455a0e7408e85058e37f2b40c93d131a469ab3fcea31d560db4756567d80fe01ec1a5567b8daa1b3c311875a89f313e423456798c5e18c42d58492acef3b0431b8edcaceb061c1105513aa263a8a644c62d0c5e320c33f8c88ace71884a7d4da98e221c546d4567184723022b37c62d0c5e021c04286b0acdb1b6c3c295199a4e17aca8c566b8c5a18bc6a5867f1aa559a661a832f181117563bd86db0d9e1dcc3fd85d50c3a26c427f8d5f1a0e17ec6935667825e4c2ab32c77b0f0a18842d956638c5a18cc16c829504a1598636d862d0d9e18c425b965f8a0a11b295bceb31c223a5407f8179256d597628580f0acb716ac297565986ae0eb2b2bc4bf13254aae25e92aa91834a4492894cc917322e44605655985a0cbc5ff5547aa8e0fc24d6c409081a26b2355c7050d36157200ec4bb00391aa635486ab011d594e2a785308adf1f342b79648abeb1c7cafa56518e5a1f2ca6e4351a4e60d42954d2852551593e20592deac9b12cca0a85ab005e123ab20d641034e3564a418d112c971844697564980a6015c2de4d718c0235c2b23c357077615fa9abc77f26ad591638592868ed31da421d5643a80a1c1434d83730ab959064198d57168a58fe2ff8d20a727180468044fd89fa1dfc3c4939294ef29dc53d808e88c7015c231563d8e12205a9aec40126b9585e121961686171c74185492188060a9c21486c38e421d721f1c7bb07c50d6e384841305660d6c40b42bf857e03aa1f4c6070ada0f8c49083e9132e1b0c41354238ada508aa88c4cb2a2122f63748717065e22f4167555d8962124a487c7bf121d54ae3d488090db6136ca95476f901255742f545758aca1eec3b744678aea15dc3688466ac77135c0728538a69718a49a553f782220d4a499c6290dda24cc97849938c5e18b4359475d93261d743b193f68ebb490c3ae8992a6e7109c82852df8dce2042919c67b0cea1134913430b88461b1412e92df06150d9614c8250857b0d9415e83f6921f1c6c9194853902a4dcc39f476d8f4204fc1be4521a99a243c29046b98eda1d8436186b910a60f82b1cc7a9008601041cc53438f5201fc021804100fa4d0ab0bc2472c2d119e26d84cf08cd585e446867b2c2e19d29d0c7cb0e5a24bc9d08674a52b4a542b5484990f6212402e8140a5c7132c9714d4d8d1a1a046a65637ac6e3282b1ad63519a558de4748cdaac6b23a464c563399be23a4652560d85020ce446488a510b2002c11d445988b21a3c31e5393a72620ba9a0d6332c1a4d02b19c1991675258694a92f08e4718a4391896117ab1c545ea472390061c8ab18c6fd0ab2133c27f5627880a2d2a99bc7b5266d563608883132b1958664698ca6a7ab23a464951f98f6247e24bbc68112ed1ea63d493d52c32589ab17c2ad1929539e21494e6ac5b)))) (q (q (ReplayFast.packedGroup 6 0x21347a288af067e18b4317879f1cde236c07a83c71d66063464e8c9f0d0219fc00187591941236e45788db04fa0134316863314020b6caa18e1106d200dcabe4a01809a3b24a9e822326451e7e029833f008204bc92788af11b609f412c804d0daa1b7485e8beb0f3e28041958c189403027c0ff8e1101fe3aca3cfd0bd03a6014c020812f249e024413e804d0f3e027c07181ff1d2a38445008eb3035a4a0a3cfcf2b04b2013436a86dd1c6a0cac3cf8a0126fd2fae0e980530c5a18cc10282011c6a4c2c7598e9501f20b6c5f548af91b60cfc020827d009a1b6c36e862d0c660e941d08e6f1e56014c09790bd249e22bc0e9820501523acc71a8e9505b605fc4708bebaab654f49bf484d867e1dec3c2862d0c5e554414e83c50eaa1fcc35894e92cde3cfc25f84b50306000c1d28e6f025e16cc0b440039e7a0ed43c3862d0c661dcc42683690006040c07e8e111c6a0b6c347839491b718b4317849917d63d14a9d861d2d490cfe1da8c8311b60e947378d53067d238607c80ff1c6a38441028315013e03d4075433f99c23acc1da8c8311b60e847958e4f1d920dc43c38773073205eca99827d009a18b43178c1518be318418a8e3501f24a0495988e105820f2419f86811e89354e316862f0932352c5f58f449a971264b5284a119e759e479d4ce1876a320c46d83a11e560e94737811b1b91320e3c387732cc60e5caa148db9c9e05ec13e8ec904460dc412f887511b60f0a426c27d2a863b24111825f10ea236c4268eb319063384727817b078533868df95431d9221347598c8304fa088c12f887511b639bc0ba83c299070dc4641818d1c9d213679e810702fe3b24111953d04fa0134316862f04be21d4426849917d654ea641c3692a863b241b88e4f0446046c11091bf029a074c7378121074a05d449688b102ad23160919316878b1f44316862f2aa1000e79e827d009a0f1446d88e110ea097c001822325023b24a9d849d00860a548f38f3a915f0e941d08e6f1e56061c10081648d17027ca6143c799060e9413e804d07860f1c4578ec92a7a088c1b6825f1e3a21d445988c50d1603e407f81051c6a384477c868f813e02fa345c7d10c5a18bc42b849919123d14345868f19893226316862f0d5a5a2c39c833d1df1320e1d288db110621d4496801502ae07847a048af874a09f4026862d0c660f0c1e383692a860954a838ef905823d140828339119222bc496826500061a2c42c4beb853a1d543584953a2823cea496c27d074a097a35cc42718410c1e317863305ee0c1c35c479f8c5e18cc06995a505ee1ae613a8edc888b041422283388d073c64769836d1e51198e07c81051c55175654493a713d115ee3408eec8aa31a0c0ea81d71c3d14de733812f1c910ede028805506550c36186966d1abd0d2639f924b25bd0c361db830d06921044670430d861a108436e878707de3382231cf1907423ba21dbc349061a329c2118b930842367c36a86dd0f0e18b431787731aa6352c61a8c092c321f0437882a71076356499d966b0e220e541fc8b4b076e254c475894b12aa4a4a1dbc6db0f0a0674b5743498af6329a186c30d194d0cfe3aa879e861b58641868c35067e24b41db85d5155237743178d530c5a352c6af86ed0772598c19683f91b3e1dec3c3877325e2263c4aa86631ab21d541a2834706921fec29b8551032223ec85e84632cee53e41d28df08a6f367c3c3862d0ee63c647698ee90a6e0e941cc90bd1cf5198e3178d532cd6512a2eac62f1aa61f043168d4b125a357c3cb86ed0ffa0cfc19683b707f2189c670835d25e2263c4c6898712aa25c48dd86b907c20a9c60483451ab259ac39f45518732107a1dcc62f0c660a3c13843658aa23aaa19fcbeb125a1b5436e833f064a26a41b29618867f2fac19f87871b3e33846418c89087a1dec3c28773040a198c3b78d41033a2d2a1b2cd9f0ba90cfe5f58c831b3e0cfc1db877b0ee6377463496191792103c5a58c092d320ee436a86dd0f0e18b4319877313520d94b3794e9064a0e641108951217a33ccb414ddd8f0e4c3a679d68503aa06b46fd4aa7821e0902341ce6103d238921dcd6730ff50cfe1b4892d076e2fac19f868307721dec3c287870ee62f245a5819b0ede3502341c369125a0edc36e878707ee106219fc36917d624b41db833f1d220ee62188418867f0da436e86d517d624b41db8d9f0c5a18bc3198cf3237e198c19282711352021404482771d1238847428ea10772012420f82212cd6354c6a582c11cfa1a0c553833e8cc73a4418d866299e70da4679950719063a82679cd9f2a2d322636a86dd064626a479c4c83ac3259ac621c8411ab1308e2e6816a97d70c3461a492d876e2e4c2bd8411184624b421d9669069a3bda496d61918462fac1db857b08222e4c1fc8d9f0ef618b431787731aa6352c6048b4b19c235643e0867f054e0d741f088eb129624b412c83a518861e7cb4387fa9887367c36a86dd06460c9421e8951040a080c6fd8663035a39825f5cbeb184720ecb0c4beb9b3e2facaa48f1897d718b4317883d0d5928ae10281388f3f59bc9b3457b8c5e354c3e08c690c662e4c31682550c4e0d5c6a59619181214dc3cf883b1bde3564b358ed3274e1fcc49f8ecf10ba15ec69349a98c5e18cc1498270876f0c34b558ed5076e3c6a29bcc692ce2) (ReplayFast.packedGroup 6 0x1b5436d86dd0442080c71a83251e8214d417f851316350c1e08b833e84f3043c8f441178c5a18cc16082c727e63b22069c01925760c1c71a80d31c22045cb4480b8822f06cc74a40d3860e38d414d801911465a7c76e80d7009a032c01c86d50dba18b431982db022e3b2413c839b05be255c1a58e9505ee0cac04b847f1d6605e40eb885910da034a23fc193044210c441f841a873718cc31682db1d920a6c00c887902761e1c3b98f1d07360dd474a8125036a05040b889731cdd0c1e00c88a32d3e3b7406b887900a211fc76483071d6605e428a803f013e493c090868f1e3a0dd40e081408a2b00e4b4f8edd0032228c06b847f1d9209e4065804d060e3acc0bc8859113638440df851505824ada28acec904f2044414d834b279a0d5417b8f2b14020eac73781892a5220d4186842f243d11fe14d8019257618b431994ef04a20b6c1c382c11c223c740e5833faa8a3a52183c11105360064451969f1dba035c0658ec9044609e4183834b279a3cac19f803903fe038c74a8e6f024a05c41d59462867f064c9b743079dba3b2413c822303260a6c1608af30475035e79e862d0c66042407e81031df238d4708868f05b61a2c78e8ec905823bba065c4990ba10066b4f8885027600e476e804d01ae39bc0b8833f0ff2215400c8f3d02061e7c708401980323b7406b8e6f02e20cfc01c804d110a1fe442a80f502460c1c17b80f5110a240c25e84b1097e3cfc79d8f451de6166c32e81d3019611fcb2e8e3480333b7406b8e6f02e20cfc01c804d110a1fe442a80f502761454708879f00323cf23cfc7870c5a18cc08480fd020e3be471a8eb305360b6c347819323b9006644280d70ff239bc76e88ad12060c1c25e84b1097e3cfc79d8f450b36373432e801908f90c1e76e80d71cde05c419f8039009a22143fc885502461dec3c387810c5e1dcc1838f3f2a12450479d8ef303a61e7c77c810510990c1e76e80d71cde05c419f8039009a22143fc8855060e25f43cf8ef9020a187c75947f99cde18bc31884990ba21aa43fb8f4509423cec24884930a4e163c7a08e3503ee25f23fbc29f0ff2595a354c4990ef61e1c3c0862f0ee61fdc79f45159dba035c7378171067e013401c86a90a291fde24f950912a51aa6435808701ea21542e88113023a38d475981dd0a8d1746316862f132a3cf228ac0d71cde05c409188850a2a074c457451582b20c1e46d8f4081af21ac0c483071e5614543fb8ef901ae1aa470885d11c6a081418a80eb004e0592354c86b060e3cac28a87f71df2238424c808101ae0a6c0c4952900a63b7402688ad027600e43c3862d0c660b6c76491dd044609e44ab82610d523d1432e8f3b096612c479f8f3d02fa338442a45d190d60c1c79585150fee3be44708499031254a476e804d007203dc2a381d302d6174479f817d1bdd238606b829b0312014cb48808f03a60804102803f1d6638d470888e10a8d035e3178631010e044408f81171c6a3cf470880d70a161444b4e47f7860e3cac0c48edd009a00e436a86dd0c5e18c4196827b0fee0c94102816b02ca009c6118d53010e0384087811309223acc79e8f3b02f254726a9c189060e3cac36e86d5065a1fdc192820502d605940138c231dba09ec02680390c5a18bc6a98eb302f2215424c8d4b1b7a367a6a9c189060e3cac36e86d5065a1fdc192820502ca009c076816b18463b7413d804d00721dec6a98f3f24d605f4293885509523cf26a9c6d50db6187cb2d4c238ef603d4084810501da3cf475985270c3e49aa3fbc3071e561fdc07a8101020a03ec7088eb31c6a027c10080ea8fef3b7413d83071e56062402680390fee354c6de885502f205f47598f3f0402308a6decd4b0fea3d126a9c3071e563b7402680390c5a18bc6a988550932352c6cfd5b11e89354e0c481791b7a3aca3fbc189010a0f5c76e80390fea3d146a583c702fa1fdc79f4515860e3cac0c48edd009a00e4316862f05ee145477c827b05fe38d41028165004e03ac04380f5021e044c7598f3d02f221544cac4a92a763cfc3fc95b08a2b0bdc1838f2b053625cc1b4851505364f8476e80390c5e20d44ca8d532d420d4c7a28f3f01ea05f41e3451585ee11040e985151d663a544709490860f062476e8d9f05ee0c1c17e8e351df20444717830d05360bdc2109447079e4d4ca734e2f853654a441a83529b3f3b744638d9f1df209ec7178f3d02120cf4722c62d0c5e1ce439d8f450fea1ab2717cedd1b3e3be413d804d007218bc8ea8f451a9638bc42a81051c5538be0bc8e2b8c463aca6cfc4210ef61b546cf882f061937be19f88549b3f0a6c21081891dba013445680390c5e26546a98f45079e5a8413f8f3f02fa215407a8ce11e7a1d649b183531b3e4d4c79d865d04ca109c66c4d9f8dba18bc31884b12b861244443816499c3041c08180fd1d66384471a81ff23b13056081885497d7041c109433f84f609fc77c833f1e89236e2c7862f0c6216642cf8f3f2bfe3cea3cfc1d30f3e38d408888af9d2a0754426d1e91d651e7e0fb8f40878f013413f8854867f18b431787f52aa1000e001811b067e0e9473781870a2a088219fc3c7078a3d143e9833e8a2b08040ff8f2b060e38d21e3c3c7076a1dec3b9851519450f1e08d800305ee0a743aa83528007000c0bf81831d660cfe3108f3e8007)) (q (ReplayFast.packedGroup 6 0x2fc16082e31d0a3a041408975027a01c21c8c0fd072221cc48d95be88ff07c40db8e531ca203f424e8465072111663c387730ef61e143b785b308b247fc72a44598db61b54064853308b23a5c74c8e410b0e31fa22cc6db0daa032429981b70bba39442ca8d94878f3a741e381b71cad0f1e74e81bd1e4e3d341cd8f57093a03f43bd8785078a18b431888fb0b663d6c1e488731236151426f846909760f1a1e4c0fd208a567c0e992b525990f1e7b08f571eb604543bd86d50d9e1dcc06380c105be009c781875b26361cec3fd95411e2d0f161cd862f0a1622ac0a3439b8c5a18c425b84f8869759844d84147828e3d5c2888f4c867f53ac19f85950b3239c219fcf490b3e39d2180d46113610be631686312c05051e28985171e8d009631880030c5a11b2001ce95000618740a38eb30362009471a8f410bba1e1436d85eb0daa3cf429a851316bd051e3108002804b3d0417c86cf0db6009427f8e950376051a17cce950bba1b3c36d802509fe1e142f595cd2d122d4208fc4b32cf1009630e8003823e3a5400181b11c55000e79f87850006393c7628e6f023e009436d85eb1d2a1dec7a085b705e900962c7859b0049047e79e878505f23acc08386cf0db613fc0018e4f1d8a39bc79f8e950bd606c45b79135107a20fc08f95231e890be636786db09fe000c727813128b22dbc74a80271726031470896891e8206ec2ee8b5084ab1dec3c2805300ae16e20adc0512719047e31786310b1e166cb008f3a81af04bc92740d387ba0eac59240259e76006631786312ab9000e00c833f0005006600c8f0d02760a1c1418ef919063b22001c0251e7a0064786817b000639bc091811f1c22056c0a0887d01a6229c06b415b80323c34316863306d20dc41b78ec91e3a0b8c12a411f800639bc091804b004a3cf400c8f0d02f604ec01c8df30daa18b436786330206034c0a0836906e20dbc7648c83073a541c12a8ef91dba3d14a9d875b05822e4c1d2873b23ca331c5048cc909c20c0417c893281a7048c0258f3d00323c340bd80390c5e18c443b887d11064a0424c953b093a3cec249858f02b60e944d48edc8007009479e8003023e21f406980191e1a05ec01c862d0c660e6c77c834b1d923a54092814106d20dbc1ce950704aa3c7476e8f4505820b8c1e38e112576049a1a5c11f10fa00641a58f0c87370064786813b19063b241a5d0091d29000e00c8f0d01ea042407e8103020e3be471a8e111d66000c04f81ff1dba0c4c075411f804a3cf4453811f01af042407e80d71df238d476e8307851e0c4c92d411f8072009479e80d300323c340bd811f2501051eae68e10823f013476e80191e1a18b408f839d1d920dc44d7411f82761e1c3178773239e0e62069c499095212746798f3e804b0064786817b027600e43c3862f0ee6047c74a8125004a0da41cc8141190621dc43e887f1df221a446588e301a638d402480fb250212641e487d1239e3b7488f82ff1cde32246a58f4481a7044c74a812500323c340bd802506d2050443f88e302761e1c3b98399023e18bc8a691cf1dba54fc1d28f2b1cde081406996751d65034e74a812500323c34012836902761e1c3b9839902f6050443c88991906034a012ce95024a0064786817b004a050443c88990c463acc0a380d39df204140694147803204ec6418e95024a3c340bd8025028221fc471887d114e047c31783c9078a0ee47a296a30eb21a346424127812a040405840259d2a0064786811f02f604ec01c877b0f0a1e1c3c0862d0c5e18cc318877306e20dbc7648f1d0086320c1299507004a09541ce82e31df202347a282c11dba3844080804d2a8a218c42c94311a963ceca8a9310823f18b4317827705160a1c7a28ef90eae12fc358411785820d3200ac89b11be2264451887902f600e41418371028e05041e483c30012005409481270f6e1e4c42c823b047e2174378893f08b1032e2c3954c8033045c08f8eb300323a541838e11036604940658879028205f430f8f3e822f006495d8e95060e38440d9811706963be208bc101022e55121a5c11f1d660da40c99324823f3a541838e110196006495d8ba50582045c77c829b023e1d641aa43079d2a04941a580cb003221e41cd8eb329fe05e40a0836929de3b2423f830705020a1477c93291e8911fe065862f0c621264034847f0fee3d146a584a11cde1fe479d8889092221bc28585272b3e38d223fc119007e3cfcb5286a9093e3d140c48f3b053e479a1a5c04d06950e6e065801910f2187c2798f3e860f032c74a8125003221e475994ff02f205041b494ef1d920dd478e83071df21d644ab434bad3e3b72183c0391d6605e4082885911363a54a7f80d39e82076c10940cb8032228c09d80390f0a1e1c31986311e7a032cb4f8edd009a035c0698ef904f60c1c759817906963cac1cd82f705fe38d4028847f007e043404f8033145603aa23fc3072d3e3b740698ef904f6013406580391c22045c95b439b9e7a391406592c0869709ec02682fd1c8a4b02183c0d31df25a7c76e83071e560bf436a86dd06462c6419fc1b71d290c1e183833f022a0734708433f83265a7c76e80d31df209ec00c88a301ae0134065803904423a5410082031cde38d40b8937f223d0c1e0c980d31df20064451969f1dba035c95d83071c22045477c8edd1e7a) (q (ReplayFast.packedGroup 6 0x2e644ab8f28822f18cc00b862d05b60d2c04f8051007e493c090818f0a16149c1d180f502be076c08b415f860e000c3bd86d50dba1e1c3178e831d02397474b8ef5044612dc32e8909105e0fdc7488cd911660c342148dcc822f18cc00b862d05b60d2c04f8051007e493c090818f0a16149c1d187870ee61dec3c2876f060e019c07a800308a61b5436e862f08aa12dc41783f7022e0c3407582f702be59dc31b969b1dea3b1c32e890919b222cc213826482bf149c028803f013e493c3bd87850c5a2f7c3038bd90b66057c2a792ab06824ef225bc205062a03aa22ac0030c5a18bc7318df10c6e17746ed411781d218cc00b862d05b60d2c04f8051007e493c090818f0a16149c1d187870ee61dec3c2876f060e083c03286d50dba20bc10483f7061a035c22a8e511dbe3b2c0d58759022e229c43e814120120dd478789571e3d045e00181170b2d1156028803f013e493c0908017060e18cc31682db00b6019403480030886115472381ab0eb212dc43b890108f2165430e8ee2896f0c1c319862d05b63b04028803f013e493c090814120120dd476b89571db1115600184430c5e197477a8cd9120606847638429084e30720d0c003007a18b431782230c6e211c0d08dda87471e1c3b9877b0f0a1dbc00b830700b603d4001803d0dba18b43178ee51da23a7473b8f4d1ec2088c1d184430c6e197477a8be71bb6240c102884707ee0684678434b897e0d2a1d1c1d303b203ac18a8f34831f063c0ea81e11d39063e00b809f00a200fc9278121060e019403480f50006063c077850b0a4e0e8c7728edf0886167c1cdc39b02b10e8e3c2878702a604e4090801700ca03d41d1950d02ae0cfc1d2845505363c5c2cf8f0e874701a44448883120e225c1d181b104290e8e0018e9d2b963a5a0c7c633002e18b416d809f00a200fc92787850f0e054c09c830700ce0bdc18a818f111612ec4598e831d0212dc1c5418f8242005c183805100ca03d4a8681570b1e00641d183ab074a3cb47848ef30536063c9558f308747048476d8edf07463bcc76b8ee30536115225dc1b11106225c10a44b78c6618b416d803f00ce03d41d583a51d8e3c24111829b2652063c130808f1e7212c432e8f2c873722244838478802f04141cd866309c2041c77e8017097612da270c1b11d0912ee0f08f02896f005c028803f013e493c0908f03042a225c441950d0b1e167c00c8efa802f014401f809f249e14dc7428f030356076c00b944110f2226410a401780a200fc04f924f0a6e162c001c00311f6005a250c62d0c663c1416d92dc802f000ca8d8016893f2e5c5b985f1170912665b892b1172111a6316862f0d1a1a145714017802e083c31240d780a6035a22cc4a90a8a4ab42e2439b820a03fc70343898b36216a180cf5909d6386a17cc1072aad04c636a86db0a5e23fa012cf5f2ab23d4a00bc00306020be401288fb2d4e043c11081310ef61b6c3c2862f03a617ac0ff85b727ae188c9f486cf0ee6205c00b833f0ef61e142db847f07123c8c7ad81bd05e90e2622c92cd1ce5005e19f877b0f0a16dc74d8e971cba3a7474c847f02ee194400b85c882635a9c087877b0daa1b6c31686cf0c6208841018623105e0e24098967b0d1e597a1c4c6dd0f0e043cb53822104060fdc3108051008a1dec3b987fb107a10641e58389011e0e6cb3041318db618b4367863110862e4c4a8965e804b000c012830105f204c4a9b8e1d0daa18b431186211c7238ec71e941f0b0e249c71b966518fd04c671f88fb1c7612b423481311c610f1e09581eb0ca104c61e388fb1c7606343bd86db0f0a18b43678631136211b4493814b1d8a04c425b8e37004e048470f85b91c4214142cd91d303d62e4c328847fac522dfa234c18d11f61b6c3c2862d0c620f1c11086230bd65a34100846d124e38e4b298e3d1c4238dc19f85dd0a1e36521e3c62d0c62021c1e3445982561942180c0032a360c021e4c5dd1d750a7e14f9212878f11a436d86cf023a52e21cdc6330c62014404f839a878b149c455439b80661e143c381ff0271051e1639498804b000c31780250a1622ac4d884b7028d0e467ac85111ea50906213830c804b009412080032a36000c1c882f985f2000a1c8c0c90daa1b6c1e285331ea618b431783908483009406480030daa1b6c316862f08e2090417c951b0a663d641c8cb6316c219fc3408b6510822d9a1a5c62d0c5e1d5c9444241804a1b6c23886d5019214ec2998b3880e30454120402580061b6c3c280251cfa0d2c1cd8eb70bd601c426f83c71d6a0e4475d43c781920f12038c39b1d6e032436a86db0c5a18c42348087095e031c2998eb5172601c21a5ce7d037637fa012c003004a0d2a1e2c6d50db618bc1e240718a2201c2012c0c900061b5436d862f073600941e2c535115501c60388d670bf2358a038c5f70c02368a012c00307360f141e3807111f611641e484df00490f263c2877b0b661e1c3b9876f0db61b54064853308fe3d1c7a483c912b611ea23fc3911eaa16542ee8d94872307c41c844598f0a1dec2d987870ee61dbc36d86d5019214cc74d8e970b2a04f66ca85f31b1901c600183c707360f1408a80490c5a18c422c84b9032a11a426f847f1d2e3a6472080fd093a073c2a28e8d122e244c48d88a510d201c43f18ff880e300e4048801123a6) (ReplayFast.packedGroup 6 0x1b6c3c286dd0f0e080c79783f71d3217ac1d58c8f165a067465d406980d2034a048c01701ee040c00880690006114c36d86cf0032140c75b8e731c723d547ab809101a7034c74c40919eaa39cc7ab85990006080c7978e990b0a0f1a00bc0110006114c3bd86db0f0a1b3c6ff8dfb002e384c70c80910a06385407e81091bee381c06b83070406380c70783ab0c42385c2db859909ca32aa048c61f0121035e00b8e13002237fc03486210006114c36d86cf013a140c70c8dfb0ef61e1470b85b71bfa034e2cc80030c5a04ac0f6865117b2116c5e54091aa12006200bcdfb01a6000c2218dfb002e38546fe812b1c32143c0f6818e802f00446ff84710ef61e143c387731bfa38642de876f0006187c2ee8e170b0a36ba008c069000603fc07c8017002254d46fb834b060e386c701809d1c26110c32e80911bf637f409581d501ae11f4a1e950c81af027470980d38b3e3862048c01101fe005c07c8df7060e380ca9a834b1c360274709865d00a2000c3bd87850dba1e1c316862f1bfa0244020818501a638341fa8cd907ba383c1028bdd0b66386495581db052a2f9c31b8e0081a7004407f801701f237dc1838e032a6a0d2c70d809d1c261974001862d0c5e598c70086371a85024607f80111bfa005c07c8df7060e380ca9a834b1c360274709865d01ea000c3bd86d50dba1e1c316862f01a6598c7008637012212dc70783f719b220bc1208cc48123004407f801701f237dc1838e031c02088c00195350696386c6fc812503560274709865d0886016c034803d004e024406b8e0f03b2006c425890b11263bd423e81a50c0a386206bc0030696386c70086371bf21e1c3168773040a4cac70c8e0b0732076c1b88ba881a737f46fc81ab060e380c1a58e1b0dba1e1c3b98e0d07ea034c01380d71c1e08149958e1919060e5472581db1605035e31783dd03b23364582865d01ca045c70940d3860e380c1a58e1b00a218bc25b8e0f07ba07644db8cd9160a493c32e81630032384a008c017020e03d43168633007e0b6c00882f90d1e3b3404f8f211d32034c06b84b71ca63cbc1ba81d92119034e08380111ce6005c00186330c5a0b6c76681210c6e3d6417c83071dc2014401f809f249e1a3c79080f50f0a1b743c38e9907ea04e40d7813101a63cba098c29d007e1dec3c2862f0c620c54098960123ce06442db4121820e18cc00b862d05b6004476682f9060e3b841118051007e027c92781210d1e3c8403281591e5e057c45088a710fa068473980d72a72394c1ba81408343019403380f5075651420afc22300ce08f416094c282b3005c0af829b020e18cc31682db00223b3417c83071dc2088c028803f013e493c090806500ce03d43c28787062a12dc9e680eb026239cc09c82c103a6484c11e8f57096622847aa88830b3205620afc011020e005c17c83071dc21a3c79086330c5a0b6c766806500ce1e1c31787731e220e541b68c7d2ada228c46e83c32a7e09747978315182d004600b83b901f200440d0815f1c6e000c00b834b1c7e18cc31682db1c4e18dc03480671c52197411f82630d26253c3ac88a326c60b042cb4263853618cc31682db0f0e1dcc3e8875912ae4f9a11fce3b1c7e1dec316862f0ee61fec71687d31bc1068607c801102be38dc0018017069638fc319862d05b6389c31b803f01ea18bc25e81a11c3e0ee4714865d15c619ac71683a51989068625e81a1000603e4008815f1c6e110c00b834b1c7e18cc31682db1c4e18dc01f806901ea18bc029818b0cd6023c716828f1c5219746d3823f11fa117c26f85611072242471e830d0c2211f211fc22300d2019c45988a911ee098cab683bb0d250686008815f0daa1b6c29c418f80ca01a41cd415f81ea03e400b801100060d2c71f86330c5a0b6c7138637003212c408b8e3d00ae000c31685ed02be59e47108e3b0bba16146db415f9c7a00fc107877b0f0a18b470f85b703c219ac71683b91c520e941038bae813b149c08b409b8f7a0d741f4401180a200fc04f924f002e0c1c1a586330c5a0b6c02d80f50ef61e1c317818f01364a3c07782f7062a260c04e811702be00447268ec11d963b1c186865d19b2109c64f415f8242000c36d87850c5e39747318e651ce237c411184431b9a33642f581a11159045e317863105a90046001809d0c6e027c07a809b01de005c9478051007e493c183877b0f0a1e1c316862f0ee6035c0b1876f1c9a006418681170022395c723815f1ca1004604f928f0ef603d40778e4d061a1e1c3b987850ede000c31b81d300a200fc9278121060e18b4317801106ea1a3c7938ed91e3e057e6cb865d1bb5045e05f953880230194033862d028221dc43e888f114e55b411f8e831dca00446cb81a4813b005c04f80f5013603bc18a82f7031e014401f924f02420c1c1a586330c5a0b6c03280671cf63ba47508ed31e72035c72d81ab0eb2057c0a0887710fa21d4453838b1762118c16093628137063c028803f013e493c0908017060e0d2c319862d05b6016c032806900ce03d4001803d0ef61b54313850b0a4e0e8c08b8f531cf63ba47508ed31bea110c06b84b703b6088c72d882f1e7206ac186881b103a1d640af814110ee21f4480888f108a229c23c809d01364744ab6859d0c0e1b2c31d800f07be217a0afce5b0c6618b416d8ed306ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1437f870b00923f94a1d8d0f2136068484f811302610686a1d804d2116011c37f87050446428c385815b1f2205242738aba82b7051c02380491fca0134845943b11fe149c84f81a10e160b9c37f87052112088c851814902b62b92111c293096a19b435841a1809225447f2418f896212bc84f84e72135051e0248fe5009a422c18980470da6051c8e7818f03420bac086809f235506860c7804705d23e44384870b0582013484580491fca0c4c84782f7000e017ca4c8aa30c0229b20c7c04d2116051c8e7908900923f94189908f031e0b1c4a88f90831f063c0a380491fca0134845831b008e1b34a1d89f513f206844ff882f0f8a1f344fd92110d0a428a0d0c04d009e23020c7c04d2116051c8e7908900923f94189908f05ee011c368800b000e016c02f8e791cee1ce447786fd0df64ef47c882c7067627f446488c7114a4aec11d80b106d2102c20f9096828f013484580491fca0c4c84780470da250ec73c8e770cda428c0a388ef0dfa1be444693bd21123e4416389f302b718dc0acd09b02af12bc6874147a8760134845866d214601247f28313211e0bdc02386d30d9a001c02f8e791cee2a4c39d909f022612c4293856109f61c2c38186231f2222348429089038e051a023c0491fca0134845943b1cf239dc02380870222044c84f8157062e0c6c18e80dd01c2426437095832602428c3ad88f50292328457e842f13b9055e0248fe5008e044c84f810d1f2204448478085009a422ca1d826d04e60dcc116866f0cda422417790a30eb60b1c0a489f8808f01247f2804d211650ec73c8e77008e055cac7822d02b209b202cc059001a002c004800700b60dd40e58849293505260a4873b211d0566a1d804d2116056433690a31cf201247f2804702ae14b4293909f051e423c3ad873b15250566a1d804d2116011c73c80491fca055c73b939f2b1d055e077802b00520294053920f29aa1242023c0491fca0134845943b008e39e473b831706260c6c18e82bb2b1e423c84c86e101da130cac1844d2146055c0ac875b0a7612c445a848f0ce209a413588f502b6269c30e93dc82b750ec0ad8a391346109c245815f14b5056e0248047009e146c38f89111336207cafa87bd1342292c04785d327b90566a1d844d0986011c4d28ac502b2056c8c8826b11ea291c0198afd084e29940afc367261d056e024804d009e1214aba8af715fa1c6c2904159934a11340239301091e19c4134826b011e4f740ca820882af01247f2804d211650ec006805d1cf239dc39c873b213e12c4293856109be18748508157062e0c74370920509e2163c84d85850651055e293812101de19bc26880a50dc1052639c804d211601247f28313051e4fda09cc4b10263149c2b04121822612c429395710921035e189958f1ba619bc29140cf9b4a502c80440bf85fe0ce204bc527078a1b1c47840918f521fac1e84069a7921ea4ae04067900a202c20c406586e2419200dc7c11645005e008801b1cc2005c00184530db61b3c3118e7301fa387c27f95cc8037006c311801b002e000c22986db0f0a1b3c27f93c5172617ac5b7401b802e00443c286dd0f0e18b431980911cfa04ac00d8eb701fa04247128ea7013e0c1c034895105b61a3c09c82c107ea035ca7e8ead2cfe0d9462584051639006e0088e7d02560244406801701ea1b6c3c287870036008c01381390182474c2f580971d4e03ec71280cf017e12fc14f806505ee153c47f40658022005c0488e7d0256006c3c28787027203d401391d30db617ac40680971d4e03ec71280cf1d4602fc4d48ea50446027475a82c100ca019c7558365125a514445988a111162ec430c83692a5902fe008800308a6544c05f40cf813a0b8c75681bd1d6a1dec3c28ebb0b7a167c17a40bf80221e1436d85eb1cfa18b405f85ff0bf236da05fc62d07922e0a04bc7850db6009c2f58e7d0006114c316863305b60d2c05f95131d5a06f424c401b802239f400b803f01ea000c229862d0c6601a4712855101f6025c75382db06963a8ca8983b90036015c00c84b12a12081c3358365175d006e00180111d6a110c75f805b00ce00f475296a90446006c423890b115a3bd406782608123005c008806500ce03d400184530c5a1b3c31987731cfa04ac048812100d238942a880fb1d4e0b6c1a58ea32a2604c45c988170eb2255c1a6835505ee0a3c752836502ae22c41c541319cfa1544316820717d1048600b80f50db61e1401391d3172617acb074091802239f409580170f0a1b743c3862d0c663adc07e81091c4a3a9c04f830700d2254416d868f02720b045c983f50122035e0088ea3060e3a9411180f50f0e1dcc1b4839502922ec414d88a103423abc18a8353087620d4a944091a9fa0d94b3f8c4e80d300fc319863102b5005e00b810101ee040c008800308a61b6c367862f00d2035c048861f003239847128ea71d6a3aec1a583070b3e13b4b5485071af1024608180110121035e048877b0f0a187c712809d0b7902463108eb680d31dec3c285b7002e040407b8003012201a40908131067e035a098c0030c5e38ec77f834b060e0cfc9f284ed1af10486001845301a71b6c367850680d3024400b810101ee040c008800308a61b6c36785031d6e39cc7a38e391dfa3d54183859b01a601a47ab40d789da16146b440d39dc2) (ReplayFast.packedGroup 6 0xb6a01ac159006a054c11f81a125c20abc120822314662a445298aa126e648e4191803f00864b7c2fd83f9297629aa11fc24105ea08fc550432b8f7a35ca17ac9e902a600d414d8a5305ea10044dd42f5806a054c519829b14a60d74111842704820c8c4f493450aea1c4c38f8a7f05ea2a4434f8a7086471e743cc8a8902b62a8217ac2230e321c4c01a883b15e90a7602180450e06196211dc7130e7d054e12080350086011450e8153053a2a240ad87a30cb21c0c11d8aa0853b0a740ac8aa0853b27a411c86290482088c20492f1131e26344c3894511a2468451987a10ffe1ef41ab885d0b060df20acc83d0069054e01a8223007e007c02182af25c22a440ac8a8902a629ac385920905de0fe4196829d107a2a8214ec6e50e2600fc02292f1131e098e4aa91550e81056602180450539054e12085fd137500d6111815915321e3c131803502a628f41568a5d05ea288c8d3840904720eec1ab95d882a700d40ac826304462a640a98323145a4f7c4c7898d128a250c2fd8a3706565824522432b808a17c4b188a3e8647054c01a826302b22a6415c82f51432469c4c785fb128a28dcabd93a714861a343178731148a47b42f88a3e82a7088c0ac8a99055a054c17a85ff136d054e0ac8a9904461ec401a86290ffe098c0a98a1c84c301f403f83d682a7469c20483bb06ae562a01ac2630446056454c878f0f621ffc03e804500fe0cac4c68943006a0f540a98acd148228941dd840906961f620a9c0350656261c8cb898d12862354191822302b22a643c78043008a0cec32b86550ee21dd436686f90e06054c50e832b131a250c111815915321e3c3d8834f04c21f621a7c15904c6102403f807d006a0f54195898d04462a643c787b10ffe01141a585fb146d0d2e46883bb06ae15fc1bd85891e15054e3d88a3d15a2288c56a867507760d5cae382590fb20ec42df81530b3216dc564433b865626344a1815915321e3c11187b10cfa1f5c1308a1d006b0cac4c68943131e25540ac82630dea088c54c878f0f62010c022807f01020da43d482f5067650fc32b86f90e0619f435a87d70faa0ed42df96390f1200d452e8a6314ae1704389873d14be14f4a528a58806b060c01a82ad147a268452285c30e261cfc19b91f286772b3452088e914c10cae0ac82630dea2a643c7833a8647056413186f504462a643c787b10ffe0104021862b0656266c4cc89971296250c42791a710220fe45448323130a1f5c3ea83b507262864511839f292d0cae0ac82630dea2a643c7832b067720441fc927902b22a643c782630dea204403e807b00fe02044d6432b8446056454c82630f621ffc4c6832b06462a22195c98d1286263c4a5822302b22a64931878f0f621f5c4c283a114650c8e3158043008a19f434286550cae1be43d48a4515aa289c204964685e71be432a426393d24b8454882af0446056454c878f007e010c02287130dce098c17782f3065a0fe496f898f12aa1cfc33e868d0caa2a22131c24102b21c2c11dc5fb14d50566550815900fa01ec03f808114ee29ac11d8a850be626ea11dc707007e0114267850682b308ec0ad8a891532090422d807f00fa0f5c03d8263146623a40ac82c106aa0c8c1dd8a1d05ea294a191c03f008601148878fbf058e44e20acc22308b600fc02188e902b21c4ca0689e9065a0abc38482ee82b3298c0ac89f684c74b844f4824106460bd4131432388b601fc03e83d7143a010c0228239221e09861dd8a3284772b6c57f879304461ec43ff807d008200fc022807f149a098417a8a2907aa08ec1918fbf1eea38242c1858929610c8e56d8aff04c20bd411d807f00fa0f545148041008a13b44e2905885f30eec1ab837885eb0d7c9a142e78d0a2b8216dc629258d0b56164910a859b07c40f490848577400c0f68fdc853f42ac7fe90828447088c41b8aa8853b1e8c9b2429b882246ca14ac17f20b9088e1118a9884cb11dc916422384460904131ca5311d228ca130ca4d11d2299a120c07d00f601fc0408a76844701f403d807f010229dc111823f8bfe26ea111c2230e6a10cc15c807d00f601fc040927111ea472c1918aa100f601fc418841306a905662098158847b1bb437a89f08477293451483bb15fd088e52788d31601068620791b2831f18a44ac88b70599056e3d3927a82b30abc38482f28293015402886df0dae0caa0a3c14713ae18444e941478c2a185c55f41318262183c30b8ac08263274c30589da817302e428894b2808f0134024943b21163f94023814702b63e4409881590dfa1c0c44682232112428c0c7908f058e27e44f981490c6e427c27b909a831f0444ad04159808e50ec0c786f902b2068484f804d211604c4023818f0df22234844815b1f22139c4f78ab5058e18dc847874d21450686026908b0262011c0c786f9111a42240ad8f91287612c43a8874b1a1e423c851909b058e18dc4f9418f80923f94a1d818f213e04e60898138831f063c85181490341063e0c7813102b63e440a3804700923f94026908b0526190c322909b2112139c4f782c7211e04441a741a18262056c7c889f9157602bc4e1418f8262056c7c8804d211650ec44682232112428c0a48ae5157618dc0c78d0f213504c60ad8f91008e0134845943b0e161bfc3828223214604c4258818f213e052455d4131808e)) (q (ReplayFast.packedGroup 6 0x1b945ea43c78e2657c21e1c78300d1011629e80448773202c9ad43b18dae48ca1d5c79b2c9d0c2e3c8830a828305c40a04035896600d202cc2cb00b10e9621a84fc87471c4c61e43a181ee151a1cfc7a926d90c863d48320872b1ea41ca43978f520e5a1cdc7a90f59011e025804687331ea4996438b900651321bec6eb240d0dee3ca920086f31f3ca54436d8f424eda1b2c79112f50d3e3ca948a86771e549d1432b8f225062191c7b124910c2e3d8926c85f701548ce42ed9b16000a167cfb9258a06a20a0c1230281084e109840d08162fc214ec413044d098e208822684c34274288909e8493153c96885310bbe50da11ec7a90731088e0d59008824f0b240dc8126842f17740dd84eb16a1084e6068b1e8353079410941a1854a0cbc4b688b9059d063e04380850d690566074873708624cba055c01f0e6e1f3c246867b23de58ec1359265261a058c2de40818f1e1e6c4c4407f8c22185c5eb4069832201a203ec611246101ee5dd8bc30e2a2ed4262853d0dd202045e487ff0c221d949268bc1133624444aa80ab0f8e01ec3988ba300fe0bec9a5807d177d02ae5e18bb50dd214f438a8bc9249a266c4aa890d098a2f144218bd5177e1c043d384ef044e02ac2098ba1015e2c1a055cbb32b122eb2040c833178e1804583407f97462ecc154880317862ed437484c50e2a2f2421f8611249a10a44cd8f330d9501f6374853d098a1e8c38a883717921ffc3088765249a2f044cd89970f8e01ec486891112aa213c36686d908e60bec277832d065e1b2c0558ba10ebe0bc420983f925be2f1a03dc71512aa244429e8216808b131438a8518808706b40d48ba48083123c12484930cca14d201fc01f00a64b3a01ac5ab282a00bc249401f844600fc01a8a0d14a60104130804502b200d400f807f04da01ec1768aa9141a28cc1ae842300860ed446b8a8b0fea510a021c07b006a283401f804194660cac022804100860e4c1fc89610d8901ee1118a52808b088c022803f14c21ea414e92f30655011601f804500f623cc544407b807e010c022807b287e2a2203dc9e9047a0cac20182630656100c0d08035003e01fc136832312c601ec03e84230d8a4a644c888110f1e0c2c574407d94821be4522407b807e1ea40ac807d00f601fc04087390e2e0cbc39f834f0cfa2bc45749443031d0c8e19588e7109e1b14408878f1491098e01f82230f52010c0228a890cae1be434d8263152108f6195803f00860114371943f04790c2e0218045007e1ea432b867d287e1be419587630f1e15ac6aa88eb0d36252c52292f715e9088e0ac822315510bb61858a90844700fc1af88372685056e36f8502807f0564554803f106e2a6201fc32b006a2834111815b05da0cb419786e7143a1e5401f804313d20bac19183f90e0a2044544898d0d1a250c3f68a3282b7088c50e815b006a2a845068a5314661b9c21191f685e7404417f91248447088c54842ed84462a4441b832b143a00d454c8a0d0dce1e6c01a801f00fe1c5c1368a3307761edca109203151619f4a21426f8f2a5082111ca1d02b22aa403f807d06160f6401a807b003e020419587fd0f36283454c82ed0cfa0bcc544822314ee09bc5458a330f660104022835707762c8c12e91270b06412a179ca9905da19f403f80810c6a1acc1798a530eaa1d2419189e92d021752191c03f00864bba179c7cb06750bb61798a8906ca00d400f807f05da0c8c54542ed806a283400f807f0cb609bc1764365806a283400f807f0f9609bc54582ed94660eec176433b8dda00d4506872723ed0bce021804505e50cae0ad8aa0864709b44a4430b82b220d455442ed84ba43fa173c56505b5098e01a8a0d13d20cbc13142a3837e06ac7cb429b8dca1c8a131c035141a2a2c5298a3305520c2a0c7c18f05cd0196032915f06ea41820c7c68d0d022bd20adc15910662aa20acc1a1064606840ac832b04c62a4401a807b00fe0d4c39088190ffe00fc02182a313d20a94197815b0536294c519843b268a3eec883415b82b62a2401a807b00fe0d4c0218a1d0472063c88284071375063e1fc8815031d0a8e0d08159065600d403d807f06a61c8401f80430e12519c17682ef07f2294c15187f11465098e54c87b10676266c4aa803500f601fc0ac83530656056c0d0872100862a4454486e50d1a1cfc19789e904c6519c1768a1d14a60fe41a5433b867606821a7c043008a4ffc32b86e325a905660ac883f15410d2e1ac93f8831f056c1608035007e010c022967d143a2a243788239031e3ec488484c309c64b92195c1591541098e01a807b00fe10541a9946680cb0db4032415986960de40ac834f06ca0cac97a832f04c628b2195c365069e0d2c1bc80350656281a1b2c03506ca28542ff89aa86cb0d3c0ac86e706ca28b417a840513650d961a5837902b21c4c01f8043085a098c3f2832d07f20bac4f4434f8696056439c834f06ca27a21bcc78d0f321e5c14e8acc86cb05640d0832f1466098e1a581590dce1c4c01f804524d2098c4cd434f806a01ec01f804300fe1c2c159835305dd0d2e9758ab10bfe270217ac42905e90cae1958a02867749a45194323885a28ca17ac2a90d850906201875c82b3056412042238df2088a11fc429273905660ac8a908447010c0229234834300d450641598bf64bb4535415386ae) (ReplayFast.packedGroup 6 0x221443f81cf03a23dc2442c1c90386071c7bb487f9f56073481d48758d1a1a146c047eb8e7221d23f2d33f0fd505ce0b987e490eb321c5c7487385a64daa3adc1ab0eb521b60c5875c8c3742c487c90050c3643f2434c82d100e081c21b80ef056a4c6242fc8f50e6a512242ece3f1ec23a8430d8f588fd7201ca21892f0fd6483a42ac70b0a0921360ee807a90932124602476b8dca1e444b5876a909710ac969484997e656245fa47ad8f5a3012423c7131b51029601480a529e5211636894d88cff336433f8cd6907744f485d861b200d20d60bc817f20b520c6807915a8eb71d6c9109440904b05ecaa6481d9bce37ac6f1481b8f364b7a3f2c7e5204205d481c47c5903637146a3401389da004a14fc2bb0de109c613881d503b6428a138d07d03c243620eec2cd04e2077439d87c483c7078c14f481b8d1a2e520eec1dd1fed0436086809f0eae4ff23e2c7c503aa076c84f4817821a027c9fe80ef0fc63932269c1e51fb5124e29884d309251f1686a81e120f11bc639c807a820b04143e2429f853e1bc47f381f520dd1e4e3c987c483bf07540ef81e1219d1fe684a81db20e505ce0bc81728fef201c41583eb0f151e4e0848792802711743fb803d10b2218c27695bd00264ce23fbc86328a91fc6141828b22191fae226848e852b19e414a42dd85ba543a3f2c17b02f205c483f46f990fa2194b0341e38de21be40f181df1fb5180e2ee86028fc7210c415820882e705fc0b9902284e30b3413847c5961e285c80547c1840e1d74105407b80f62eda1a4c6e70f1e0d222dec5bd17ed1eb61978c308f3f284419789ec8f3b1cc4a6e479381f63ffa3c6c6b52ca2023a3c1c057095e023a3c0c12b03da322a3b2c02702d11d764038169105651b23adc17904211d5e72680ee8713012c1c441dd83ca07748514751951e1a1454e474b831605a2124c4eb04911cfe2e18c348a071b3c36d85028e4f1c9c39f828904f644a239fc727223a09fc89f472784fa0a2c143912286231d5418893b28e47474c38180a08e370c4c147826c8a6f1eec29b43d586ce0f5212ec3bb04ba0eb237dc62b0d0a0d3a37cd077215607747f846f18de207bc0ec81eb1fb91bc614f81d703aa3f8a166c2bb059a07540ed8fe48dbb2cd4583819f167d0aee36e82cd05751b767f3906f03ee42ba363c203278102c6afc80b08d8b1ab425a88ab26911b0e5a388e916750ee66ee83b88d73337c4b38ca48d67126492346b1a9561ccc3bd925e8d530abc352c62d0e0a1b8234fd29b1675090615382408d271ea4ace468b8dea24821b7d38524d105160ba812306de0512000c4e50946040c2a28917122a23e495d80012b7919e60be8181030640e2299c6db0daa14ca325cbbb1792181c5de438d8c960e345e8466b83024b0a332c7a926c1198e65083bb1aa90b360eb82cc84e33fac85281dd20e108be11782708cbb108c5994655a19240d41b890b28ca31ef43dc87bb1979146e964851a8c8b12a42e5464389d645b231ec63d1efa06dc7d2463d8376073481a463b80aa0a4c0474635854e579a16ac5570aa6023a165cfc505aa0b141658fbc85ab0b547d94627962a183c30b8b5e8c3f181c3058b5c8c3310b458c45dfa2ea0f7486943b78da61b341db43ad8f7a0eb22ebd07b03ba3fd218cc319260a1b8210cc7a906be104410c45d58f360ffcb0d434b87fa0d2a2e9c4db006509461b0825089b303cc0788029010a09b21f2c2a908520f9200fc4d9003d0f3e04183ce8ba31e4449e89430c7e1f5c11983b5072917268318371222515d615288bc87bf497413643c78f420d642ba4365a9ba2bea161c7190e26311208dc11b05b25272006c00d0016002400381bf07be526a037c0a100dd03de07b95448493040cb03407d8d1a1b943c88629141e282c1248715106630d43ff87b100fa30b426496130c16266c91893ed128a255436581830c7a18fc640823b094a0a041618541263d01f66148833186a0924a3a8c250cf230ac2e0807c849309244198c348493309c2e48c2d0d1a30a41e38c2b049217bc61242498f6218d4861854f0492114c49383650a6216fcaa981ff0b6917263d885ed185230ac2e083652bbe114c8618c248b87539c35c8c188b7b34041978c248b734a641c5455d8e0a15722cfc42927751676af98996866706749ae4249a186249c12443318e2e263c4c689552702250c39e833106661f5c3ea84a9030655f22cbc833178d160e19794068b031a9446c457f8afe29d42ff89b88aff2a7c41e8a968ad7087410f808e8aa32c84928924c8a6f18540aa92670a6d152e90e93ca8753247c2b283a92a4d151e49d88ce87530ea42d24455885a115229bc615238904a609485810285148e1398275011a00c4248401f803e54aa290c01f2551146e00f94a08917007c2454517803e495a28ac01f15a513f600f94b6871f007c1c744f9803e4f7227bc01f261913c600f914289c7007c2eb44e1803e4a7225ec01f24fd12ee00f9194896f007c9324499803e495223ec01f232511e600f91f488c7007c8f34033803e00ca047c01f011d0e260bb838888bf17d459f445584ba11521a7c7ed069e25e222ac90f24a255da20ac7850efa1e0c3ba95ce87d3209496f43df807221221bec4a90a950c1e38b837c808703fc02140d7860e035a05fc0fb017d0f563c493568793))) (q (q (ReplayFast.packedGroup 6 0x1b943758c00821b043412b41dd836e07721b0cd891b090d5620d841905c608f2188c2711b2617cc6d1427196b62da42f88b5e80f709c403d43018582105a178c53d16710bbe2008405180d0b960e7808d036e42a2151c47f16d908b6116826c84a31c2c16b86e0848b0a8c97341e3838606c40e38f6e83bb07340e78f9a832f1c2c1784105820a1e4a099c58b09ca2d3a085c6a3011d0316a92841a811b070c0e481b1205d000641980012906583a020c9510e6614d497c84d701890006000861d0c4220dc169808d00d601040c8808f0982042c39c8355256a20cc0a58027026603b42f381dd0489042e0208191106e01ac41986210e72052c76287e3004e0e5a020c0010082065c4a8810b00834de40204197906e01ac31080010216474c01383928217187441b808d05a601ac020818b011e12e428488330c4200041b08197083621fa020c001106e01ac39c808d06aa18841cd804110521f2c415830103c60c42020c39b000220dc0358739106618842df8041102e03c407692750e6a00ac20d882f2baa21fc18d867b04a1010641b806b011a000440387390216130417286b713261cb40208723018d0106000861d1066042c260957f0e7220dc172808d1326010431080f307bd010639688f5083e106c17783210cf60ec4227804087bf21fc34f42ef883e106c1af843306e608f2085c39b000220dc0358739011a0d54310861d03ba1bc417791d300565754497810a85df20dca1b850911e219cc085c2ef16222c345858b0902162c4a1cdc83700d620cc310861d00021ce43f18197040e0e5c20d881710fe0d8428484b90345056e369815a872f1d5c10341a38a1200ac26881a28153134405443938e96081a1c0c1c9114107460de81d11f2908be8e7822f04790c0607880a501d90a8e45182a3035a3dca128cb49168e2ce459e83df1685065e21a927504160824077818b0ec9059e36786db09fd04361cb8251072502f658b832f16310196b198d2480030004a5a82e080030e0441b861d00ca0644a6d80012b9a14c203dd08721fa07b48584001903220dc31087390c3a0e0403281910bb2130499f80bd0f8a0c04415810d0c3620cc2df844b00f611241198197070220ac08681910bb24cfc3e288330736130431082d30002201c0b383950f0e145c3ae87c104e209120b3c1910bb21304046854b02ce18cc12986828603114415ad4c7041102f646c93c880cb019441b861d00d60e04ae68733017909165dc8bc70be22ef20b3cc6118ae0914632406580ca20b441b88330c421ce4046806b0702000440380c10d3e00ac15a80a32baa1a949d48889125e1f12032c837032e019203dc7b50f6634b2032c739106e23d41808833070200042df807b021a1dfc3d78829072e059c3e2844b089201946308c57048b316c0858c5880f720dc39c862100d601ec1c04167900e20bc3b8824529bd01ee10580c100f6009c0b381e288a34ad403d93fd03c50916237824522890e0630e883307021c2cab9960e87bf1e3c8a34381800220dc41983810322176499f83de889732e46ad44498ed63524b0a8d1c87bf06442ec84c10c424f2446c87c511161a7a1c0c621000221fc1b0c8330d3d00c62fd8b488003206439c80310c6218bc31686db0ef657fc18080010c3a20dcb0287c5021a2172180c7f305c90006018862d0c5e000430e8621106e02343e293eb1ec23afc70d83011d423c640bf8380800300c431786312bfe000c316861d0c4220dc3e28e5b1ec23afc70d8f5929ea3d4c287800086232c1c177cbb90bfe165a170c8332c1d091625c8456811b023412242d380f201d42ec429f86c208f2018c833006203cea5a960e806300c441b806b1066030405182e080d7021c04185d8806320dc419861d0e7200c4035839b0e0a1ea43b894450a12193c177829f272a1062035c83300621dd41694031906e20cc30e873900621dfc41587cb05ca03cca2288550a120fdc26684b900d611ac126841885cb130435a824581121762079c03110661df41694031906e188430e873900621c2ca22943710aa515c284882f099a12e4436846b0bb20224041886925fe03cc35a941107620c4417740f3906e188430e87390fca48bc0ee8bc517822ee45db810b177500c641980310dae0b82018c807106e20cc39c882f048a21b420c80f30982176404493a90d6a516c4798449006224e43d240f3906603cc121d48316dd03ce4198419100e01a4079824305c220cc42283412d4208f43c482d38bce2dba121c83710661ce414f84da832f065c9df96a081e720cc20c880705a60b6443980f30d26090c94b845109ba15dc2e940f3900e21cc172882f1066188420c869304861374079852100e621a2122c82f10da20dc419861d100e1ce415993950b761fdc45284c108961764044808327521ad43829365048a1a941ef91e1076253445b748a58e7220dc14f8833100e136c43980f309aa2dba26dc84505c317a45b7429fa85e4ecc2ec40f38c421874403873905b221cc26e84db01e60a7a0eec1dd05750b4617082d091470a8c81548a1838e06c47cd484d968e548458f47678996573205ec767018102ee1fe840b19bd02de05d80bd016d0a7e426829e9117222c0e381c91f8d222e7d781d121dd222644481c903864192444d0ef039e4102442c6d126f91b3636695b690ff) (ReplayFast.packedGroup 6 0x2fc38c87bb0f3a266c4cc894b116e184423b85f9121e32441d48ce8817f0ac466d82410562336438c87d10afe333c3088477249a154446089970cfa1a24343884f075602fc177867f11b2314205fd24d1332247c4cd8911009a184437387bb295a1d843cc85a10b4a4a140bb8497255e172c8ba85411252106c1cb851f119a0b0405f42b184820ac41d8854b8bf234ea1d8c4050f76211c37385f90a961844a5687990f2e21146dc8cb71b6e15449a2867d11b23042158d63f080a1eec42386e707621844a56924d1336252c3cc8c9714f6235c68f93450a42243c1588bfa8763101468487992c363252120c241076234cc341c5f90bfe36ba1d8cd351a660ec46778405197e1a0c6d843b1876217fc67343b18762101447187992c363262471ccb51b650ec61d88cd284830904ad48d5e8483090466f88e10d7a026e04d8d3e91c352d494d8d2491bb207c4cb92591a2a232c69f42418482236e2ff8cd08f3b23949268ce48483210c46e84050f76236c2fc879d1a761b9c38991e304821e643cb8c110d5636da46dc405084e32549268997109e236c3cc8c968f3b1014470961b0bfe1e5c1d88ad71b861484123c24727c50ec63e388b90f3a148413583b10bd123863dd88e1296a4e4a470c4050dce1c4c8f187990c0252d465446ab849a1aaa422c4050f7617e469d8d0d11ae1b9c389884491bb237420288d72c35237e0db906291bb101464a924d132e213c46b88db8bfe4b7c69048d78f32234e3cd8c58919f1e643cd8c709197181445048c78dce1e3c8d848bd8dd2566245cc4050dce0bd4a4043e78ada067430283e71141175e1fe85d6916f338c2f88ce4916317fc61c48458c2252b2324c345254a192447795cd239e2112457d4cb27ae187a456c98b128e160a454c9470e7918ce21486329147228c92148a7a4161e148d4446581fa119482243b989960ee2452c43118e9228e2108c7487cf0d643ca880307cd22860ce942291131eec97886ed131e2634a56894b12861a044448976911710a4adc83e4911316543ea47a38f8e1e8ca444647818e474c32384f50dfa028c27f487582be0532438c737282d21b613584b682b74f5c0ad47c38f860d744b845d78852175c4bf485d81d22172434c4132c79217639b82e5273117262e4915c8c67564c8d283e4850b1b5400c8538850318cc1429111050244fa267c8090da21b5c26794168fb742a40f690808f4b1e943ed90f090ab1f8c85581f920dd209614380fb1049214e25a95850c750a1614482848a07000c2298502905f1f146a28d4d1aa90afe6f682be83df07bc3f981eb1fc91aa635482af29e120a61439498834b001c00481a4902f43ec0ec918083df07bc3f947f7809e012480c47a58fb61e923f9d017219e07a484c47f1a30242840f590d68fcb05dc0be818320451f6e3ed81df20f6079c83b47e383da07cc841406d824a01b4a4947db83b2075484c47c1a2f2161c83143998d1a0e623dcc6a10f8e120c9a347af9f5606ec85446478232191c9a884fa8f4b42bc0f590848f27055c5a993d68e8f194440f43b18f8e0ec21cac7472985007e1ca93030f12007c2f5432584d60c923b8c7950ecb1ec49c387d68ebb52fc91f4757a79e31dc5f8474d87fa315a173ccf705ce33f23a5c427164d0f363cc94ac87970f341e5440384262d24603840718cd0bbe20182ef17ea103466f4403966a2c5c2018b488e7f3084a3c8c3281374ae404d8ca48e6b419c8b0837122291be637c8d548e4f3b146df472399b6067469d47059aaa32841dd8c628607586466a8c9b055a34f217ec70505fa0c0c7f447059fe20bfc85b44ed800613b42728e148df358dc690449b8006129c24d8f528de3336cac48ca08d6f32541dd8c568d4f014402b85308d4b10c41a6469f8ffe1ee4998929087970f2c04746838f32586a339ccdb085230ba2ebd1a50b3d0db61ab836c8b870c4c1a944d38f1e31ea166c5c32d1e1cfa15dc2cd0576175c0f084d2873b132c97f428b92a20832142c28505161c9c1ce91028aef132cb0243e98aee3af473f81f31d6106a607c81a8859f041c16742dd8e260fa205cc49d01710a560bc829481ff1d3416e400d81fe00322c1c6eb0b0501fe305807e817f09ec05f464f82e2517a319c2870fe10e3614c838c8c3f1ca497143c38efa0f0a125c6a7049513be37484ee8c371c5c9c045d38e021f6a2ddc7a710a500ee01d960c8173040c05c4597a08e0b1c7be45778aee076c0f38e928aef3cdc0ec8e9e84a3028412840d981f6036419cc871067112ce25984908abb520c97f85e88623040c37c425184a2474a138c2710622152e2ff85f91b1d145e4a0863e89bb2074300836089b7136c30f8b5f0c222df226dcb81171218145b5436190ea0d82266cdab099a182c3038d9a899b36843088dce897345fc8c1914e87370f7c1a1839b28d5115e7e084eb09da458a228c4511f9613947e7445189d613b48c2444ba1fa439439d90f686870d0c0d881c71f490d0e85781bb1f590d065a58b3f0c0e2cf2172c3430682023a0e4c2e5037a072485742e5a1da06c4866408d88960b9404681bd2051112e172808d2075112622490af036e40fa224c1b1038640d21efd4ed1d750e6e75e81b11d3d078e0f1839b1f2a0734814439b837606dc7b8424b849615721cbc7130ca20e4e4a6874084af)) (q (ReplayFast.packedGroup 6 0x3ee07d8569107a04f212fc3e31a0504f641f96371aa903ee1e3825f01f604f41358d190be634a2135c83d04d60aa62f9830284d7184468d88cb10a226744ae413d84be03ec41e813d0e9a0ac207dd285107a09ac07d84170eae574c113846d07521ec438982e71a320aa467c42e79006184492691731e4a266c4cc951f06b20b9c96d85fd17f503ee1fe94b503a603ec15542a9a8ea34aa07dc7b1055a1c24160871305ee200c308924d13362664486891112aa0aa41ac84cd0f4e324c37484c50a7a11cc277851d19020a2407d83390741133617383c919390ff61d48be5235e158c6328d231a62353c1ac87a10c2218ac34f426b907a09aa1f3c6f11aa90f96694819d0992182c3898d3117fa571c4cd899711ce0e2a1e9c611249a265c92c88a106050ac63898d13196206742b6860711ca265c92c88e70bc6315c364935e855331941568c4c85371ec43de8cc084d758bc689425f84d6097c41f8d21050b17cc69d426ba96a09ac12f883f185d09ae12f826b107e3562135c26b07fa20fc15887a918c509ae41e872108520aa44018805107e1afc6aa87b12b260d2c4cb85e70bd24a343ba877d0da2130c36b83d304d60a145bc95611a22592c1a194730c790a163d8834b0bfa31ba135cad718e61bbc2338dc284bf0e8c13583e504be30d41d1829a84bf097c14283f907fa18e43d48c68850b20f4142425f87ce17cc41e870704be0fe41fe86390f52317212fc4290552208449f897904be1ec4a71888b06962664a4a81b71a5231744af8d3687cf20f49898d1b07ce0fe41fe86390f5231621f3c19d111613348da43e584d60f942fe85f71a350f969e98cf6879b4f4c614426b84d60f1e41e9618864b341c2fe8d2684d70e8ca5a883d04d60c941d8cc250bfa30a2135c3f907fa09ac11387a918be316462a8c6528ea315a192c32516f217a426180bf0dd61ba45fb432588520aa419283a90f620d2c45e8c548753348c2fe8d02864b315c68583c71a110ade67a93ad17f10ac61fc84012c7a300a142cd5d1a2e34d46a08285033a13244658b79126224d42dc8c08853730b461382b118550a1669a8d4118d21ed41f3426b87f21004113963d17ee2fe46028bef0536300212fc4cd236e067469e422d9a2e302429e8574817f0aa421493fa8137097c66f809b106e0ec204dc25f017e08b404d806484630adc19240ff8e6e1f1ca6e83a8813703fc6af8d3f033a026a07fc3cd2bee015c07484d5050a1cdca0491a9250a14843c491bd28fa0adc1358231280603fc32043cda81251fc5b743a98e6e1ee41d4856a879750dc28493d725a108b611683b184be019215ac81d1bc908b605f825f076208b435e82b48763520c05f42b59892357c6238dd52486469415a86b90e7d0ad61f283cc84cf1cbc24186a129c908b611686bd1abe026e04d8d32845b1cbc3e394dd0762154c133856b0459099e39787c729ba099c290422d8762155c2a785530876155426a88090e5e1f1ca6e862f06a6082c29395cd271e53948a4867b06e608b4370870d05d610641e582b504790ec626a872f0f8e5374a68852f01ca120c23e82670ad61cbca6880df09aa1f1ca6e80e508fa099c271862484cf1f1c35182672b550ea613486a328050b9610e856b05ca09a4af743978c36266a12fc25f07620e5ca5a83a8872f0e5c1d8c0f3106e0ec430083e3a7aa33da12fc25f2d320f8a12fc25f11b5147ea5a857e84bf02fc1f1855504be51fc2d2425f9082168442094b50a3e097a2d2c8410b4317e4181457f8bfe157e3008cf68a3f101417a85ff0de633da286c6f319f10f8e1f195a888eb0624a3743e3ac7e02fc46d83e31172502423a95f700ae13543cc879b0f2e18048d492850a4231ac6b68789293e46f223ac8b928121014b0d860119250f8e1f186e7080a0bd4a4085f90c0250246bb43e387c6502423a43e3880a143461787231a7619cc1f183e48a1b101437382f50bf230b2157c0e910ba0abc2a988870a620964a6944758bf203563008cfa817f02fc41c80bf01aa11d46af8cdf1a7e34cc9538d15295e228223ac5f901aa210418140d581aa210403243cda6f6307a06ac8db01aa34d442082ab99320ab469840d5ad3252d442087bb080a0aac38f861108ea1bcc06a83cd1a4511d62ff8cf68557180467a427b995a364212fd62b186102fe05f825f106e01960328d5a84bf02fc13d8cd3269a20dc20282ab086e23d4696871104bd0aae41b84050555097e6968d0b1a6229f4540825e855734c464c9635055509ee13d88da875317e466a43978c023332198c55f1a7109ee05f88370df220dc13d839704f610141d888e907520cc21d8c5ff1a450e5e2028c95193e0e5c65143a99a3e348c1cbc78f0abe529c96f43318bfe342213dc4050f96393413d85ff0557348c4638c2884f723d421087cb1c9a1cb43738ca3146a306451887b50f1e0aa48fb92df189a0cc43d4867d0d1a4e8464e425f8c561ff4373878f0d0a1ecc96f8349131e26344a589551286198432f873d290e1f5413d84750a8214340c188570d96216c45982a9055623a412f40bf817e34cc05f86830bfe52d4120c6011ad102fe05f8d5f2b5202fe05f82411aad0ac68dc88ca8483090405f8cdf108e0ac495387bb11b90ac668a8611249a266c4888d5108ee0114a5a8d04817f210c12082b119b2) (q (ReplayFast.packedGroup 6 0xd343d4880b048e09140d08c410bee30da0d0c0ff262a0682122c7c70e5e18bc12242478c5e1f1c39794dd10161354a5a84bd2b5a35d4370847d048e1c320d0c721084218bc39794dd1a66355c60387bb0dd60a940d08d3f0c0e0e5c41341a1980e355c210835f10161354a5a84bb097a3414ad683f91aea1b840d0847d0e1a09649fa42af8426357a122d41f25a225441018489048a48742bc429b815e131c183422d8e52254497d95ac81ff10c4074923d01fe0562109c0810bf2520c1d440ff851e57f41054005800a020404d80ff0536210c2aa8213045a0f443ff8d3318ce356c6528d3f18660eec2b6860724d23c5419d8998853700146af40ff908200146ab80051a66001407f8c6682a731d469f85f71a0903fe04d8081000a32946af80ff02a61eec3ff95c50ada265c6a8862b2be634920a9d4831a7d03fe63380ff0e5e1eec420829b2b8a15b43038999194a1ffc1ab81532c86501420f834d262a0dcc780910b22960ddc4b8429b8536107c173429b81fe1cbcb218ca502a6158c8d48d3e82a730cc3ff926902a62662116c6a702be056411682ae8483317464d83bb1a7903ce3dd829a81ab14d48fe8350800b0014040809b01aa210c12085f901e5084e453841f1bd103ce07982af11ae0e8c2bf94b5042630b469c8d3d0c5a1c744448d36855f10c4993923d02b2107c1a3919b260d090606a961884271ca497d88af24be254206ac09b108203542188c750a96210404d80d5057210c40408737247a0bec405800502b20a3c8cd93071bba107c168832d18ea575c2fc86510e261b9ca0480e90482263c4a589550e8214ec249808b055e34e206ac841000a026c06a8c430bf20b0c0798d3b296a5904193874681ab035469a8c990426265c42783ab18b5035604d80d50f7617e407982b11936313463a879b08425642158c0f3290210b42ff88d32bb5035604085f929063502002c0050102026c15888430aaa1a9c06a815f02b208b6436927281ab026c04080050562210cb0c85f901aa107c6f4822d130e465c1989269185908b6984822c81ab1cbc31788a724be0352198d62518350ac607f88410e5e18bc62185f901e60cc44cb8327109e497ca5a82b118f10cc66509269185d0016040809b0e72210c00280ff886203a407f820a842749a461540058136020439c88430662107c1098de90bf21ce41a6872f0f8e5374b2a80d5000a507c96880e50912517401943318bf21cbc317925f29060352040c09b01020cc41a48d331072355c21a88f526a620dc6ad8d5124ea1a141d2843511ea20e469f834d262a0d64302847722b650e48a943598d0a30ec607858312ca48dc4c58cb286930cc4040809b074a34fc6998839106e356c6ab843511ea15b44008c671aa218ac342834f19490cc6040809b086a0e9441b834924e217e4694883911ea34ec1fc8d3d0f1e4b7c4c7894b066234321a4c09b010217e41d28d2906b20e9441c8d3b074a10d49a983d3074223d438a965507c60d243428d3887c70e9441b8d3c87a710345ff43a1874a34321acc3a51a1a10d447a83a5106e20e40798d3b0dce0d644c788110756134a1acc94b066234f20a9c1531a910d2e619842d19490ac68d3881b182508b63008c6d234e302a040c34b0102238469f408181360204158835f1a822ab4a5a930f09fa509c6838c352c320fe41168c428563026c040835f06b20e841d182b107f210345ff89ed09f90e8e69494b525363462158c71f0c220ac428f83a285631c7c42082b1075317fc68d42b1a96a31d44f3842105621e642af43a397fe56cc69e43a19a1a52d494d8d0886b30204a13809a8103026c040834b8bb6583a040c08107f203cc173cde91a7d03ce1fc840b144212ec62e4081810234fca5a8d050bfa3492040c0f301020352120c2410c0235f2120c3ab0c0231b2040cc75084210c412082e72c32020438f834b053614348f1434b8e3e02043fe924d0562266435d86f30bfe32e42f38ca918d6158c19d42e79a2e0b9c3008d6085cf0b9c3798cf485cf020415887211161090663a84310842210417382412c820c9c9378d58864f265c42783270de63402193c8110f3235c2120cc75084210c41d195e9064e17fc12043278dce0ac43cc879b0c0231aa173c8cf1a2e0b9c3008d6485cf0e8c37392df130e465c8288caf05631eec8f1427b8e620c9a04dc09b05ce334415885fd1999026e04d883304f504f664d813d1a3509ee04d83c704f6026c07d85f306b10aaeac48c9684f7026c07d834b05561ec4ac48359033a09ec31996230bee324a155c35907421f4415543a18f62181c1d0940916f230a42eb8c58874317dc67b434b813603ec1ac834b074220f404d43a19a6206743dd85f71a063014a0484010c6630c21a5c359107a2de41d094091a621eec632834b18610e862fb8d0286b320f4a418302867310049a2427b88022fea07dc0fb04f60b9e2f98cd084f703ec13d82b1a96a335213dc0fb199a17f466840fb813620cc07d413d91d234f207dc09b078e03ec09e883f1a5d04f609e80fb107a15f4308883f249a35544cb82ad24b2228466140fb827a03ec41e8b7904f60f4c1f2427b84f617cc686413d907a586441f883d07ce20f407d813d16f22124a5a84010e264d142fe8c9284d71a343b5413d96f2346413d924d132e239c5fd95d1192d) (ReplayFast.packedGroup 6 0x12c0bb810905f5082e0db8ced16ea370483041c980ae121439882e48147019c057858f082e474c9a880c70d4a10c405184df09fe0544455920f039203fe0db85dd20963f5c17f80fe839343147f6851302b500ae1e8802b052a0362015c0530182188c0ff802b0a6202bc24083d104020b0c421821d052a415c0e4841310ba0b320e4c0c1052a02bc1e886230c4207fc015850b0a620a6c24682c31086087c2c78417018e099426f834d02a2056c2ee81c882b743146eb90c7205a04240be845880570f44161802b0c7a082c06cc0d9037606dc7ba40d99f320734816402b85860304421820102b60f440ff88151026188c0e9802b05820b5c17182df08260b3417b823704f6467c3568281052a0a6c0a880d90bba0c0a06cd0c51fda144c06c415b87a20a5482b402b818202bc1e8820103fe0b0c42188151026019c10f821d0c42188c20b91d326a2031c01584d107ee13fc3c39215095e13d43c188ab08d61cc4337869d052a0a6c0a882510bba056a128d0c51fda375c17e8513187107463d8962082430cc4a3d40c1869202bc30e80c103a202348df82d12a12082410385b50ef21f3c4a895cd116a048418f943481830d2430e80af058603048df82d12a12082410385b50ef21f243e781130962149c42183c5116a04842b088150a0e0c7c12840c18692187416181e308920464b07883d018257342a783d1048e082e1a38240818311240f1820b07a2091c12096190c160b9caa980c1018e028c1ad876886a3554c5b7434b8bfe17e46cc8dba83a30e040e887ae869302bc31285cd27920d241e88246869302bc31285cd05290d1e173860b2c310a5612085f301a909ce39d854c831f214c336818e82ff0a5433c817e81df09d41398029010a03ba19dcccf1a26562464a417f82fe43a2198d6ad08f105fe0bd817f2079042e0859402855f1f246bf96ad055d042e350810a864f409483a81b31f090aae5c982aa860f507c5b742fb8952216a173c6b71a250b4698e814f27924382161c833056f02bc0d3960e856343040db9054855f16d46bf85b7096a51ea155c2b30e121b3444286e084df02141e742658e0e0ee2122c7bf04c9084e69182ab19a102be0e380ae8393084c61641c7906602020add6551a7502ee05d8c51080a319a079c6e50a2d035662c8d230776325a057c09b010202bc0798de9107a20fc0ad821f29ee0d6cb0c815903924f1406a81c6839318e478987770c7a4d441fa415b9bd220f4b0c8159039103ce040809b015e0914079815a8363417c0e68fc281e70874079883f06b606c413795fb004e05340b4828b0d4a056485f81b720a509be0ac81c78c7a071c85f81bb1f7906c610e883d107e0d6c13795fb004e05340b4828b08620f440ac829b0e0a09042f981b1054b0cbc614429ba0be06dc864426f82b23c4c31e415982b2182c3038d0a836317cc5fd40d581aa0f320adc2450136020405780f3107a20fc1ad83d104de46fc152829b02b606c20e3c34d0d5e21d20d8d1bf0411056e38284310d4a056c15781c703623e5a157d0a503763e9a0adc7ad02b60d0a152d1bf06b608b414dc951040d08b611681c703623e62116c22d214d09be0f189510416020441e83d1048e20fc382809b08621a9481b87ad02b61122123c247038606c48164247a14e06dc81c4245878e0202116c1bb1f51068641d913a81e7205440983f9107a20fc1ad880b296a31d42f3928d0bd21084218877d0dae5214ab0863d2c8258640799245133622ec1d882b70c2233e42fe8d1882b71adc305824082b3247468640af8136020410c80ae81ab0564b2a832f01a905660d08d3a815f0204057809a81ff595461f40af815e520c41f883d06b6056c07f815882b71c1c2a790c3289e4f5c4a8965282b30f340ad85f701aa324c67f8d0102b222fc68142138482317469d8c9b1a7a09bc69c415b82b65862057c83f107a1cbca41880b2c320d6c07f834d04260f34057815a84271cbc383854f283e47ec4a89444815f5864ad680d5015e06862fb8d00815f0f44057832f1926315467c8d030776181c89e415b869a03cc3ff83d10482317469d8bff1a52326c69e962506f60d5c3ca84072caa26644cb8dcb0ba63bac89e859112dd02be1978801015e38147de829b0c0e101c62d41599a0e10b464940d58bee2fda040c09b0102001441b843511ea20e406a935301fe084c9c88ca51aa2356c6038c3302a71a1445640d5800a026c21a88f5074a20dc06a8d332722319c6528d3f1aa2356c2b68685100218ac1a740d5800a020404d94ab0efe10d441c88f5074a056420f80ff07de056c06a815282b7153c2bb804102b5056621a883911ea0e9441b86b101aa054c0ac82590bf2235c1208d3b1a7a4ccc69c41538c02309206ac839106e17e446b82411a76326c69e94211a71001604d8081000a084c3d481a1284e03540a988411abe03cc12240d5845a1ca42aa84cb0dfa187c45794cb0a061224241846b16a61a7406a4245886210844208d331ab630cc39094831a7e181c4138999123e17dc682861f08e24cdc69241a19086026c04080050426509c07f834d262a0abc122809b01020014109942701fe0abc0d084211aae32946a88c33180e52f4461899b24d10686a1380ff262a0d340d0824598ea34cc1a58d3f0c0e453a0d0c62f0f8e0c84a1380ff262a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2c031416b82da05ac013808301d909ce39583fa84bb074c12e8d410c1234d210fc6171a19079e0f382728333066410f8bb285032d1c13bcb352b122c9a139cdd90c12377a132cbdb0c0e2f8a12ec1df0c9505660ac82a084ab066474f4231906e001210bc217170218245c442178c1e18545be41e78c1e1b020efc60f0c2a34a20b3cd23027e3192099c2a517f5047e3ed81db03c241d2011c7a5004621540ef9076822f1ec43eb40d383ce215205fcb4716762c9c4748b34814b1eec3cc9590813b2c1c2178b2680ff185c30a8b5c80ab324c612836f19fd00462518010807b12ac13940258e4202fa00bc357002d008e0ed87e280431cc41184019814a4c8200bc42d04b9000e00180168023139c08195e3257a1532001c0110006114c3118166802f0044310801100fe18b4317829b172620fc31193c50d5a04cc36d87850bd63d6470d8f61042e3a82008c07f0ef61e140088019002e5924169401780fe099402b8053000618b412a80170ab202741588025004217ec22d883f15dd0086011802100fe18b428a8ad90d022b3a00bc07f04ca015c02a80530006114c3bd86d505ca0b5c06984a1002e0b44234858527ca0d9200bc49b002e000c01e8f5f1cf60abc7a940198022000c22981670032045ca9784ec822f01fc316862f157a2ae43408ab6813b015c029807f04ca0954158802500aa18bc55e8ab904ee17049f2401980a2015c299800308a6059c03f82651eb238fc2728391155d004603f862d0c5e045c41f88330d5a0c3408f861d105e000ca7d8ebf1ebe3d8400884a50b0a0a0400c809d0b1e38fc0f2866a8503000c7af84a500223d8436d87850bd61dec2d98f5317a616540e9866a823f045c41f807f0c5a18bc140882f00fe18bc31686ad0006114c0b386d50db653ec75f8f590516142c297811f05290a2e31786310966000c272807f0c5e18b43568f611ea6143c67a42818006114c0b3811700fe18bc316883f0d5a04cc7af8f590b0a139467b41338006114c0b382d1051616140994117822e187414042958006114ca9d8f591ec239ec272889e851701fc317862d06c2360c2bd8d8685031b6c3c285eb0006114c1404117822e18942ac829a84ef01fc316862f1add04ce2728f54822f01fc001877b0db61e14316862f0d5a04cc31285eb052a006408b809d0b1e16dc2a7818505160b5475f8f5f04ee0044252858503020ada14ac1330ef61e142d986db0bd601fc317862d0d5a3b1419f82a308fe36d41a594fa851701fc316862f056a0b4417685fb0be235ea099c07f0c5e18b43568003053e0a5414582d11ebe396c0998f6105d23d4c17384430b2a137c19442e9800612940088019013a163c71f81e523450b9e7b086db0f0a17ac7af877b0b663d4c2ca8d691b5e17d46da413380fe18bc31686ad05160b4472d94fb0006114c0b381331eb10b96029805700fe099412a82b1004a18b416b846905da2bb216bc25500fe099402b80530c5a18bc56f8ae715f215ec0124295852a3afc168c07f0c5a18bc6cc807f0c5a18bc6e342b7800600f47af8e3f0092216a157c585071101fe03f86230006114c157428b856e000a03fc28b00fd0abe0b382ae85871e7c54a42b78b0a162c72a42b1800618b45598acb08b62b7203fc6250f0a1b6c2f58837107a000c229807f0d9e18bc157849f250e0c1408b827109b64ba415142af907a0a6a14fd54f1d710a6e9468b6e852b000c2298e4280ff01fc145c6db0f0a17ac0018453107a1874140407f8006114c3bd87850f0e1dcc3b7883d00fe188c140c16716dd01fe41b830d107a1e1c3b987850ef61dbc03f83df0c4a3b142db8019000a2f4c19f847e80ff20dc186883d0f0e1dcc3c2877b0ede000c22986cf089218945b79287060a09c4002807e8297008c03a814a84f70b1c01d426580f201dc4c9425ba98e08f2128c373053e09b20ccc19b03323352125c7430e92028211bc6cd05d6221491d8252843f06745de420d86e200ea0eec1dd1eee06ec817420b8d5253120e8c0892669072627883f682c71ec4a4687d882b70744b0c415188620ae4951414f885a30a2090c2b326a104666ad8c6707763292085c1bf1fa100ae015883f056d03fe98e814f0106096a037c11900dd031e9e48624815f1b6c267402b815e069c01540c185ae0ba4370402b81823c4c01540b78b6a015c27c402b8056028e41e960e805700ac1e88295056206f40e7902c80cf03f428990448057030410f821d0c42188c057806700561f2441e8419083e0acc05185b50b6e015c05b87850ae22dbcb2290df055e042c8e3812081470304015883d083e106415980af043e0874310862300a6058c10082bd07ee485405b80a316dd02de493824b0f05028e2848499016d00ae0608621015e00ac2da82c310862054033821f0c460f44051829501b2031c16b8b930826563c0e4820c818f0a6c06c80af0b6a1234285858f12a2105c14591d3018e0994352802909be054413a80ff02b5072621d951110e1028e1e8829501b202bc06086230c420b0c4218813102a00ac2da83d1052a028c101868f12a2027c47f82d705c6104c0e488ab0d8a19648b2820b105e432a0e4c5b500ae1f3ca3284f8814702bc2c7821f0b6a0f4414d820d01460b8c16f841302a210ec0e488ab0d8a152432c91650502082c83990c5218e) (ReplayFast.packedGroup 6 0x2f40f881ed1fc502f67f881f720ed024e05e8b448063185c3098b8080432cec018883d168e008459c8227029500860108b3901261e9c0a5cb4128ea2cea049c83d168d00861788b39107a0fe44198b4b0042182c3088025967e069c59e4021968e2d2c3d884c50e2a1ba4afa837913360cb4012890d1222255417b851d0a320f2464080c908e22d0433e86850d221c0492084ef1686024c3348021293209a414082c10cca093a012c0bd163221a40128b3481ff1d2c59a40f38b0e0734031407d8ad20d6c4198d2701e620f403e8d1d0e722cec01583d101aa052c38087a7100a053c12380ff0459053e0158f1301b257ec08a80290142088439881d082971ce41a68133029e110489b40f384c6347403ec07d1066349a03ec6e51a3620f469187b10f221a3403e823b12ca24f431f80f318b208e45fd40f388220d7c2e8407d9a461ec43728a7514f22fec19a832f066e01f40798c5908220d7c90c83992b7503ce34687910f621c4c11c93a7065609ac079893f030612a48cb95c510b504ee1cd8449027607120a4c5ef1a01051e69d860f17850076246801c81031b643698113055d01160228080826301141c840fb808a072200fc045003d02ae0228328811f01140554079808a119a03bc0450a4101d6022838e80e701149d74057808a13da029c04509c100ce022803280a3023c022c149106601140988a82808b01140288057076e14c4539404580e62ab4234924d13362444028805700a60edc3088261137e00ac3d481490a6204c441e80fb0296104406186390b360114537407380a2015c1db85310262116c03a807300ee01e44f2814702920edc22d805700a220f44ef814b018617044ea414b82620b4a0a4c13108b626fc0a48005058505260a59651137e04c422d846900a2015c1db853113a62b0c01580fb0462114c51d8149158e4d4c509815317f1052e22d814b058711544f1414baca226fc098846900a2015c1db8531088601d4039807700f200ac07d823108a605243c6935306a6052c3a888308297110c161413180ae014c2da845b00ea01dc039807907260ee44f285cd137e052c235862108921164098446b876e1a9a1dcc45b072626fc2b789db0be627521c9c3b90c420e4a22ac45b08a90ede31183b688d3110c54a445f9f2207a47b5445b83a601d4039805100a6088415d445980ea01e40d385d883eb07d483d4443876e01d40398221076e20e4221880d137e015c02980050c4216d2085d0fb021641b21dbc05100a60e4c1db4455937e17fc4ea4453886a03ea221c83f15490ede15d89d08727014c028820686f31c4c1c942ffa14207a480e4149886605241db82fe85ab110c8a941e18c2e18346ef41d5a8521fe40f081d52191007639785ed25a2007441f8b6e803b4eac260926105261f3c39794dd0b9a4b442e793a905aa146c047852f0a62007436880e106f20dcc3ba865888874034288915688772d1c1dd8b1e854700ac5a241c790660102040c7a9071e0a8a020c8370082071c36180810bda583a0e3cca5038e17b464d85f9164d071e0e38b26808310ec0208cd10bfe2cd221dccdf008310d4a55877f0082551a1e5cc5b19320eec698404180821cccac381c708760e9422f8b36808310d49a988f50e66561c2a78041079510ee5a487332b0e02021f3c7a128e102ee05d8b4901760f9c05d8b1e882f43040f690908827351c62f83bb193910365a58b3f0e1e2cd21d1d09703aa43b20e2c2bb217a0e8a0e0d0af219a07040e290351f4a42f416882ba88174da49e187cd05ad0f0e1e185ad26f1101e373878f080a4a5440844018952060c42b43ff8c4e2c545c4860d16d50ff644887ee87f70e1415143c7a9060f1a0c0c181095a4a0a1f7c4bf0c75050e27581cd0a8a559c0a143a18b320e821f2c66707c90f9e1ff8b3487cb169c15143e3824650ac1b8942484c309847f243df8e2e1a14454898a87a700ac58f43cf885219721e6c5870b890f1e95085e683970b240e59498878b1cdc39888aa86f705541bd43c385ae21821dcc05325f90ec69d895a713310eae1cc94e287531bd440843818f762394303856d245107960158b1883b70e0461441d783ae07941d481db0b0e40021d4c587203907962c38ff283af0ea40eb81e50b0e435a1d4d43303e2161c85643a3874640fc7ea81f120510e8e1d18fd903ae40d21d1c1e503b63f4a1d0c177024615cc4be425d84ba192a1cbc8d506f50e5659f80d38be22cea011c7a501a6008a152c6ff05490e4625b961d0065053e0a78c96871346048bd858920cd0e066108c1911d230c21bdc7b70f55097e12f8ccc86ef2d542fd8b7686df2ce459e845516850d9694f831f06310d86307806f8c162f3a001c00300dd092e001824a8183000c0604359800611d21a5c0030c8d0d260018648868f000c1ca433f800651ba198c00310e50ca600186b28643000c349431980060c62186c003078501a600180688613000caf5430580060c2217fc00324ed0bf600188ee85f7000c93e42ed80060c82050c00301410ba6001942c85cf000cac742e58006533a16bc00328d90b46001946a856f000ca3942b5800650d2158c00309f50abe00191e0854b000c8fe42a380061e2a150c837017d0a7e30c8b26827b04f466a41c98f520d7c0e4429b86be4d5214ac7b10f7a2cba145c4a90b96)) (q (ReplayFast.packedGroup 6 0x20cc1174069a02a07a484a400180f210d42198833000201a431280910276024c04f813b014234fc05486250c0206dc67d81c52aa6156c07840a98c4a180467d9553253e34340e280d103863f9a050c60d0bf217dc68a95531a09027e2198c2d0c121834615822d184d024ea4181a70bce4a7c20a82ba812310d40e84069886a07440008079086a20ac4198837100e01a40f182d105760f0c04887a9015e091a000c83910662cec5a280930002069c476409388662cec21a8b0700f21894049929f03ae0712049c0791066520c1a84079907210cc21a941b106601e42f3960e80f310d403c8433013e1b1c41b846126e2188c4198819012602bc0d0409380f23c4c2198837086a11849b8882d107220cc05080af01b202a404940af846e2132054d60f05f60732050c78900f220b44198807022a04841fa841f018202bcb0740798866027c3638837086a11849b893d10c42188c415882d100e1ea41af82ed05a60adc1cf823d04a2103c1f6811b014220e4419807901264c5431e85ff05c204ccb2040a1abf64f140149377014101e641c8833106e02a403c8271296a0732054c3c7089e2dbc248848f0152585c05b4079907220cc41b867b0d6a20c416a82e1296a590403c84dd0fd501e603c85e8813f10d4311882d1066027c110810f0485027e311882d1066027c121d4d1060d027e2198083086a4f44311883301d6027c121430585760c12188c4a90b510a3e14785c2860b081c58342ab825e0aaa175c7a907f50aae1f294c6812302441e142a790c6578214fc5c907ba195202bc0570b650a0e04d883f074a0012116c5ed045a30b213bc26303c908b661485f3163107060b881c0832f0d2c59340c5818a064c3e88819076a028c41f8b450616538c5a089970f4e1c0411388e72ad60fe41ec8b790cca0e1c58b8b3524820a9c33e83e10ec60c8a062c7b10fa220640518b490f1e03141168b192b26265c42783d1284e2c5c1d483f9032d08be63a960e845b1f441e8937106be4c3c23040c5903209da051c0ff0146108410e921908224d4c15c80c48147028c07fc0ff1695087614f8b4a8147108463a80a307a1070602580391189004e25280128337066c0e041d183a22ed45dc85fd160d0746a5a8bbd177217cc58341cda5360dbc69241bd8c6e1a5a0c7c21d031d06563d487fb0f8e08ba0c7c18f031a06540e88623031e061c0c68083160e07340db81bd03ba3de4254822d1ec618f42ee87810bfa17fc2ae8bcd17c60e7440a8504845b06340db8f790952061c0e6818f0c7a144c116878083a33dec0db8b06831f063c0f681d10c463f3a0e8c195031a063c0f581ed025607a402581d3032602247be863d1fa23f0c7b58fc90b0e0a5c7de82870212566a0c7c1d3030e064c0c6819502de02247b68f8f1f060734279858710fa2204495893705063e440f986031f0e0f040e88f93052e3e0414386231f1a19143e88f8109be00e429d84a909ca04241888f89250216540268f8b1efe1e4c0c7428385063d9214bd2d7279a54c418a86ff06090a0e0f481f11f2108b62fe8464839b06dc7b6417b8c1a183c68b411d817a07e40fd81f31fb502d698e802b044204749e8846100e602d40bd8f79036e3e820bdc1bb039a40c205ac29700561884110810f01ea4f442308073045a4dbc155817b0376073427580d9206600dc2898049030612a423d93ef122a0a1c13e82832576412482180b5058253120bdc29700564dbc11693d108c201cc11080f5021e0aac28980490c4205ec7b98f7b1eea0a1c0c18f6f03e241144e6941282f700ac11693d108c201cc06c81b700720a5c015936f27a21184039822101ea043c08e82ab0a260124310817b1f2e3e8c14385870952216c9f7859509be0caca008f9e85570aac7b181b71ecd0aae0dd81cd1fa50a5e01593d108c201cc98e863c846f04642ff80d4845b00ac11641979bd2583a03dcde9055608dc14b834d0b9a08c40cb807b0681065e11b82b3032e0aaca51846f05d50a5ea5182b3032e08dc237829705560bae30e845119ee33ec2f88d04852f01ec1a682370b9a097211bc2b329460bac14b834d05d60acca2e942707ea08dc14c94e086df4a6ca3b4297852e0fd21adc28704fa44821a9cd3d073234da0a3cd592c82051a1a6c2b32b5e01ec155884280f71b341a6882b0d9a0d3415995af05d6528c03d83f48457008459b407b886a08ac1b3835f283a0a5ca60829900f5053620b915c80f702240b28461029a21fc5838b1f03aa01ec41b87c50cc50d36acb935884cb2cc459585fb1651079e0f3826517d90d2e5a5836f16310d1eab48b9e86871ffc3de859d23890cd65ab802117350cb633d92270ce90cae7ce84e51f410ca640187c2863305d41f1431182fa0f3217cc74f068d06660cc86dc85e31e5417c42e9880a4e5a169c807081500f6084803c8557202c155401da7564984149848d003a1cbc29c831b04da1f3c93580832add0b0e0be81b529250abe024882484df09bc217842518a509be5d38427175509ae9a8834a84c3326c64a860b194d08ee189922282b305641a140818a520c6404082e8832306445f042399012179c3be82b68347043c0ff9674813f027c0d1422d84de08820e8c1a70bba161c68d41c982fa00e42548c1482a70c44a07414f89be0e320a5d067206a07ac81340bd8fe6) (q (ReplayFast.packedGroup 6 0x4841508b4b0f76167c4cb88e7047e2c7c42789991286247c1e780bd05ea4bc43738b41168a520c2c08b3b03de2d1a05ec121101e02bc58c8b3505422d2c3dd859f13322cec2b280bc817f034c09040af824202bc1ca40bd86522c9a057c80905422d2c3dd80bf168a036c39b84d5015e0ad405e40af82422cec3cc8b4b015e03fcac840db968a0a845a58121166a2ce4115924d132e213c06d8b1f04262c5c9ef8b3a842749344cd894b17ca2d0c2a8961f042502fe42080be842751a45a041f580362d2a0f7c6ed0dce47c42e0867d11b22e344cf8b61235e1844122877d07622e2a0e1c1c316f5024e39c809282c716fc0b141e78592025441441e1a37e3c4c18241db85b202a20ebc20502c9047e08f83a3219901be00d843c8083010403741cd8082079a0e2c0411b39070e020834683430104132419d80820cd205dc04101750466020811882cf01041184005808200120adc04108050556020835482930104476414780822dba09fc04113c1024e0208092827b010420d413b80822a8a099c041186504b60208b9c824301045a4411b80822d5a078c0411aad0346020841c817b01040e640b78082106203fc28904fe42d2018c07f00622daa057c04105dd02a6020841e81430104b074091969a00845b2408fa1ae41b40d98fd0810302041b240238412008a03ec33d0a8e1a52032c02119ed010641f801b107a5864020808f014201946aa8d2f0432318c15181d1028e10bc9d28155072e2662032c0a1011e010441e801b02b6586438980a900ca1c043d3822707f202dc05e881f133203440e8842f012202bc03e409181222c7a068c3d3005602460488b46817b09740158340816f006c41e96190e2601040ad88a300ca089c1fc8041053a1e9c38080a9003620f4b0c87130142023c3ff815b133626644aa88d111aa02dc54b8a9b18ca34c46028b4706ae1bac01581d1085e055494583af04fa059c06a85650f420f9c3b68537046a08cc32985bb0cfa0cdc1978c810b26100205bc99901220f4c62d81d10b463162048c94311a21fb47db82f080cb20f4054808f0122266403289431a8e104c695904f1a390246054801b107a5864020815b248a108463a809080cb02a4050808f003620f4b0c8999128602dc01581d1085e02f463280651a6102f64cc8943061647e491283cb0b82316205bcb1f244a2d1a054c21900810286020883d0036056cb0c883f1942328c050801b107a586441f8ca1011e326465180a9193a3134593802b03a21854b058c968153313400d883d2c3220fc650808f1932328c38087a7164e00ac0e886152b8e266464b813f0b19023e02081a7011e326c59385f300f902865bc8411044a0d7c131825708420eac64e408f834e010441f80a10f52104431c808f015201f2047c83d0036056c41f8041014208942109619248a104404781a70cca1b8c1af83530f5218e45bc807d053617bc9f88cfd1a0616f467540a9829234ea050c08f034e024602080a100f9023e0d38041003620f4b0c87ff107e098c14e822707f201f4054842f085a074413b809107a600ac3d08b45168e2cfc2b386fb16861f3c047873116725604305867d27d902a60ad961901520a14057d2450be626641208c5d11a20db2054cb45168e2c7c21d8713248a1e541ab81631332161c9dc40418036010405b81d1107a02a441f822707f202bcb0c82ad017a334c2d18212817b006c41e81a7060602a441f822707f202bc0209619055a33442f98280808320f400d883f0152089c1fc80af0de201044249619191a0a0405e95c729c610ac16681d10136069c18182610bee502464940bd991a5864389899b132e239c8d681d10136069c181819d066617dc1c582cd19261324a04833a8083089c1fc961916f2010414081d11096538c4cc899711a2239c05e8c4d23be323205ed619055a31441dd836d042502beb0c8cdd1946355421393730e26265c9a288e701a102a600d883d2c3220fc0578cdd1946351c6aa842726e618a4389899b132e239c05480bd01a330145bc804118ca0a048ef81d0817b158c3f0863509861784a8040a9803620f4b0c80af19ba20fc6aa8ca326e626643898d4706ba1ffc0ad82db18ca2de442480a9050102be00d883d0426006c057883f0de220f4b0c80b703a2212cb0894e2816f02dc00d883d0502026c0d382a8816f20f400d821280832de402040af99ae562464e40a999ba0ce465140a1907e20f405487ff01420f4c0158b3f168a2d045a385670c521a341a78b268153006c4c040a1907a20fc0e880a10be634ec62e8d371a7a0dacb1694e28143006c59f8b4b163e2d145a08b470c1e582a037c06f03c2368c1b08dac80df2f8c0378bec813f11041f982bf0db21b7c29a40938036210a032cd5d1a46351c38986150aca18a41a1404180560a0200dc001107220cc41b8093013e019437c8c9719a21ff43c786e706ba02840208d090036347c47a8421086e076c2038b3a8037074c64b8cd106ba29d453c86850152163caba81db084650841ef92bf00360ecc1de83bf0a8214fc09692d88153026c59d40a181260004419883700ca334464b81d1084a027c3c7835d10721be43739340813f024c41b8d22812720dc000883300ca024c2f894b50279024e2fd825e8047008c0e840918056213203cc1ef017a07d47fa40018002) (ReplayFast.packedGroup 6 0x1842c791a2809b3a7c0268f4280a3027c52a8a35084e2aaa01fc01d008e081401483130086074c005805b009e454c8a790bf007e59348ac94c711e2414c8a8804d8b121d6a021c04703fe002c02790f52c9a007401480dd0086062423c84b10c49010e02381ff0016013c87a964d21f60074014831321ca0bdc102805b00c2017c8758043011602240b091eb2422196c87e87d300fa011c0ff90eb0086022402790f5003a022c102816123d600a418b8ebd0016123c226920f24220614189831d05ee1ce4225813905621c2c381888d03dd010e02381ff0016013c87a964d21f60074014831301ba016c030805f00860fbc25890fd00a209a41468097092a436c879858f0c6e03fca6b4043a1ca0bdc021826905260a3445590fd0896436c87987d3067a151c05f4043a1ca118c3c190fd089643cc3e9833d1192241434a80bf0cb6473c86d4029809a002c47f8047040a007407788f50052010c0364029803a0dcc026800b11fe011c10281d300ba013c8be90cf1e6e3f2488a8029229e0b1c871406d809e434c8be8fcd035a066c1ed8212809b011c005801d03fe013c87a820521e2010e1028a0f0a4628d447a842d155500a618781112b1a0a3c37f80d6803b002c023801d005207fc9e04029809a437401480470016007494f8969009a011c02791310b561892014c04d0016007447f8fb5008e081485c912d00520f6c00d8212803b013402791310016010c478912f008e00740ff90dd2172074c036802b00b60174030805f0276084444b889b111e06942fa85f108b901b600e804706d2010c02681ff21ba42e40e9805b2922531c8264043809a011c00e8205225a07fc86e90b9009e44c401fc5b12aea00d651a8aab084e295407d802b033500a60d6819a803b013400593fd1f6a007486e804d008e42f482681bf13790076005804703fa568a005c04d001600740368029217203a4021401d809a002c023801d038a437200ec04d001600d4895801d225a013c898852b0a5a42e401481d9007e066c03a81c7042501d64e48423139500fe77381ad01823ed201ac04d0016007489690b9008e0f740e290dd035e066a00ec047040a00a421c400b808e002c18d801c8017002c0748373038e02bc014800b01d2037c01f80e5008e07fc0e9850b009e084c8be90f10a4e45fc03a91c9238200d425c837d230101d6244848d00ea096a01fc047009e0a449ba803f0426120c8be40af8016037c0748047015e0a449ba945304ce00fa057c047237e002c074804703fe074c014821300b6433c8338735292243c2042c00900b6195481a948f215d012e004805b21d6417c8b791670b12470a021ca55150e067c0e8400b8052013c005917d00da434c0218d6b1d85010e0278047217a41a4004805b00ba4f0c87a81ab03b204fc4ec85f12ac9002e023852700164f0c9bc8624801714ac2938047217a00a40058d6b269e16ac8e78043005a04d438d94c9047a189402580af010a433c8b89067229e458488a81b5058a033a057c047217a00a4285800900b601740308ec3015e45fc83380cd02863f22042c047217a0a7c1378a1a809701340278cd9118229a2021c527008e16ac9b486248053011c01480e901ce0ae4021831b057a0fdc1b395e50066121c1ea404380520ae439b80e701d2011c026804f2262149c02182bd07ee0d9c09895e4808700a402680e9008e42f482690b901c2010c86e81ab1379010e6e480468053011c064801d0086043c6e4401d840a012c0758029004e135c13a801d02d9012e042808304da00b40eb40438192012c1f6880b009a013c89890b90a4e0b9c026913321ba011c102954b1f6a06b40279131000e016c02e820f2242086c0218899058e4aec88080b32bc6137c897864d02ad083e3a795948193011c0e2804b0192202c02389bd0a5614b439380c181822542064c3db008e013c869917d038a43d40cd81ab019241a49a991be838b043c0ff81c483fb009c9b4419b80b601740ec83fd243503260d6805992a23f32025c04d009e517402585270a5244c48ba809f00b20fc43bf875c80b3013c0269131008e0814aa590bd06e63f3483480592231027e18d8dec809701b40238a870276012c04f820501d2071c9c193c7141e28d45558a1f13d610b42049170813f202c4e7819b1379012e023804b009a013c064820f021e07fc15f89cf084207f444a894b00362aac04f94cd06362a3493093c2838b4da401380ea80db1354929806c82eb2c1c4e3842f136901b60e288090bb6011c003805d009a531c0ba81d303fe03a463a91a90bca1dd43be83590426419c867912d21e20dcc0d5873500d9084e5028213145e10a45284219a0ce433c87883890eb5084e502842d084629a20f7c05b00ba01847d690e5170e09ec86d41c5808e08140d38175882a46a20b0c161041105c60ba817120bd06f636f95dc82ab07140d3804081ff43ec2c290f281b717fc6e84005834e001204dc09b01a7007c59e40bf894e06f205ec029014e0cc412740af80e2055200fc2a1166a04845a580af1632007c3458b16803f0a84090858f003e0d0459d85fb296a2cda00fc0bf167e02bc58c8b3502420a845a587bb0b3e265c473823f163e1c841e780bd0c5218ac3af86bf16822d0c1fc88d9049a1aac33e801f168e0ed43b240bd817e2cfc0578b19166a)))) (q (q (ReplayFast.packedGroup 6 0xf44060800b006a00bc0fb801701ba091a01ad42700560f44060880b05a20362017cfd7036e3fb200bd023036e41ca005d427001600ac0e8880b01820f4400b80b5031a061c84a8035005e405201ac2d1036100be0f490c8802f509c00580c107a243ac01581d103aa43248df81ab20bd002e005801b284e030458f8093002e010c01a8431005d005e0fa8295005208749cd899911aa00fc00b82592cb22c9a01fc7210ee22d1a00bc1f5043a00a40498b470cfa2c9c9cd8999123e235400b8b43007e19dc02e8471167a4cdc59d400ba84e030458f880b012607d414a809d1046266446a8943168e1e5408b867d00aa2c9c1ab83ad04b201740058b19002e2d0a005c05b006a06f4982800a80ab509c58f81d103ea2d1c04e82951046266446a8b3d06f62c9a017c055057a00ba02acc7500c2051a017d42707a203040158b4b00a602b4159880b009a0154057802f0112057c05595cc805f4cf4017821d226e0bcc3b388fe80ab19f41e880c105c60a6428082530a12115c02f807500a9014e15980ad07ea37a40298146816f059c069408d816e023406881d101aa02ec8df811e811b035404680c881ab02ec06480b701aa433405a818d11bd035605d80c901a2074406b80d501bb061c05a40d78176032406880d71d1e3fbc16880dd031a077206ec0bb01ae3fbc08780d10441035e05d80c901a207440f680b5030e06347f08e6b05a20c9a06ac1f103ee41d2064c01b01922cd406881d102420ba420640d1803600ac0908b3507a62d2c2ea8b26819f0c940e140cd834e0282064c1a701a5030606a81190bfe2132048c7390121002e139800a817f0a0c00540bd8e720672059c739271102beada800a815b0a94005409f8e72476a04bc24b001502260a8800a810b02b4005407d84d6002a03ac349001501b617c800a80cf48ac0054061a3ae002a02fcb530015017637b800a80b70bf400540598e724e2a02bc69900150146420800a809f1d54005404d8ea6002a025c745001501163a1800a80871cac005403f8e4a002a01dc6ff001500d61a2800a80671d64005402fa6a60792014cb19290204ca013d08f217e07a4806401d83e2019a00cc0070fed00561bb812c801b0e54090400b9a4203c42ff8b448013049c9da82c2800f002c00e800909b2007418d831d05ee00a400685bf0016002411d93fd008e001c02f804f217a05ac00c917d1e6e45848a78fc920ce16bc2d881cb002a45c488a828d0642082c05e93052b46189200cc009008e42f400e831b063a002c11d93fd004e4da40b28089010603b46df801911ea05d2013c009001a16fc0058026805300342df800b0012011c9958027804e03b4ad181130c49005602d805d00c20b1c106400d801a0074005800904764ff4023800700be013c85e84d905ee0054b2691591fa200a488d82c7011e5262014c0470016013c02f8007003a00249fe823b001a136417b80152c9a42f483691591fa2072c8bc8f5d063a0a34a6280bd0582568c0859498802b42f48a990691f9a434c0d9949905820b1ca629118801b0074005800904764ff4023804f0f5242f426c82f7063600347a883c3231100363d48369008e001c02d805f2c9a45648368fd1039645e4014801506c60e0c1bf936903de446c163800c80534f0c86b90fb102e524200ac5ab1eba0b92004c01d0016011c02d804f03a608140148043001200541b4802f298e55d4019964d0b5e16c48c08f5d05d60142019c029008e013c02d800b03a6010c00e8205001200541b4802f298e55d43d48f5122fa4624155838500a100be017964d21a65244834402fa1ae52448364015801200fc00e8047040a00a402182f703a6002c02d805d00be00ac10884450582531401780152c9a460486b911b20da52440cd837507b603448bc401580b6013c7a78f4b231241a488c80152d2a45a2017d1bf008d00260238009237e007401480e30b7e011c004812f298e00bc01f804305ee074c02d805d00c2017c1b48033006a00ec22290b3035e444a01ac033008e0024a63801d0052038c2df812f005e0c4c1608951059500ce0238009298e0da401985b10b5e00a4aba820500860bac79b80351d3d00ce00e802901c616fc0238009025e531c017803f05ee016c02e8061009e446401d82c705820162017d1cf04521f3c245805680130074023820500520c4c0718317009e002472c906920ce00bc3d48045239e08a442f867105ae00cc227832100a101161b4803f00520bdc02d805d00c2411c01d82c112a2165a017c047040a00248339035007e00a402182f703a6017402f802b088a066c16083db07ba03448314009807e011c102802900860bdc0e9805b00ba017c027800921a645f4a4881ab03360da422283db0602177a004c5bf003a011c0ff820500520c4c02180e3063a074c005805b00da23c49088219009a01d40178169011602248f5848f11ea19c4226844f00a200241b487a906420654a48865721b243448648aeb2165002602d81d3009a002402e802b04160844ab280851132162443c91670446445a017c00b003a011c0ff802901c616fc036805b03a6010c478804d00ea00fc17b800900ba017c0178137092e19c4022802b088a5594a47804b058216241b894c5222d01d60238291031257240178137092e19c419f80452ac501b602d81d30086) (ReplayFast.packedGroup 6 0x43c110818f08c20a5c13c8aa70022004c3f280470c46009400e8101050e006484f902709520494065401da0a6455c2c384eb003900661438018804b417c8b686430b0e007200cc101006e006483584eb06220a9a00cc101012a006416085870161006609e80a907d60da411e8141038221f425684a5095221948c69185029e581a009c017000e00a4168810f0442063c04a801104f22a9c3f28461052e011c0e8914b029a425c143812b052e452c08090630b7e1f0405880132b360b04165917322ee043432680808023006c00b8621000e00a400b802f002200ac85e808e8023033400b8029000e00bc7e880252316040c27595e110ce246c431801100a24f4400c8031078e00cc2a2950b0946463c8c3869b124d00ce238850b0e2a23c42848b4b19f20e045a8403180221f1c00b8029000e00bc7e881032bc2219c48d846127a207448c4849d0172151480e850b034609e49e087f10f460c6c18f8059268d006600b8029000e00bc7e8918b020600dc23093d103a200c42a2850b092a006406181a3154e09e49e087f1214205c48b7831b052e0d6c42c4031893a128c8c4920d230d009631180168023005c00880250c46462a015c0070052005c0e8802f2142023c0f48aa72039004600b800700520094049802b005e3f4404a810309d60044af0918710ce246c2a68543093a12ac2859189231e22ac22380572c0500be23093d103a201cc168818705fd00ae0db81bb20da01c47e840258c42005a003c0170046001c31090d6800f008c01480170066001c31190d501fa040c7fa82d11f49001e01c8025002e008c0158007005e00c401c8017004600ac0039035006a4abc2e5892310f200ec0c3819320f643243278287028a0da432a90bf03b6433201dc0250046005c230936f217e0a1c1eb90c8806b008c81a8031004a001c01480170c46024c86a80350106061c0c9907b2192048c3e9831921b242cc022804f217e0a1cacd863d039e01f417190cc806b008c00b846127a201cc31e8b3a8063008c0188035006600e40128017004600ac003802f803607440c690bd154e00bc9b780270016110417b8093258100e6011817d02ee40d485e907a806b008c00b80f50442063401840338046005c254862321a900c62c39034805f0094011801703a2063485e8aa726de0884013828727b64322012c017004600ac00380290fa21884311805121ae43542548025217e042439d90d90fce1f743fa90c903060a1c9578587056e40d2015c039006e40d40388fa4800f01240038ff4804b008c00b862321aa188486b80510fa202cc9b7816f030e063483d90350b0e0a2c31e81cf05be4332011c029002e188400d862300460b4408781a30aba00942da8033028d009600b810f0aba0972011c01b03a2008c0058441002e188c310802b034e16d40a38025078a437a015c01b03a200bc01894b5005500960a3941f07fe036c0204023802e00a40c393c326d2008c09a80250f520c241728034804b074406e8024806b006c0e8809300ce05ec10f8d4080670e740ae403183a207340ef95d6805f085ca4180308057051c2bf801b290605540674029999600a4405880903a2095400b81d1005607cc0f881ed1cda068c719402b802e074474981f903f6397c0d18e228053202c404880703a22cfc5a581990c1e3a7a00bc1d1002e202c403843d07d1005e00b81d105760284011c5e7034e105200bc0cd03a200a485e8023005600bc00b830d05a200cc0c8861d0a12179c0a340338fbe0bb2017d427279100ae31293050bd2006c168802b02b20032015c54f028d008e01490bd00de008a014c0cd0051005e054801680530b440f1800d296a17a42ae9483260a021c04186250bb208ac028401d82fa054a00bc15b023d002e08e80788007000c63a80a08007509c1e880c1000646fc00b81d100162a9c0ea400b802e0744a138003237e0f44060800b0fd2063405a8024802f509c001802b03c210c4014942700560f4c00184210182080c049802f015a003c06340038842005c01f843100060814101801d0052509c1e881730016074c58f80c107b607d43ff82952b26265c019889710ee085483f90391d52018c09495f3164d00ce447804a803b509c1e881730052074c58f80c120e63a2c8168e87214e048c04981f5052a564c0178997015a003c8628beb020e225c8e19199110657ccaaa400f814e14941d34003807e10c401480170016074ca138b1f08420f4406082b310160f6c021800f00920074745902d1d0e429c01c817901f2024c0fa803b052a1c84ac9802f133602b42618035218a1874019804d0006431c05790cb06e601fc0c040358352227448c82cf0a2602642a184e90d95007600581d3284e2c7c1e880c10566202c1ed82c1012600ec017804b1126224443788651132007407b80350c3a000c0bf81a91f5100d687388350351003e00581d3284e2c7c1e880c10566202c1ed82c11ff63fb47eb8179012600d4871803b1ed2177401782df001e000c44881050fdd010e0e9820100a6010c7eb8fdf0c420e848094053a0e640b431083a1218d010e3108623008600744358891009717740074043a2d6416c1d09092807f074400b800b004b006c5a5860f0c2a009201ad427163e03040498053005f07d4390809300962d1c312879502c5005ea13802b03a2)) (q (ReplayFast.packedGroup 4 0x2c16880130032009400f80a303d6425484782870202009c0a58125003a161cacd4027954e005a00fc009004a453c84c81d1000e00a400582d10026011c0088017154e09e40a5916101e60a1c43c81c9003d00960e88007001200a400582d10026004400b936f031a052c279887d10ca092400e81eb003f188c8bf401d8c46427a00cc1d1000e0024014800b05a2004c00b81b3154e052a009cf9103d63f22004c011000e00a400b846100260fe400c82d1021e2a9c13c82970442063c0dc801b003e00741648009162e0da403d808c803b188c00e401f83720fe482f90530592079c58b82f700f610fa00cc013000e005c0e88019036a06e40124013802600ac00cc011000e005c0e88623003e117c01784a9020613acaf0886310ce246c43d854d09e6024c00c87d1031a4dbc90b8027047200f4018818302ee01a43fa90a2806313ac08195e110c624940a48644805f406c0f4909e803f00440038029002e074408a807123d21f9400c80690b0e13cc440892b0782188c01781e92036407c25486452af21f4400f80930006025cafd402f89e622044958587024a3f9484f84a90c8a55e415787d1003e009c049800300d900ae0098007002e07440dd81b7004b117c03880199fb207a48134013802e00a41688aa70c7a005c01482d1000e) (q (ReplayFast.packedGroup 3 0x8a40d0832d069500060038093034e520c05b8167000231d46f494b5004202f4048806508420fe467c8b590f32184416e4009834e006c0058009000e02fc06988a5001a003c2f4400d800e00240058625017e034c452948300a201dc035955e8013001c0049483000a034c01094b5041237a467c811b19ee2d6421083f90149002e00581d100120aea005c2070013001c00488a50135002600486250316171c03b4009800e006c0028077005a4a14a4194b50bce1df40b4808b013e123c0268085032d001e0118017000e061c85e93d108c201cc31e800d002e001c0d393c2800f00440038029002e074402380090036) (ReplayFast.packedGroup 1 0x284000801b0012520c9428007000a01dca5a81a70bce17a406987890efa22946f48051000602a401694590dae07d400a80c5047a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33987 : (runProg 6 (evenMask 217) (s33987,get4 s33987 0) p33987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6643 := (m.poolC false [34, 46] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3122 53) 57),Z6941,(R u1 Z4 1)⟩,⟨Z737,(R Z4193 u91 91),Z737,Z737⟩,⟨Z1508,(R (R Z5121 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u46 Z2368 46),Z5974,(R u46 Z2368 46),(R u46 Z2368 46)⟩⟩,⟨⟨(R u68 Z167 68),Z3420,Z7192,(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R (R Z4435 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1796,Z5405,Z1796,Z1796⟩,⟨Z2668,(R Z6238 u77 77),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3642,(R Z7498 u111 111),(R u4 Z346 4)⟩,⟨Z1136,Z4726,Z1136,Z1136⟩,⟨(R Z1972 u110 110),(R (R Z5594 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2784 117),(R Z6481 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3864,(R Z7788 u111 111),(R u4 Z564 4)⟩,⟨Z1316,(R Z4875 u78 78),Z1316,Z1316⟩,⟨(R u46 Z2143 46),Z5693,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2939 121),Z6752,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3233 u64 64),Z7038,(R u65 Z24 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4264 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1553,(R (R Z5222 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6038 u77 77),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3488,(R Z7284 u111 111),(R u65 Z207 65)⟩,⟨Z1018,(R (R Z4462 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u4 Z1828 4),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,(R Z6286 u77 77),Z2700,Z2700⟩⟩,⟨⟨Z387,Z3725,(R Z7575 u111 111),Z387⟩,⟨Z1176,(R (R Z4789 u78 78) u106 106),Z1176,Z1176⟩,⟨Z2003,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z6546,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z619,(R Z3915 u91 91),Z619,Z619⟩,⟨Z1346,(R (R Z4908 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2210,Z5729,Z2210,Z2210⟩,⟨(R u57 Z2956 57),(R Z6773 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 (R u112 Z3307 112) 128),Z7080,(R u68 (R u65 Z63 65) 68)⟩,⟨Z890,(R Z4346 u91 91),Z890,Z890⟩,⟨(R (R Z1604 u91 91) u96 96),Z5290,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,(R Z6106 u77 77),Z2585,Z2585⟩⟩,⟨⟨(R Z276 u78 78),Z3538,(R Z7343 u77 77),(R Z276 u78 78)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R Z5478 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z6350,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z461,Z3776,Z7643,Z461⟩,⟨Z1209,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1209,Z1209⟩,⟨Z2040,(R (R Z5631 u32 32) u96 96),Z2040,Z2040⟩,⟨(R Z2883 u64 64),(R Z6618 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z664,(R Z4002 u78 78),Z664,Z664⟩,⟨Z1409,(R (R Z4986 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2245,(R Z5774 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3014 57),Z6833,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3373,Z7126,(R u4 Z147 4)⟩,⟨Z940,Z4398,Z940,Z940⟩,⟨Z1736,(R (R Z5347 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2635,Z6174,Z2635,Z2635⟩⟩,⟨⟨Z317,Z3585,Z7424,Z317⟩,⟨Z1117,Z4674,Z1117,Z1117⟩,⟨Z1928,(R (R Z5520 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2752 117),Z6426,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z526,Z3826,(R Z7702 u111 111),Z526⟩,⟨(R u121 Z1270 121),(R Z4853 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z5654,Z2079,Z2079⟩,⟨(R u57 Z2917 57),(R Z6702 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z712,Z4115,Z712,Z712⟩,⟨Z1469,Z5031,Z1469,Z1469⟩,⟨Z2313,Z5854,Z2313,Z2313⟩,⟨Z3086,Z6907,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u117 Z3148 117) 121),Z6972,(R u1 Z9 1)⟩,⟨(R (R Z754 u77 77) u111 111),Z4199,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1518,(R (R Z5126 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2414,Z5985,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z171 68),Z3427,(R Z7212 u111 111),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R (R Z4446 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,Z5411,Z1803,Z1803⟩,⟨Z2673,(R Z6250 u77 77),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z353 4),Z3649,Z7504,(R u4 Z353 4)⟩,⟨Z1148,(R Z4740 u78 78),Z1148,Z1148⟩,⟨(R Z1976 u110 110),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2788 117),Z6498,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3874,(R Z7824 u111 111),(R u68 Z580 68)⟩,⟨Z1326,(R Z4882 u78 78),Z1326,Z1326⟩,⟨Z2151,Z5699,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6756,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3242 128),(R Z7053 u77 77),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6050,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z225 u77 77),Z3495,(R Z7297 u77 77),(R Z225 u77 77)⟩,⟨(R u53 Z1038 53),(R (R Z4466 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R (R Z5444 u91 91) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2709,Z6305,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z396 1),Z3730,Z7586,(R u1 Z396 1)⟩,⟨Z1180,(R (R Z4801 u78 78) u91 91),Z1180,Z1180⟩,⟨Z2013,(R (R Z5617 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u117 Z2835 117),Z6562,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z623,(R Z3975 u78 78),Z623,Z623⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨(R u121 Z2979 121),Z6782,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3321,Z7095,(R u4 (R u1 Z89 1) 4)⟩,⟨Z901,(R Z4358 u91 91),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,Z6122,Z2601,Z2601⟩⟩,⟨⟨Z281,Z3547,(R (R Z7350 u77 77) u111 111),Z281⟩,⟨Z1090,(R Z4554 u106 106),Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R Z5504 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z469,Z3787,Z7647,Z469⟩,⟨Z1218,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1218,Z1218⟩,⟨(R Z2054 u48 48),(R (R Z5641 u32 32) u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u128 Z2896 128),Z6634,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u46 Z668 46),Z4055,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R Z1420 u32 32),(R (R Z4990 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2267 u48 48),(R Z5780 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3028 121),(R Z6853 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3382,(R Z7155 u111 111),(R u4 Z154 4)⟩,⟨Z950,Z4419,Z950,Z950⟩,⟨Z1761,(R (R Z5351 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2647,Z6194,Z2647,Z2647⟩⟩,⟨⟨Z327,Z3593,Z7439,Z327⟩,⟨Z1122,Z4682,Z1122,Z1122⟩,⟨(R u46 Z1938 46),(R Z5543 u106 106),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2756 53),Z6442,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3830,(R Z7715 u111 111),(R Z543 u91 91)⟩,⟨Z1288,(R Z4857 u78 78),Z1288,Z1288⟩,⟨(R u57 Z2091 57),(R Z5663 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),Z6720,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z716,(R (R Z4138 u32 32) u96 96),Z716,Z716⟩,⟨Z1473,Z5045,Z1473,Z1473⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z5864,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨(R u128 Z3090 128),(R Z6919 u77 77),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3180 u64 64),Z6983,(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z4204 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1533,(R Z5149 u106 106),Z1533,Z1533⟩,⟨Z2418,Z5998,Z2418,Z2418⟩⟩,⟨⟨Z175,Z3443,Z7238,Z175⟩,⟨(R u68 Z1004 68),(R (R Z4454 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1814,(R Z5423 u91 91),Z1814,Z1814⟩,⟨Z2684,(R Z6258 u77 77),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z366 68),Z3684,Z7520,(R u68 Z366 68)⟩,⟨Z1160,(R Z4746 u78 78),Z1160,Z1160⟩,⟨Z1984,(R (R Z5604 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z6510,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3879,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1334,(R Z4892 u78 78),Z1334,Z1334⟩,⟨Z2190,(R Z5714 u106 106),Z2190,Z2190⟩,⟨(R u57 Z2948 57),(R Z6761 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3292 128),(R Z7062 u77 77),(R u65 Z33 65)⟩,⟨Z859,(R (R (R Z4317 u32 32) u91 91) u96 96),Z859,Z859⟩,⟨Z1593,(R (R Z5244 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6066,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z249,Z3503,(R Z7305 u77 77),Z249⟩,⟨(R u117 Z1056 117),(R Z4474 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R Z5456 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,Z6316,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z421 65),Z3738,(R Z7615 u111 111),(R u65 Z421 65)⟩,⟨Z1189,(R (R Z4811 u78 78) u91 91),Z1189,Z1189⟩,⟨(R Z2025 u111 111),(R (R Z5622 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2845 117),Z6582,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 Z656 46),(R Z3988 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1365,(R Z4961 u91 91),Z1365,Z1365⟩,⟨Z2235,(R Z5757 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z6794,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3337,Z7108,(R u68 (R u65 Z115 65) 68)⟩,⟨Z913,(R Z4367 u91 91),Z913,Z913⟩,⟨(R u65 Z1703 65),(R (R Z5327 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z6142,Z2607,Z2607⟩⟩,⟨⟨Z301,Z3566,(R (R Z7374 u77 77) u111 111),Z301⟩,⟨Z1104,(R Z4570 u106 106),Z1104,Z1104⟩,⟨(R u117 Z1907 117),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R Z6390 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3795,(R Z7664 u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1232 u96 96),(R Z4841 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2059,(R (R Z5645 u32 32) u96 96),Z2059,Z2059⟩,⟨Z2901,(R Z6644 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4072 u32 32) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5011,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨Z3052,(R Z6875 u111 111),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3388,(R Z7176 u77 77),(R u4 Z158 4)⟩,⟨(R Z967 u91 91),(R (R Z4426 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,(R Z5363 u106 106),Z1765,Z1765⟩,⟨Z2659,Z6206,Z2659,Z2659⟩⟩,⟨⟨Z332,Z3613,(R Z7458 u111 111),Z332⟩,⟨Z1126,Z4690,Z1126,Z1126⟩,⟨Z1951,Z5572,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6454,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3837,(R Z7738 u111 111),(R u4 Z548 4)⟩,⟨Z1302,(R (R Z4862 u78 78) u106 106),Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R Z5668 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z6733,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z720,Z4166,Z720,Z720⟩,⟨(R Z1496 u77 77),(R (R Z5075 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u46 Z2354 46),Z5903,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3094,(R Z6923 u77 77),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R Z7019 u111 111),(R u1 Z17 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4254 u91 91),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2423 u48 48),(R Z6018 u111 111),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u1 Z187 1),Z3470,(R Z7262 u111 111),(R u1 Z187 1)⟩,⟨(R u68 Z1012 68),(R (R Z4458 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1818,Z1818⟩,⟨Z2693,(R Z6270 u77 77),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z373 68),Z3692,(R Z7549 u111 111),(R u68 Z373 68)⟩,⟨Z1169,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1169,Z1169⟩,⟨Z1998,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1998,Z1998⟩,⟨(R u53 Z2817 53),Z6526,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z602,Z3883,Z602,Z602⟩,⟨Z1338,(R Z4898 u78 78),Z1338,Z1338⟩,⟨Z2196,Z5721,Z2196,Z2196⟩,⟨(R u57 Z2952 57),(R Z6768 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 (R u112 Z3298 112) 128),Z7071,(R u4 (R u1 Z37 1) 4)⟩,⟨Z882,(R Z4327 u91 91),Z882,Z882⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5258 u106 106),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2579,Z6078,Z2579,Z2579⟩⟩,⟨⟨Z254,Z3528,(R (R Z7329 u77 77) u111 111),Z254⟩,⟨(R u117 Z1064 117),Z4496,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R (R Z5470 u91 91) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z6330,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3754,Z7635,(R Z436 u77 77)⟩,⟨(R Z1203 u32 32),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2029 u111 111),(R (R Z5627 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,Z6594,Z2859,Z2859⟩⟩,⟨⟨Z660,(R (R (R Z3997 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨Z1397,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1397,Z1397⟩,⟨Z2239,(R Z5763 u106 106),Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6819,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3353,Z7120,(R u4 Z143 4)⟩,⟨Z917,Z4378,Z917,Z917⟩,⟨Z1726,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2611,(R Z6160 u111 111),Z2611,Z2611⟩⟩,⟨⟨Z306,Z3579,(R (R Z7395 u77 77) u111 111),Z306⟩,⟨Z1113,(R Z4580 u106 106),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6410,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z515,Z3801,(R Z7679 u111 111),Z515⟩,⟨(R u57 Z1242 57),(R Z4848 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2070 112),(R (R Z5649 u32 32) u96 96),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u128 Z2905 128),Z6666,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z708,Z4091,Z708,Z708⟩,⟨(R Z1446 u96 96),Z5023,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2292 u106 106),Z5816,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),(R Z6898 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3413,(R Z7182 u77 77),(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,Z5393,Z1787,Z1787⟩,⟨Z2663,(R Z6224 u111 111),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z339 4),Z3635,Z7477,(R u4 Z339 4)⟩,⟨Z1130,Z4696,Z1130,Z1130⟩,⟨Z1963,(R (R Z5589 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2780 117),Z6462,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3858,(R Z7760 u111 111),(R u4 Z557 4)⟩,⟨Z1310,(R (R Z4866 u78 78) u106 106),Z1310,Z1310⟩,⟨(R Z2131 u106 106),Z5675,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z6742,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,Z4175,Z724,Z724⟩,⟨Z1500,(R (R Z5116 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u46 Z2358 46),Z5958,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3098,Z6934,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u53 Z3123 53) 57),(R Z6943 u111 111),(R u1 Z6 1)⟩,⟨Z739,(R Z4194 u91 91),Z739,Z739⟩,⟨Z1509,(R (R Z5123 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R u46 Z2370 46) u48 48),Z5978,(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩⟩,⟨⟨(R u68 Z168 68),Z3422,Z7193,(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R (R Z4436 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1797,Z5407,Z1797,Z1797⟩,⟨Z2669,(R Z6242 u77 77),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),Z3644,Z7501,(R u4 Z347 4)⟩,⟨Z1137,(R Z4735 u78 78),Z1137,Z1137⟩,⟨Z1973,(R (R Z5595 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2785 117),(R Z6482 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3866,(R Z7794 u111 111),(R u4 Z566 4)⟩,⟨Z1319,(R Z4877 u78 78),Z1319,Z1319⟩,⟨Z2145,Z5694,Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z6753,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3234 u64 64),Z7042,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4274 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,Z5234,Z1564,Z1564⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6040 u77 77),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3489,(R Z7290 u111 111),(R u65 Z208 65)⟩,⟨Z1023,(R (R Z4463 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z6294,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),Z3726,Z7576,(R u1 Z389 1)⟩,⟨Z1177,(R Z4797 u78 78),Z1177,Z1177⟩,⟨Z2004,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2004,Z2004⟩,⟨(R u53 Z2822 53),Z6550,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z620,Z3931,Z620,Z620⟩,⟨Z1347,(R (R Z4924 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2212,Z5730,Z2212,Z2212⟩,⟨(R u121 Z2974 121),(R Z6774 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 (R Z3312 u96 96) 128),Z7083,(R u68 (R u65 Z64 65) 68)⟩,⟨Z895,(R Z4350 u91 91),Z895,Z895⟩,⟨(R u1 Z1663 1),Z5291,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6110,Z2598,Z2598⟩⟩,⟨⟨Z277,Z3540,(R Z7344 u77 77),Z277⟩,⟨Z1077,Z4536,Z1077,Z1077⟩,⟨Z1871,(R Z5484 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6358,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z462,Z3778,Z7644,Z462⟩,⟨Z1211,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1211,Z1211⟩,⟨(R Z2051 u48 48),(R (R Z5638 u32 32) u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u128 Z2890 128),(R Z6620 u111 111),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4035 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1415 u32 32),(R (R Z4987 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2256,(R Z5775 u106 106),Z2256,Z2256⟩,⟨(R u57 Z3015 57),(R Z6836 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3375,(R Z7134 u111 111),(R u4 Z150 4)⟩,⟨Z941,Z4406,Z941,Z941⟩,⟨Z1738,(R (R Z5348 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2639,Z6178,Z2639,Z2639⟩⟩,⟨⟨Z321,Z3586,Z7428,Z321⟩,⟨Z1119,Z4676,Z1119,Z1119⟩,⟨Z1931,(R Z5532 u106 106),Z1931,Z1931⟩,⟨Z2753,Z6430,Z2753,Z2753⟩⟩,⟨⟨Z532,Z3827,Z7706,Z532⟩,⟨(R u121 Z1271 121),(R Z4854 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5655,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6713,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z713,Z4116,Z713,Z713⟩,⟨Z1470,Z5034,Z1470,Z1470⟩,⟨Z2321,Z5855,Z2321,Z2321⟩,⟨Z3087,Z6908,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u117 Z3149 117) 121),Z6976,(R u1 Z10 1)⟩,⟨(R (R Z755 u77 77) u111 111),(R (R Z4201 u32 32) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1519,Z5130,Z1519,Z1519⟩,⟨Z2415,Z5986,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z172 68),Z3428,(R Z7224 u111 111),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R (R Z4450 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,Z5412,Z1805,Z1805⟩,⟨Z2674,(R Z6251 u77 77),Z2674,Z2674⟩⟩,⟨⟨Z358,Z3651,(R Z7509 u111 111),Z358⟩,⟨Z1151,(R (R Z4741 u78 78) u106 106),Z1151,Z1151⟩,⟨Z1977,(R (R Z5599 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2789 117),Z6501,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3875,(R Z7834 u111 111),(R u68 Z581 68)⟩,⟨Z1328,(R Z4889 u78 78),Z1328,Z1328⟩,⟨(R u46 Z2154 46),Z5702,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2945 121),Z6757,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3244 128),(R Z7056 u77 77),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4309,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1569,(R (R Z5238 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6054,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3498,(R Z7298 u77 77),Z228⟩,⟨(R u53 Z1041 53),(R (R Z4467 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1837 4),(R Z5445 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2710,Z6306,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R Z7594 u111 111),(R u1 Z398 1)⟩,⟨Z1181,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1181,Z1181⟩,⟨Z2016,(R (R Z5619 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u117 Z2836 117),Z6570,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z653,(R Z3982 u78 78),Z653,Z653⟩,⟨Z1358,Z4951,Z1358,Z1358⟩,⟨Z2224,Z5751,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6783,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3323,Z7096,(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,(R Z4359 u91 91),Z903,Z903⟩,⟨(R u65 Z1694 65),(R Z5313 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6126,Z2602,Z2602⟩⟩,⟨⟨Z289,Z3548,(R Z7351 u77 77),Z289⟩,⟨Z1093,(R Z4556 u106 106),Z1093,Z1093⟩,⟨(R u117 Z1900 117),(R Z5508 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6374,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3789,(R Z7649 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1229 u96 96),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u48 48),(R (R Z5642 u32 32) u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2897,(R Z6641 u111 111),Z2897,Z2897⟩⟩,⟨⟨Z669,(R Z4063 u91 91),Z669,Z669⟩,⟨Z1435,Z4993,Z1435,Z1435⟩,⟨(R Z2268 u48 48),(R Z5783 u106 106),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3036 121),(R Z6860 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3384,(R Z7160 u111 111),(R u4 Z155 4)⟩,⟨Z956,(R (R Z4422 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1762 u106 106),(R Z5353 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2648,Z6196,Z2648,Z2648⟩⟩,⟨⟨Z328,Z3594,(R Z7441 u111 111),Z328⟩,⟨Z1123,Z4683,Z1123,Z1123⟩,⟨(R u46 Z1939 46),(R Z5547 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2757 53),Z6449,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3832,Z7718,(R Z544 u91 91)⟩,⟨Z1290,(R Z4858 u78 78),Z1290,Z1290⟩,⟨(R u57 Z2093 57),(R Z5664 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2927 57),(R Z6728 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z717,(R (R Z4139 u32 32) u96 96),Z717,Z717⟩,⟨Z1474,Z5055,Z1474,Z1474⟩,⟨(R (R Z2346 u77 77) u110 110),Z5866,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨(R u128 Z3091 128),(R Z6920 u77 77),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3197 128),Z6987,(R u1 Z14 1)⟩,⟨(R Z780 u48 48),Z4212,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1535,Z5168,Z1535,Z1535⟩,⟨Z2419,Z6002,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z176 1),Z3446,Z7242,(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),(R (R Z4455 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1815,Z1815⟩,⟨Z2690,(R Z6260 u77 77),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z367 68),Z3689,(R Z7528 u111 111),(R u68 Z367 68)⟩,⟨Z1161,(R Z4748 u78 78),Z1161,Z1161⟩,⟨Z1986,(R (R Z5605 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z6514,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3880,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1335,(R Z4894 u78 78),Z1335,Z1335⟩,⟨Z2193,(R Z5715 u106 106),Z2193,Z2193⟩,⟨(R u57 Z2949 57),Z6762,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u112 Z3293 112) 128),(R Z7063 u77 77),(R u65 Z34 65)⟩,⟨Z864,(R (R (R Z4318 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨Z1594,(R (R Z5245 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6068,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z250,Z3505,(R (R Z7317 u77 77) u111 111),Z250⟩,⟨(R u117 Z1058 117),Z4480,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z5462 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2716,Z6318,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z422 65),Z3739,(R Z7620 u111 111),(R u65 Z422 65)⟩,⟨Z1192,(R (R Z4812 u78 78) u91 91),Z1192,Z1192⟩,⟨Z2026,(R (R Z5623 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u117 Z2846 117),(R Z6589 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z657,(R (R Z3990 u78 78) u91 91),Z657,Z657⟩,⟨Z1367,(R (R Z4966 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2236 u111 111),(R Z5758 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),(R Z6803 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3341,(R Z7115 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z914,(R (R Z4370 u32 32) u96 96),Z914,Z914⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨Z2608,Z6146,Z2608,Z2608⟩⟩,⟨⟨Z302,Z3570,(R (R Z7380 u77 77) u111 111),Z302⟩,⟨Z1107,(R Z4572 u106 106),Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z6394,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3797,(R Z7670 u111 111),Z493⟩,⟨(R Z1233 u96 96),(R Z4843 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2061 112),(R (R Z5646 u32 32) u96 96),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u128 Z2902 128),Z6646,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5012 u106 106),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2278,Z5795,Z2278,Z2278⟩,⟨Z3072,(R Z6885 u77 77),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3390,(R Z7177 u77 77),(R u68 Z160 68)⟩,⟨(R Z968 u91 91),(R (R Z4428 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1770,(R Z5378 u106 106),Z1770,Z1770⟩,⟨Z2660,Z6210,Z2660,Z2660⟩⟩,⟨⟨Z333,Z3620,(R Z7465 u111 111),Z333⟩,⟨Z1127,Z4692,Z1127,Z1127⟩,⟨Z1954,Z5585,Z1954,Z1954⟩,⟨(R u53 Z2761 53),Z6455,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3839,(R Z7745 u111 111),(R u4 Z551 4)⟩,⟨Z1304,(R (R Z4863 u78 78) u106 106),Z1304,Z1304⟩,⟨(R u121 Z2125 121),(R Z5669 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6736,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z721,Z4167,Z721,Z721⟩,⟨(R Z1497 u77 77),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u46 Z2355 46),Z5923,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u128 Z3095 128),(R Z6927 u77 77),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3230,(R Z7024 u111 111),(R u1 Z18 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z4255 u91 91),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5214 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2425 u48 48),Z6022,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3471,(R Z7269 u111 111),(R u1 Z192 1)⟩,⟨(R u68 Z1013 68),(R (R Z4459 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R Z6274 u77 77),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z377 68),Z3696,(R Z7558 u111 111),(R u68 Z377 68)⟩,⟨Z1172,(R Z4773 u78 78),Z1172,Z1172⟩,⟨Z1999,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1999,Z1999⟩,⟨(R u53 Z2818 53),Z6534,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z603,Z3884,Z603,Z603⟩,⟨Z1339,(R Z4899 u78 78),Z1339,Z1339⟩,⟨Z2198,Z5722,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6769 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 Z3301 128),Z7072,(R u4 (R u1 Z38 1) 4)⟩,⟨Z885,(R Z4328 u91 91),Z885,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),Z5266,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2580,Z6082,Z2580,Z2580⟩⟩,⟨⟨Z264,Z3531,(R Z7332 u77 77),Z264⟩,⟨(R u117 Z1065 117),Z4499,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z5473 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z6338 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3756,Z7637,Z440⟩,⟨Z1205,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1205,Z1205⟩,⟨Z2030,(R (R Z5628 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1398,(R (R Z4982 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2240 u111 111),(R Z5764 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3011 57),Z6820,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3355,Z7122,(R u4 Z144 4)⟩,⟨Z926,Z4379,Z926,Z926⟩,⟨Z1729,(R (R Z5343 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2613,Z6162,Z2613,Z2613⟩⟩,⟨⟨Z307,Z3581,(R Z7408 u111 111),Z307⟩,⟨Z1114,(R Z4582 u106 106),Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R (R Z5517 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6414,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,Z3803,(R Z7685 u111 111),Z517⟩,⟨(R u57 Z1244 57),(R (R Z4849 u78 78) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2071 112),(R (R Z5650 u32 32) u96 96),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2908,(R Z6678 u111 111),Z2908,Z2908⟩⟩,⟨⟨Z709,Z4092,Z709,Z709⟩,⟨Z1447,Z5027,Z1447,Z1447⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3076,(R Z6901 u77 77),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3415,(R (R Z7185 u77 77) u111 111),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,Z5394,Z1788,Z1788⟩,⟨Z2665,Z6226,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3637,(R Z7480 u111 111),(R u4 Z340 4)⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨Z1966,(R (R Z5590 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u117 Z2781 117),Z6466,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3859,(R Z7773 u111 111),(R u4 Z560 4)⟩,⟨Z1311,(R (R Z4867 u78 78) u106 106),Z1311,Z1311⟩,⟨(R u46 Z2137 46),Z5681,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2936 121),Z6743,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z725,Z4179,Z725,Z725⟩,⟨Z1505,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨(R u46 Z2365 46),Z5962,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3102,Z6935,Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u117 Z3136 117) 121),Z6944,(R u1 Z7 1)⟩,⟨Z748,(R Z4195 u91 91),Z748,Z748⟩,⟨Z1510,(R (R Z5124 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2412,Z5981,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z169 68),Z3424,(R Z7199 u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R (R Z4438 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1799,Z5408,Z1799,Z1799⟩,⟨Z2671,(R Z6246 u77 77),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3645,Z7502,(R u4 Z351 4)⟩,⟨Z1141,(R Z4737 u78 78),Z1141,Z1141⟩,⟨(R Z1974 u110 110),(R (R Z5596 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2786 117),Z6486,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3868,(R Z7805 u111 111),(R u68 Z574 68)⟩,⟨Z1320,(R Z4878 u78 78),Z1320,Z1320⟩,⟨(R u46 Z2147 46),Z5695,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2942 121),Z6754,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3235 u64 64),Z7043,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1565,(R (R Z5235 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6042,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3491,(R Z7295 u77 77),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R (R Z4464 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,Z6298,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z392 1),Z3727,Z7579,(R u1 Z392 1)⟩,⟨Z1178,(R (R Z4799 u78 78) u91 91),Z1178,Z1178⟩,⟨Z2007,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2007,Z2007⟩,⟨(R u117 Z2833 117),(R Z6557 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z621,Z3959,Z621,Z621⟩,⟨Z1349,(R Z4937 u91 91),Z1349,Z1349⟩,⟨Z2215,Z5731,Z2215,Z2215⟩,⟨(R u121 Z2976 121),(R (R Z6776 u77 77) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3317,Z7087,(R u68 (R u65 Z65 65) 68)⟩,⟨Z897,(R Z4354 u91 91),Z897,Z897⟩,⟨(R u1 Z1666 1),Z5303,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z6114,Z2599,Z2599⟩⟩,⟨⟨(R Z279 u78 78),Z3545,(R Z7347 u77 77),(R Z279 u78 78)⟩,⟨Z1087,Z4539,Z1087,Z1087⟩,⟨(R u53 Z1874 53),(R Z5494 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z6362,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z464,Z3780,Z7645,Z464⟩,⟨Z1212,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1212,Z1212⟩,⟨(R Z2052 u48 48),(R (R Z5639 u32 32) u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u128 Z2893 128),Z6622,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z666,(R Z4042 u78 78),Z666,Z666⟩,⟨Z1418,(R (R Z4988 u32 32) u96 96),Z1418,Z1418⟩,⟨(R Z2264 u48 48),(R Z5776 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3026 121),(R Z6845 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3376,Z7135,(R u4 Z152 4)⟩,⟨Z942,Z4407,Z942,Z942⟩,⟨Z1750,(R (R Z5349 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2645,Z6182,Z2645,Z2645⟩⟩,⟨⟨Z322,Z3589,(R Z7431 u111 111),Z322⟩,⟨Z1120,Z4679,Z1120,Z1120⟩,⟨(R u46 Z1935 46),Z5534,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2754 53),(R Z6438 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3828,Z7707,(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R Z4855 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5659,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),Z6714,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z714,Z4118,Z714,Z714⟩,⟨Z1471,Z5035,Z1471,Z1471⟩,⟨(R (R Z2342 u110 110) u111 111),Z5858,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3088,(R Z6914 u111 111),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3158,(R Z6979 u111 111),(R u1 Z11 1)⟩,⟨(R (R Z757 u77 77) u111 111),(R (R Z4202 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1520,Z5134,Z1520,Z1520⟩,⟨Z2416,Z5990,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z173 68),Z3430,Z7228,(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R (R Z4451 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1808,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1808,Z1808⟩,⟨Z2677,(R Z6254 u77 77),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z361 68),Z3675,Z7510,(R u68 Z361 68)⟩,⟨Z1155,(R Z4742 u78 78),Z1155,Z1155⟩,⟨Z1978,(R (R Z5600 u32 32) u96 96),Z1978,Z1978⟩,⟨Z2805,Z6502,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z583 68),Z3876,(R Z7840 u111 111),(R u68 Z583 68)⟩,⟨Z1329,(R Z4890 u78 78),Z1329,Z1329⟩,⟨Z2160,(R Z5708 u106 106),Z2160,Z2160⟩,⟨Z2946,Z6758,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3246 128),(R Z7057 u77 77),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4314 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1571,(R (R Z5239 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6058,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z243,Z3500,(R Z7302 u77 77),Z243⟩,⟨(R u53 Z1043 53),(R (R Z4468 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),(R (R Z5454 u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2713,Z6310,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z405 1),Z3735,(R Z7602 u111 111),(R u1 Z405 1)⟩,⟨Z1182,(R (R Z4804 u78 78) u91 91),Z1182,Z1182⟩,⟨Z2022,(R (R Z5620 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u117 Z2843 117),Z6574,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z654,(R Z3986 u78 78),Z654,Z654⟩,⟨Z1363,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨Z2225,Z5752,Z2225,Z2225⟩,⟨(R Z2998 u106 106),(R Z6790 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3327,(R Z7104 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z908,(R Z4362 u91 91),Z908,Z908⟩,⟨(R u65 Z1698 65),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6130,Z2605,Z2605⟩⟩,⟨⟨Z290,Z3550,(R (R Z7359 u77 77) u111 111),Z290⟩,⟨Z1098,(R Z4566 u106 106),Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6378,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3792,Z7650,(R Z490 u106 106)⟩,⟨(R Z1230 u96 96),(R Z4838 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2056 u48 48),(R (R Z5643 u32 32) u96 96),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2898,(R Z6642 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4069 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1436,Z4994,Z1436,Z1436⟩,⟨(R u112 Z2274 112),Z5790,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3037 121),(R Z6866 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3385,(R Z7164 u111 111),(R u4 Z156 4)⟩,⟨(R Z964 u91 91),(R (R Z4423 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1763 u106 106),Z5355,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z6200,Z2649,Z2649⟩⟩,⟨⟨Z329,Z3595,(R Z7450 u111 111),Z329⟩,⟨Z1124,Z4684,Z1124,Z1124⟩,⟨(R u46 Z1942 46),(R Z5548 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3833,(R Z7720 u111 111),(R Z545 u91 91)⟩,⟨Z1299,(R (R Z4859 u78 78) u106 106),Z1299,Z1299⟩,⟨(R u57 Z2095 57),(R Z5666 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z6731,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z718,(R (R Z4140 u32 32) u96 96),Z718,Z718⟩,⟨Z1475,Z5056,Z1475,Z1475⟩,⟨(R (R Z2347 u77 77) u111 111),Z5869,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3092,(R Z6921 u77 77),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3199 128),(R Z6989 u111 111),(R u1 Z15 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z4214 u106 106),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1544,(R (R Z5195 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2420,Z6006,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z180 1),Z3464,(R Z7245 u111 111),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R (R Z4456 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1816,Z1816⟩,⟨Z2691,(R Z6262 u77 77),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z371 68),Z3690,(R Z7536 u111 111),(R u68 Z371 68)⟩,⟨Z1163,(R Z4750 u78 78),Z1163,Z1163⟩,⟨Z1990,(R (R Z5606 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u53 Z2809 53),(R Z6521 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3881,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1336,(R Z4895 u78 78),Z1336,Z1336⟩,⟨Z2194,Z5717,Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R Z6764 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3295 128),(R (R Z7065 u77 77) u111 111),Z35⟩,⟨Z869,(R (R (R Z4319 u32 32) u91 91) u96 96),Z869,Z869⟩,⟨Z1595,(R (R Z5246 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2560,Z6070,Z2560,Z2560⟩⟩,⟨⟨Z251,Z3506,(R Z7320 u77 77),Z251⟩,⟨(R u117 Z1059 117),Z4491,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R (R Z5464 u91 91) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,Z6322,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z427 65),Z3741,Z7633,(R u65 Z427 65)⟩,⟨Z1195,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1195,Z1195⟩,⟨(R Z2027 u111 111),(R (R Z5624 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2847 117),(R Z6590 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z658,(R (R Z3991 u78 78) u91 91),Z658,Z658⟩,⟨Z1394,(R (R Z4979 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2237 u111 111),(R Z5759 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),(R Z6815 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3351,Z7118,(R u68 (R u65 Z117 65) 68)⟩,⟨Z915,(R (R Z4371 u32 32) u96 96),Z915,Z915⟩,⟨Z1723,(R (R Z5340 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2609,Z6150,Z2609,Z2609⟩⟩,⟨⟨Z303,Z3575,(R (R Z7385 u77 77) u111 111),Z303⟩,⟨Z1108,(R Z4574 u106 106),Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),Z6402,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z512,Z3799,Z7671,Z512⟩,⟨(R Z1234 u96 96),(R Z4846 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2064 112),(R (R Z5647 u32 32) u96 96),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u128 Z2903 128),Z6654,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z706,(R Z4084 u106 106),Z706,Z706⟩,⟨(R Z1444 u91 91),(R Z5013 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 Z2285 112),Z5809,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3073 u64 64),Z6886,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3393,(R Z7178 u77 77),(R u68 Z161 68)⟩,⟨(R Z969 u91 91),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1771,(R Z5379 u106 106),Z1771,Z1771⟩,⟨Z2661,Z6214,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3632,(R Z7471 u111 111),Z334⟩,⟨Z1128,Z4694,Z1128,Z1128⟩,⟨Z1957,(R (R Z5587 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2762 53),Z6456,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3841,(R Z7751 u111 111),(R u4 Z554 4)⟩,⟨Z1305,(R (R Z4864 u78 78) u106 106),Z1305,Z1305⟩,⟨(R u121 Z2126 121),(R Z5670 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6737,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z722,Z4171,Z722,Z722⟩,⟨(R Z1498 u77 77),(R (R Z5102 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u46 Z2356 46),Z5947,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u128 Z3096 128),(R (R Z6929 u77 77) u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R Z7028 u111 111),(R u65 Z21 65)⟩,⟨(R u112 Z791 112),(R (R Z4262 u32 32) u96 96),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1551 u78 78),(R Z5217 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6030,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u1 Z193 1),Z3472,(R Z7275 u111 111),(R u1 Z193 1)⟩,⟨(R u68 Z1015 68),(R (R Z4460 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,(R (R Z6282 u77 77) u111 111),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z378 68),Z3710,Z7567,(R u68 Z378 68)⟩,⟨Z1174,(R (R Z4784 u78 78) u91 91),Z1174,Z1174⟩,⟨Z2001,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2001,Z2001⟩,⟨(R u53 Z2819 53),Z6538,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,⟨Z1340,(R Z4901 u78 78),Z1340,Z1340⟩,⟨Z2200,Z5723,Z2200,Z2200⟩,⟨(R u57 Z2954 57),(R Z6771 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 (R u112 Z3302 112) 128),Z7077,(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,(R (R Z4330 u91 91) u106 106),Z887,Z887⟩,⟨(R (R Z1602 u91 91) u96 96),Z5267,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2581,(R Z6090 u111 111),Z2581,Z2581⟩⟩,⟨⟨Z270,Z3534,(R Z7333 u77 77),Z270⟩,⟨(R u117 Z1067 117),Z4504,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z5476 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R Z6340 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z452,Z3757,(R Z7640 u111 111),Z452⟩,⟨(R Z1207 u32 32),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R (R Z5629 u32 32) u96 96),Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z6606,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u46 Z662 46),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1403,(R (R Z4983 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2241 u111 111),(R Z5765 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3012 57),(R Z6826 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3357,Z7123,(R u4 Z145 4)⟩,⟨Z935,(R Z4382 u106 106),Z935,Z935⟩,⟨Z1734,(R (R Z5344 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2623,(R Z6170 u77 77),Z2623,Z2623⟩⟩,⟨⟨Z315,Z3582,(R Z7420 u111 111),Z315⟩,⟨Z1115,Z4600,Z1115,Z1115⟩,⟨Z1919,(R (R Z5518 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u117 Z2748 117),Z6418,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z520,Z3806,(R Z7694 u111 111),Z520⟩,⟨(R u57 Z1248 57),(R Z4850 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2072,(R (R Z5651 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u57 Z2914 57),(R Z6680 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z710,Z4107,Z710,Z710⟩,⟨Z1450,Z5028,Z1450,Z1450⟩,⟨(R u46 Z2299 46),Z5836,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u128 Z3083 128),Z6902,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3417,(R Z7186 u77 77),(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R (R Z4433 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,Z5403,Z1789,Z1789⟩,⟨Z2666,(R Z6234 u77 77),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z341 4),Z3639,(R Z7486 u111 111),(R u4 Z341 4)⟩,⟨Z1134,Z4719,Z1134,Z1134⟩,⟨Z1969,(R (R Z5592 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u117 Z2782 117),Z6470,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3860,(R Z7779 u111 111),(R u4 Z561 4)⟩,⟨Z1313,(R Z4868 u78 78),Z1313,Z1313⟩,⟨Z2138,Z5683,Z2138,Z2138⟩,⟨(R u121 Z2937 121),(R Z6745 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z730,Z4183,Z730,Z730⟩,⟨Z1506,(R (R Z5118 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u46 Z2366 46),(R Z5966 u77 77),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6937,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3142 117) 121),Z6971,(R u1 Z8 1)⟩,⟨(R (R Z753 u77 77) u111 111),Z4198,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1517,(R (R Z5125 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2413,Z5982,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z170 68),Z3425,Z7200,(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R (R Z4439 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,Z5409,Z1802,Z1802⟩,⟨Z2672,(R Z6249 u77 77),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z352 4),Z3647,Z7503,(R u4 Z352 4)⟩,⟨Z1146,(R (R (R Z4738 u32 32) u78 78) u96 96),Z1146,Z1146⟩,⟨(R Z1975 u110 110),(R (R Z5597 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2787 117),Z6494,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3873,(R Z7809 u111 111),(R u68 Z577 68)⟩,⟨Z1325,(R Z4881 u78 78),Z1325,Z1325⟩,⟨(R u46 Z2149 46),Z5698,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2943 121),Z6755,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,(R Z7050 u111 111),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z4298,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1566,(R (R Z5236 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2507,Z6046,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z214 65),Z3493,(R Z7296 u77 77),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R (R Z4465 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2707,Z6302,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z395 1),Z3729,Z7580,(R u1 Z395 1)⟩,⟨Z1179,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1179,Z1179⟩,⟨Z2010,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2010,Z2010⟩,⟨(R u117 Z2834 117),(R Z6558 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z622,Z3971,Z622,Z622⟩,⟨Z1350,Z4938,Z1350,Z1350⟩,⟨Z2219,Z5738,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z6781,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R Z7092 u111 111),Z88⟩,⟨Z899,(R Z4355 u91 91),Z899,Z899⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,Z6118,Z2600,Z2600⟩⟩,⟨⟨(R Z280 u78 78),Z3546,(R Z7348 u77 77),(R Z280 u78 78)⟩,⟨Z1088,Z4544,Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R Z5495 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z6366,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z466,Z3784,Z7646,Z466⟩,⟨Z1215,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1215,Z1215⟩,⟨Z2053,(R (R Z5640 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u128 Z2894 128),Z6630,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4047 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1419 u32 32),(R (R Z4989 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2266,(R Z5779 u106 106),Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z6846,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3380,(R Z7142 u111 111),(R u4 Z153 4)⟩,⟨Z947,Z4414,Z947,Z947⟩,⟨(R Z1760 u106 106),(R (R Z5350 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,Z6186,Z2646,Z2646⟩⟩,⟨⟨Z323,Z3591,Z7438,Z323⟩,⟨Z1121,Z4680,Z1121,Z1121⟩,⟨Z1937,(R Z5542 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z6440 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z541,Z3829,(R Z7709 u111 111),Z541⟩,⟨(R u121 Z1280 121),(R Z4856 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R Z6715 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z715,Z4120,Z715,Z715⟩,⟨Z1472,Z5042,Z1472,Z1472⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z5860,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨(R u128 Z3089 128),(R Z6917 u77 77),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u46 Z3177 46),Z6980,(R u1 Z12 1)⟩,⟨Z758,(R (R Z4203 u32 32) u96 96),Z758,Z758⟩,⟨Z1531,Z5146,Z1531,Z1531⟩,⟨Z2417,Z5994,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z174 68),Z3441,(R Z7235 u111 111),(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),(R (R Z4452 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,(R Z5422 u91 91),Z1813,Z1813⟩,⟨Z2680,(R Z6256 u77 77),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z365 68),Z3683,Z7514,(R u68 Z365 68)⟩,⟨Z1158,(R Z4743 u78 78),Z1158,Z1158⟩,⟨Z1982,(R (R Z5603 u32 32) u96 96),Z1982,Z1982⟩,⟨Z2806,Z6506,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),Z3877,(R Z7846 u111 111),(R u68 Z586 68)⟩,⟨Z1330,(R Z4891 u78 78),Z1330,Z1330⟩,⟨Z2189,(R Z5709 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6759,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3263 u111 111),(R Z7058 u77 77),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4315 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1572,(R (R Z5243 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z248,Z3501,(R (R Z7304 u77 77) u111 111),Z248⟩,⟨(R u117 Z1053 117),Z4472,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z5455 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2714,Z6314,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z415 65),Z3737,(R Z7609 u111 111),(R u65 Z415 65)⟩,⟨Z1186,(R (R Z4810 u78 78) u91 91),Z1186,Z1186⟩,⟨(R Z2024 u111 111),(R (R Z5621 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2844 117),Z6578,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,(R Z3987 u78 78),Z655,Z655⟩,⟨Z1364,(R Z4960 u91 91),Z1364,Z1364⟩,⟨Z2230,(R Z5753 u106 106),Z2230,Z2230⟩,⟨Z2999,Z6791,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3331,Z7107,(R u4 (R u1 Z92 1) 4)⟩,⟨Z911,(R Z4366 u91 91),Z911,Z911⟩,⟨(R u65 Z1700 65),(R Z5325 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,Z6138,Z2606,Z2606⟩⟩,⟨⟨Z291,Z3551,(R (R Z7367 u77 77) u111 111),Z291⟩,⟨Z1100,(R Z4568 u106 106),Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R (R Z5510 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z6382,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3794,(R Z7657 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1231,(R (R Z4839 u78 78) u106 106),Z1231,Z1231⟩,⟨(R u112 Z2058 112),(R (R Z5644 u32 32) u96 96),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u128 Z2900 128),(R Z6643 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4071 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5010,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2275 112),Z5793,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3039 121),(R Z6871 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3386,(R Z7173 u77 77),(R u4 Z157 4)⟩,⟨Z966,(R (R Z4424 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1764 u106 106),Z5359,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z6202,Z2658,Z2658⟩⟩,⟨⟨Z330,Z3596,Z7451,Z330⟩,⟨Z1125,Z4688,Z1125,Z1125⟩,⟨Z1947,Z5555,Z1947,Z1947⟩,⟨(R u53 Z2759 53),Z6453,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,Z3835,(R Z7724 u111 111),Z546⟩,⟨Z1300,(R (R Z4860 u78 78) u106 106),Z1300,Z1300⟩,⟨(R u121 Z2121 121),(R Z5667 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R Z6732 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z719,Z4143,Z719,Z719⟩,⟨Z1495,(R (R Z5060 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2353 46),Z5899,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3093,(R Z6922 u77 77),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3209 u110 110),(R Z7006 u111 111),(R u1 Z16 1)⟩,⟨(R (R Z782 u32 32) u48 48),Z4251,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5202,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2421,Z6010,Z2421,Z2421⟩⟩,⟨⟨(R u1 Z186 1),Z3469,(R Z7254 u111 111),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),(R (R Z4457 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1817,Z1817⟩,⟨Z2692,(R Z6266 u77 77),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z372 68),Z3691,(R Z7543 u111 111),(R u68 Z372 68)⟩,⟨Z1167,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1167,Z1167⟩,⟨Z1995,(R (R Z5607 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u53 Z2810 53),(R Z6522 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3882,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1337,(R Z4896 u78 78),Z1337,Z1337⟩,⟨Z2195,Z5719,Z2195,Z2195⟩,⟨(R u57 Z2951 57),(R Z6767 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 (R u112 Z3296 112) 128),Z7070,(R u4 (R u1 Z36 1) 4)⟩,⟨Z879,(R Z4322 u91 91),Z879,Z879⟩,⟨Z1599,Z5256,Z1599,Z1599⟩,⟨Z2576,Z6074,Z2576,Z2576⟩⟩,⟨⟨Z253,Z3527,(R Z7323 u77 77),Z253⟩,⟨(R u117 Z1062 117),Z4492,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R (R Z5465 u91 91) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2718,Z6326,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z428 65),Z3749,Z7634,(R u65 Z428 65)⟩,⟨Z1198,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1198,Z1198⟩,⟨(R Z2028 u111 111),(R (R Z5626 u32 32) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2848 117),(R Z6592 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u46 Z659 46),(R Z3994 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1396,(R (R Z4980 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2238 u111 111),(R Z5762 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3003 57),Z6818,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3352,Z7119,(R u68 (R u65 Z118 65) 68)⟩,⟨Z916,Z4374,Z916,Z916⟩,⟨Z1724,(R (R Z5341 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2610,(R Z6158 u111 111),Z2610,Z2610⟩⟩,⟨⟨Z304,Z3577,(R (R Z7389 u77 77) u111 111),Z304⟩,⟨Z1110,(R Z4576 u106 106),Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6406,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z514,Z3800,(R Z7675 u111 111),Z514⟩,⟨(R u57 Z1239 57),(R Z4847 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2065 112),(R (R Z5648 u32 32) u96 96),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2904,(R Z6662 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z707,Z4088,Z707,Z707⟩,⟨(R (R Z1445 u91 91) u96 96),Z5021,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2287 112),Z5815,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3074 u64 64),Z6890,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3412,(R Z7179 u77 77),(R u68 Z162 68)⟩,⟨Z970,(R (R (R Z4430 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨Z1782,Z5384,Z1782,Z1782⟩,⟨Z2662,(R Z6222 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z335 4),Z3633,(R Z7476 u111 111),(R u4 Z335 4)⟩,⟨Z1129,Z4695,Z1129,Z1129⟩,⟨Z1962,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1962,Z1962⟩,⟨(R u53 Z2763 53),Z6458,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3854,(R Z7756 u111 111),(R u4 Z555 4)⟩,⟨Z1306,(R (R Z4865 u78 78) u106 106),Z1306,Z1306⟩,⟨(R u121 Z2128 121),Z5672,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6738,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z723,Z4174,Z723,Z723⟩,⟨(R Z1499 u77 77),(R (R Z5115 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u46 Z2357 46),Z5954,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u128 Z3097 128),(R Z6930 u77 77),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R Z7034 u111 111),(R u65 Z22 65)⟩,⟨(R u112 Z793 112),(R (R Z4263 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5220 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),Z6034,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3475,(R Z7280 u111 111),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R (R Z4461 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,(R (R Z6284 u77 77) u111 111),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z379 68),Z3719,Z7568,(R u68 Z379 68)⟩,⟨Z1175,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1175,Z1175⟩,⟨Z2002,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2002,Z2002⟩,⟨(R u53 Z2820 53),Z6542,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z615,Z3886,Z615,Z615⟩,⟨Z1343,(R Z4903 u78 78),Z1343,Z1343⟩,⟨Z2207,Z5724,Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R Z6772 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 (R u112 Z3304 112) 128),(R Z7079 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R Z4338 u91 91),Z888,Z888⟩,⟨(R Z1603 u96 96),Z5288,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2582,Z6094,Z2582,Z2582⟩⟩,⟨⟨(R Z275 u78 78),Z3536,(R (R Z7340 u77 77) u111 111),(R Z275 u78 78)⟩,⟨(R u117 Z1069 117),Z4520,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z5477 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z6342,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z459,Z3775,Z7641,Z459⟩,⟨(R Z1208 u32 32),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2036,(R (R Z5630 u32 32) u96 96),Z2036,Z2036⟩,⟨(R Z2881 u64 64),Z6610,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z663,(R (R (R Z4000 u32 32) u78 78) u96 96),Z663,Z663⟩,⟨Z1404,(R (R Z4985 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2242,(R Z5766 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6831,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3359,(R Z7125 u111 111),(R u4 Z146 4)⟩,⟨Z938,Z4386,Z938,Z938⟩,⟨Z1735,(R (R Z5346 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2634,(R Z6172 u77 77),Z2634,Z2634⟩⟩,⟨⟨Z316,Z3583,Z7423,Z316⟩,⟨Z1116,Z4608,Z1116,Z1116⟩,⟨Z1924,(R (R Z5519 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z6422,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z523,Z3823,Z7695,Z523⟩,⟨(R u121 Z1268 121),(R Z4851 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2076 112),(R (R Z5652 u32 32) u96 96),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2916 57),Z6682,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z711,Z4112,Z711,Z711⟩,⟨Z1459,Z5030,Z1459,Z1459⟩,⟨Z2308,Z5837,Z2308,Z2308⟩,⟨(R u128 Z3084 128),Z6906,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3418,Z7191,(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R (R Z4434 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1790,Z5404,Z1790,Z1790⟩,⟨Z2667,(R Z6236 u77 77),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z345 4),Z3641,Z7490,(R u4 Z345 4)⟩,⟨Z1135,Z4722,Z1135,Z1135⟩,⟨(R Z1971 u110 110),(R (R Z5593 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2783 117),Z6474,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3861,(R Z7784 u111 111),(R u4 Z563 4)⟩,⟨Z1315,(R Z4874 u78 78),Z1315,Z1315⟩,⟨Z2140,Z5685,Z2140,Z2140⟩,⟨(R u121 Z2938 121),Z6751,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z736,Z4187,Z736,Z736⟩,⟨Z1507,(R (R Z5119 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u46 Z2367 46),Z5970,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6940,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33987 ok33987)
