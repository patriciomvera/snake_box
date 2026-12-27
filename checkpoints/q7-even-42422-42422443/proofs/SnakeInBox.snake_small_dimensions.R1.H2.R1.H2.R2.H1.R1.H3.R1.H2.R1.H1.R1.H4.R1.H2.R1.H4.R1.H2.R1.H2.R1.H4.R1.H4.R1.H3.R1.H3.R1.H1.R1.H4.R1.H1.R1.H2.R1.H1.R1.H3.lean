import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s18941 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1135006070465789980) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 9371954909019137376334) (lf 12550758563) (lf 12550758563)) (lf 6107619411) (lf 8523817079)) (node (node (lf 10403029131) (lf 9150422824656682041388) (lf 10403029131) (lf 10403029131)) (node (lf 3825639461) (lf 9298240002412830916708) (lf 3825639461) (lf 3825639461)) (lf 123160135155916) (lf 3211535)) (node (node (lf 1237015) (lf 8412553066105004310580) (lf 1237015) (lf 1237015)) (node (lf 12349472928) (lf 1044959922616074328) (lf 12349472928) (lf 12349472928)) (lf 128108608659657) (lf 3391845)) (node (node (lf 1297089471455658008) (lf 123157785346106) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14698504331) (lf 96767358402586) (lf 14698504331) (lf 14698504331)) (lf 8523751535) (lf 12080021511))) (node (node (node (lf 106501) (lf 981897974504865820) (lf 106501) (lf 106501)) (node (lf 1062944631225090188) (lf 125358956118106) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215052822) (lf 66527500640313)) (node (node (lf 9961593089371192508422) (lf 8043744281021662281772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12013854871) (lf 1022408384273760268) (lf 12013854871) (lf 12013854871)) (lf 53332690018385) (lf 3178785)) (node (node (lf 5972893717) (lf 8855364995867386429492) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878649892996) (lf 738667311011233804) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9150666052579047833768) (lf 3424627)) (node (node (lf 1351717) (lf 9298140900131284402234) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 10738188320) (lf 1695823) (lf 1695823)) (lf 17114718415) (lf 1135009369000722437))) (node (node (node (lf 139271) (lf 1144031961552699420) (lf 139271) (lf 139271)) (node (lf 1071952929991475342) (lf 139653278580836) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 66526963769369) (lf 2072827)) (node (node (lf 5436088337) (lf 8855247898978539700270) (lf 5436088337) (lf 5436088337)) (node (lf 2039993) (lf 15234924564) (lf 2039993) (lf 2039993)) (lf 1876195) (lf 3162431)) (node (node (lf 10404224881745549475850) (lf 9371909858729212428340) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8486466157489772093574) (lf 96766553096206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958115) (lf 3359103)) (node (node (lf 11745419427) (lf 8043744298613848326220) (lf 11745419427) (lf 11745419427)) (node (lf 62127843434573) (lf 108863462883376) (lf 62127843434573) (lf 62127843434573)) (lf 958563) (lf 16912449541))) (node (node (node (lf 1187973) (lf 1144052852273938460) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 9298194958719975735382) (lf 16174686353) (lf 16174686353)) (lf 12765696389844703002698) (lf 115457101795695841518534718)) (node (node (lf 10134659219) (lf 138550143057966) (lf 10134659219) (lf 10134659219)) (node (lf 8389091381) (lf 1022418281489170468) (lf 8389091381) (lf 8389091381)) (lf 131407143297191) (lf 3342673)) (node (node (lf 2214830101) (lf 9298276004821570879540) (lf 2214830101) (lf 2214830101)) (node (lf 14564270277) (lf 90169885884436) (lf 14564270277) (lf 14564270277)) (lf 7315693613) (lf 138547391594524)) (node (node (lf 12416524453) (lf 123159127523406) (lf 12416524453) (lf 12416524453)) (node (lf 123709085573265) (lf 118761215164496) (lf 123709085573265) (lf 123709085573265)) (lf 1859763) (lf 11543085084)))) (node (node (node (node (lf 1335429) (lf 1008908577555300380) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 9298276019115222040654) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 8523800663)) (node (node (lf 11476885643) (lf 8043699245025388494892) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740197) (lf 9298276032309361573990) (lf 101716973740197) (lf 101716973740197)) (lf 138553499295948) (lf 3195157)) (node (node (lf 1252047976952643590) (lf 9371783757939645825076) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 13624713411) (lf 1859678) (lf 13624713411) (lf 13624713411)) (lf 132506789404841) (lf 3408231)) (node (node (lf 1319065) (lf 136351925076026) (lf 1319065) (lf 1319065)) (node (lf 12248998395249496195084) (lf 120956614590490) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449927759) (lf 1026919680013271092))) (node (node (node (lf 1155205) (lf 14630469660) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 138553095848026) (lf 34637904994343) (lf 34637904994343)) (lf 118211661586583) (lf 136905641238745)) (node (node (lf 13892706443) (lf 9150566939844758159404) (lf 13892706443) (lf 13892706443)) (node (lf 135252279705750) (lf 124803965763596) (lf 135252279705750) (lf 135252279705750)) (lf 1585320401457315920) (lf 3195173)) (node (node (lf 10268893333) (lf 117659824472116) (lf 10268893333) (lf 10268893333)) (node (lf 98531217785703672605851654) (lf 76972122685452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 892971) (lf 3408249)) (node (node (lf 125906229436579) (lf 9372026955618059157562) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232104501263) (lf 101166076067876) (lf 52232104501263) (lf 52232104501263)) (lf 62129454063665) (lf 13690830855))) (node (node (node (lf 204817) (lf 1144037459110920220) (lf 204817) (lf 204817)) (node (lf 62125695688721) (lf 136355548954736) (lf 62125695688721) (lf 62125695688721)) (lf 123709622509721) (lf 1711436586065756268)) (node (node (lf 11879456911) (lf 9297996778346138517550) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 1022405086678351898) (lf 16711622837) (lf 16711622837)) (lf 57731139018789) (lf 3162439)) (node (node (lf 12550627467) (lf 9298140896832749518900) (lf 12550627467) (lf 12550627467)) (node (lf 5436416071) (lf 108861181181966) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3473791)) (node (node (lf 1384489) (lf 9298140910026889052236) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 11811930160) (lf 62128917192781) (lf 62128917192781)) (lf 679987) (lf 17046741118))) (node (node (node (lf 1253521) (lf 7896017206044386557996) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 9372081014206750490710) (lf 12550840499) (lf 12550840499)) (lf 104576584825607806998102042) (lf 140204511772910)) (node (node (lf 10403111059) (lf 9298140893534214635566) (lf 10403111059) (lf 10403111059)) (node (lf 3557138461) (lf 11811971120) (lf 3557138461) (lf 3557138461)) (lf 1908841) (lf 3277145)) (node (node (lf 10805797007) (lf 7896125300132025040954) (lf 10805797007) (lf 10805797007)) (node (lf 15638143177) (lf 1044916484390240276) (lf 15638143177) (lf 15638143177)) (lf 16175177957) (lf 11543814188)) (node (node (lf 15637881001) (lf 138552290541646) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353741) (lf 14765719640) (lf 132506252353741) (lf 132506252353741)) (lf 8389599349) (lf 1080958476085461020)))) (node (node (node (node (lf 1204363) (lf 1135009369000722460) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (lf 1761367) (lf 16712130775)) (node (node (lf 81000833945388945089052676) (lf 9298086849239174463532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025301) (lf 9372081028500401651824) (lf 134702591025301) (lf 134702591025301)) (lf 53332690001999) (lf 3162391)) (node (node (lf 14429642899) (lf 8043699249423435006004) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 132506789388489) (lf 3457387)) (node (node (lf 1843361) (lf 8265105217603160948794) (lf 1843361) (lf 1843361)) (node (lf 121510062301381) (lf 90170691190816) (lf 121510062301381) (lf 121510062301381)) (lf 7449731119) (lf 1116991672560844852))) (node (node (node (lf 122887) (lf 16107044892) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 131956428636256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1108004270019068054) (lf 1121531563521802424)) (node (node (lf 1140973581) (lf 9298194935630231552044) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 15234875406) (lf 1515577) (lf 1515577)) (lf 123709890961569) (lf 3178809)) (node (node (lf 12416393365) (lf 136351522422836) (lf 12416393365) (lf 12416393365)) (node (lf 127008023060679) (lf 14765096972) (lf 127008023060679) (lf 127008023060679)) (lf 811083) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 7896134317226884448332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1071971074416656582) (lf 11006623780) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132506789224625) (lf 14630821978))) (node (node (node (lf 598041) (lf 1135032458745249820) (lf 598041) (lf 598041)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (lf 136904298930329) (lf 139105000063196)) (node (node (lf 14026940557) (lf 113261375242286) (lf 14026940557) (lf 14026940557)) (node (lf 4228341787) (lf 1022408385615937568) (lf 4228341787) (lf 4228341787)) (lf 9003074085041039229124) (lf 3375437)) (node (node (lf 981886983751221386) (lf 8486529193584326639668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973352521) (lf 127552879132686) (lf 5973352521) (lf 5973352521)) (lf 9224444023323630321834) (lf 98964972404764)) (node (node (lf 3825606697) (lf 9298185946023162839116) (lf 3825606697) (lf 3825606697)) (node (lf 101553901283135817486237712) (lf 12348801080) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007267) (lf 1080981567239487574))) (node (node (node (lf 1646745) (lf 9150395803058917769260) (lf 1646745) (lf 1646745)) (node (lf 1466531) (lf 9298194960918998990938) (lf 1466531) (lf 1466531)) (lf 1126020867820241050) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 9298276001523035996206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705583) (lf 15235219512) (lf 69823216705583) (lf 69823216705583)) (lf 66527500755017) (lf 3440987)) (node (node (lf 10738679958) (lf 9298077849736501100602) (lf 10738679958) (lf 10738679958)) (node (lf 6107521091) (lf 120956211937300) (lf 6107521091) (lf 6107521091)) (lf 16980484325) (lf 1116987274514333740)) (node (node (lf 3959808043) (lf 8855401038958056620110) (lf 3959808043) (lf 3959808043)) (lf 132506252353681) (lf 8389566517) (lf 963865983540641820)))) (node (node (node (node (lf 1597587) (lf 1080976068271767580) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 136353804124246) (lf 792728653582860428) (lf 792728653582860428)) (lf 52232641372183) (lf 16577781975)) (node (node (lf 918828891447050372) (lf 125355869110316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 1022399588180606988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 69825364451415) (lf 3293463)) (node (node (lf 3825410071) (lf 9298077846437966217268) (lf 3825410071) (lf 3825410071)) (node (lf 125907840344261) (lf 7674539165976971395084) (lf 125907840344261) (lf 125907840344261)) (lf 9150666052579048063176) (lf 3408241)) (node (node (lf 11208532131) (lf 9371909862027747311674) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 972865486751203360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194287) (lf 12482723847))) (node (node (node (lf 1171591) (lf 981902372551442460) (lf 1171591) (lf 1171591)) (node (lf 792729753094504590) (lf 126459138850916) (lf 792729753094504590) (lf 792729753094504590)) (lf 1777753) (lf 1024123)) (node (node (lf 2214731789) (lf 6862999539014284247086) (lf 2214731789) (lf 2214731789)) (node (lf 1515701) (lf 1022407285298987028) (lf 1515701) (lf 1515701)) (lf 123709823778976) (lf 3309881)) (node (node (lf 14564139161) (lf 8265105214304626065460) (lf 14564139161) (lf 14564139161)) (node (lf 127008023109831) (lf 82472901722126) (lf 127008023109831) (lf 127008023109831)) (lf 1941731) (lf 3416479)) (node (node (lf 10846892702916925472774) (lf 131955086458956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1071971074416623758) (lf 11140579366) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1085498367919390896) (lf 15436128358))) (node (node (node (lf 1187975) (lf 1117024657037197340) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 9298140915524447191126) (lf 11879686289) (lf 11879686289)) (lf 1117012018962432152) (lf 14093884496544902529118)) (node (node (lf 1204243) (lf 119858445107246) (lf 1204243) (lf 1204243)) (node (lf 137451504222362) (lf 1022435873407041568) (lf 137451504222362) (lf 137451504222362)) (lf 57731273252903) (lf 3457359)) (node (node (lf 15944730714125) (lf 8855473082258443518004) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 720657310548230164) (lf 14027399367) (lf 14027399367)) (lf 7584194637) (lf 1105948)) (node (node (lf 11879653543) (lf 9298276018015710412876) (lf 11879653543) (lf 11879653543)) (node (lf 114912858316945) (lf 1802302) (lf 114912858316945) (lf 114912858316945)) (lf 2023635) (lf 1080989263820882020))) (node (node (node (lf 1812045835) (lf 102266124582956) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9372081016405773746266) (lf 1482805) (lf 1482805)) (lf 139103322218715) (lf 3293449)) (node (node (lf 83572884127876) (lf 102266661453876) (lf 83572884127876) (lf 83572884127876)) (node (lf 1507504) (lf 15235334214) (lf 1507504) (lf 1507504)) (lf 66527500738601) (lf 3375457)) (node (node (lf 1318945) (lf 9150512904345811009594) (lf 1318945) (lf 1318945)) (node (lf 13893198019) (lf 96767089967126) (lf 13893198019) (lf 13893198019)) (lf 16980484269) (lf 837768495663366196)) (node (node (lf 11611234443) (lf 8265123242996786741326) (lf 11611234443) (lf 11611234443)) (lf 8855446076609906966672) (lf 16712114357) (lf 1008905279020367900))))) (node (node (node (node (node (lf 548883) (lf 1144013269854748700) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 9371981930616901648462) (lf 12550758539) (lf 12550758539)) (lf 6107586627) (lf 8121147495)) (node (node (lf 11476770955) (lf 9297996777246626889772) (lf 11476770955) (lf 11476770955)) (node (lf 3825639445) (lf 9298276031209849946212) (lf 3825639445) (lf 3825639445)) (lf 138553499295962) (lf 3244303)) (node (node (lf 1252013892092182534) (lf 8855274923874838855732) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1597507) (lf 15235481688) (lf 1597507) (lf 1597507)) (lf 128108608659625) (lf 3424613)) (node (node (lf 1297089471455658000) (lf 125356808634426) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1679437) (lf 101165404979226) (lf 1679437) (lf 1679437)) (lf 7584211023) (lf 12080701492))) (node (node (node (lf 172037) (lf 1008919572671741980) (lf 172037) (lf 172037)) (node (lf 1062946280693858444) (lf 126458467762266) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038389123694614) (lf 13872496543863466164312)) (node (node (lf 9961593105863934074886) (lf 9298122878036193493036) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16577257623) (lf 124803965501452) (lf 16577257623) (lf 16577257623)) (lf 53332690018337) (lf 3211553)) (node (node (lf 3825475609) (lf 9150512901047276126260) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (lf 9150666052578913616040) (lf 3473779)) (node (node (lf 55528894341157) (lf 9298167921729048674362) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232238784583) (lf 91270471270436) (lf 52232238784583) (lf 52232238784583)) (lf 17114718383) (lf 1135009369605242938))) (node (node (node (lf 204807) (lf 1008926169741606940) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 12691792317210438467608) (lf 2089211)) (node (node (lf 5436219409) (lf 9297969756748374245422) (lf 5436219409) (lf 5436219409)) (node (lf 16711622809) (lf 1022425977131155478) (lf 16711622809) (lf 16711622809)) (lf 1892579) (lf 3350935)) (node (node (lf 10404368996933625331722) (lf 8265123228703135580212) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8486466157489704943750) (lf 101164599672846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056431) (lf 3383707)) (node (node (lf 15503515811) (lf 8855401037858544992332) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192783) (lf 114361021104176) (lf 62128917192783) (lf 62128917192783)) (lf 958547) (lf 16912523388))) (node (node (node (lf 1253509) (lf 6862999537914772619308) (lf 1253509) (lf 1253509)) (node (lf 8855234388183685070992) (lf 9298239994716249522262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12765696389844703002650) (lf 140204511772910)) (node (node (lf 10403094675) (lf 139649654702126) (lf 10403094675) (lf 10403094675)) (node (lf 3959791645) (lf 15235055652) (lf 3959791645) (lf 3959791645)) (lf 9076870068535266394310) (lf 3424599)) (node (node (lf 2214830093) (lf 9372062981116543303732) (lf 2214830093) (lf 2214830093)) (node (lf 15638012101) (lf 96766955749396) (lf 15638012101) (lf 15638012101)) (lf 8389501005) (lf 810742499852582956)) (node (node (lf 15637749925) (lf 126457662455886) (lf 15637749925) (lf 15637749925)) (node (lf 132505178595473) (lf 120960238469200) (lf 132505178595473) (lf 132505178595473)) (lf 1728691) (lf 981879282806915100)))) (node (node (node (node (lf 1597573) (lf 1026922976333217820) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 9372062995410194464846) (lf 3288702989) (lf 3288702989)) (lf 14698569923) (lf 7986798679)) (node (node (lf 7453250302387237781643) (lf 8855355984270085161004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 9372063008604333998182) (lf 101716973740181) (lf 101716973740181)) (lf 53332690034775) (lf 3227925)) (node (node (lf 1253527) (lf 7600977391653600460852) (lf 1253527) (lf 1253527)) (node (lf 13624729795) (lf 15571116136) (lf 13624729795) (lf 13624729795)) (lf 136904835915977) (lf 3424615)) (node (node (lf 15100813465) (lf 138550948364346) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386380) (lf 14765211674) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7449927727) (lf 1026919677798285319))) (node (node (node (lf 1220741) (lf 15033171996) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 139652607492186) (lf 26941189316623) (lf 26941189316623)) (lf 135804116066455) (lf 136904835801273)) (node (node (lf 113811198697611) (lf 9298140892434703007788) (lf 113811198697611) (lf 113811198697611)) (node (lf 1107986675349635222) (lf 1044959917515800588) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1585320401457315872) (lf 3162407)) (node (node (lf 10805780631) (lf 119858847760436) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 9395748876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909411) (lf 3424633)) (node (node (lf 125906229502117) (lf 9298276008120105762874) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465414) (lf 90166262218788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488510992464) (lf 1135019265209892940))) (node (node (node (lf 335889) (lf 1035953265466703900) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 138554572243056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136903762043081) (lf 1139548161054703836)) (node (node (lf 14026940559) (lf 112161863598126) (lf 14026940559) (lf 14026940559)) (node (lf 16711622825) (lf 124809334964250) (lf 16711622825) (lf 16711622825)) (lf 107598678076773038304280644) (lf 3211591)) (node (node (lf 14698111115) (lf 9371927873127721943092) (lf 14698111115) (lf 14698111115)) (node (lf 5436416069) (lf 114358739402766) (lf 5436416069) (lf 5436416069)) (lf 1859755) (lf 3506559)) (node (node (lf 3288670247) (lf 8486529206778466173004) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395921) (lf 127555160834096) (lf 53331750395921) (lf 53331750395921)) (lf 111830139851395718072385586) (lf 1008923973335646294))) (node (node (node (lf 1384593) (lf 8043591158634331406380) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 9298167939321234718810) (lf 12148170915) (lf 12148170915)) (lf 121510733439131) (lf 3416479)) (node (node (lf 14161207443) (lf 9298185929530488422446) (lf 14161207443) (lf 14161207443)) (node (lf 8389042221) (lf 15235153968) (lf 8389042221) (lf 8389042221)) (lf 62129454243941) (lf 3342681)) (node (node (lf 10805764239) (lf 8043699252721969889338) (lf 10805764239) (lf 10805764239)) (node (lf 5302231115) (lf 9932619796) (lf 5302231115) (lf 5302231115)) (lf 16980517101) (lf 963864887183458348)) (node (node (lf 1400875) (lf 139651802185806) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 14496284760) (lf 123709085556881) (lf 123709085556881)) (lf 8121131109) (lf 1135001672419213340)))) (node (node (node (node (lf 1335435) (lf 1144016568389681180) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 125358687682646) (lf 97318390243469) (lf 97318390243469)) (lf 52232775721031) (lf 2040055)) (node (node (lf 81000834017453136398098436) (lf 117659287601196) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 828761849185206420) (lf 9372081032898448162936) (lf 828761849185206420) (lf 828761849185206420)) (lf 69825498701911) (lf 3211543)) (node (node (lf 1761431) (lf 8412634130898297126964) (lf 1761431) (lf 1761431)) (node (lf 11953832472922519257092) (lf 990873291277369356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132506789388457) (lf 3506539)) (node (node (lf 15100813465) (lf 8855401027962940342330) (lf 15100813465) (lf 15100813465)) (node (lf 121510062301325) (lf 96767761055776) (lf 121510062301325) (lf 121510062301325)) (lf 16175194343) (lf 1135006071070359604))) (node (node (node (lf 188423) (lf 16643981340) (lf 188423) (lf 188423)) (node (lf 97318524510375) (lf 136354475212896) (lf 97318524510375) (lf 97318524510375)) (lf 9076770979996205891734) (lf 9187586568371679461560)) (node (node (lf 2214731791) (lf 9298239971626505338924) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119897) (lf 16845488142) (lf 66524279119897) (lf 66524279119897)) (lf 123709890896033) (lf 3211577)) (node (node (lf 14563877013) (lf 138550545711156) (lf 14563877013) (lf 14563877013)) (node (lf 118211393151171) (lf 9396011020) (lf 118211393151171) (lf 118211393151171)) (lf 614443) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936862535504150670) (lf 127554355527716) (lf 936862535504150670) (lf 936862535504150670)) (lf 1085498367919587536) (lf 15033475168))) (node (node (node (lf 598057) (lf 1080990361923141660) (lf 598057) (lf 598057)) (node (lf 11879702673) (lf 139654889193596) (lf 11879702673) (lf 11879702673)) (lf 1117015867454570696) (lf 1139548161054703836)) (node (node (lf 11879587985) (lf 9298086850338686091310) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124557991190806554) (lf 1022413883174158368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9003074085041039229092) (lf 3391821)) (node (node (lf 18143888236565) (lf 8855464075059188760628) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047094345) (lf 7674539170375017906196) (lf 7047094345) (lf 7047094345)) (lf 1941613) (lf 98965106622492)) (node (node (lf 7046832169) (lf 9150621000632472748108) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461298454544) (lf 108857959956542) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007251) (lf 1117010364392734806))) (node (node (node (lf 1646761) (lf 9297969755648862617644) (lf 1646761) (lf 1646761)) (node (lf 1466515) (lf 9298239996915272777818) (lf 1466515) (lf 1466515)) (lf 1126020867820175514) (lf 3211529)) (node (node (lf 10182728842672787832836) (lf 9372080992216517935150) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 174826577149998) (lf 15235317828) (lf 174826577149998) (lf 174826577149998)) (lf 66527500754985) (lf 3473755)) (node (node (lf 10738679950) (lf 113262180548666) (lf 10738679950) (lf 10738679950)) (node (lf 13893214411) (lf 14765162516) (lf 13893214411) (lf 13893214411)) (lf 15906676941) (lf 1135001673023848492)) (node (node (lf 11745468587) (lf 9150548944137946316878) (lf 11745468587) (lf 11745468587)) (lf 8855446076609906966728) (lf 7852564533) (lf 1116988373152940060)))) (node (node (node (node (lf 1597603) (lf 1117004865827602460) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 138552827412566) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 103367511432038939215151174) (lf 2023655)) (node (node (lf 918828891648401540) (lf 136350985551916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098977826827436180) (lf 1022401787203895308) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 69825364451407) (lf 3326231)) (node (node (lf 5972893719) (lf 9371864822732938641460) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 7674566187574735667212) (lf 918844288368394372) (lf 918844288368394372)) (lf 9150666052579048063144) (lf 3441009)) (node (node (lf 11476967587) (lf 8265123232001670463546) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 118757993938976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439) (lf 1026922978548154426))) (node (node (node (lf 1237127) (lf 1008923970718318620) (lf 1237127) (lf 1237127)) (node (lf 1071953480082866342) (lf 131956697071716) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 66526963769431) (lf 1040507)) (node (node (lf 3288473613) (lf 98967723868206) (lf 3288473613) (lf 3288473613)) (node (lf 16711622837) (lf 1022418280415428628) (lf 16711622837) (lf 16711622837)) (lf 123709555343520) (lf 3391803)) (node (node (lf 1269787) (lf 8855401024664405458996) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 87970459942926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056429) (lf 3441021)) (node (node (lf 11342766243) (lf 136353133035596) (lf 11342766243) (lf 11342766243)) (node (lf 1071970524325265550) (lf 101166881374256) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1085498367650955440) (lf 16107217008))) (node (node (node (lf 1253511) (lf 1135039055815114780) (lf 1253511) (lf 1253511)) (node (lf 16174686381) (lf 9371927891819419615318) (lf 16174686381) (lf 16174686381)) (lf 9150593986187843141784) (lf 14093884496544902529086)) (node (node (lf 1543675923) (lf 123156980039726) (lf 1543675923) (lf 1543675923)) (node (lf 1126002723126591642) (lf 124809335013408) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 108203214782563847118798918) (lf 3211601)) (node (node (lf 1946378261) (lf 9150620987438333214772) (lf 1946378261) (lf 1946378261)) (node (lf 14564270279) (lf 87970862596116) (lf 14564270279) (lf 14564270279)) (lf 7584194605) (lf 125353251864604)) (node (node (lf 12416524455) (lf 9372081008709192351820) (lf 12416524455) (lf 12416524455)) (node (lf 123709085573321) (lf 770110) (lf 123709085573321) (lf 123709085573321)) (lf 2023603) (lf 810742494416699420))) (node (node (node (lf 5033271307) (lf 7896044227642150830124) (lf 5033271307) (lf 5033271307)) (node (lf 3825639475) (lf 9372081019704308629600) (lf 3825639475) (lf 3825639475)) (lf 139103053766861) (lf 3326217)) (node (node (lf 810731505810817156) (lf 7896044232040197341236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1507488) (lf 13959454800) (lf 1507488) (lf 1507488)) (lf 66528037642313) (lf 3408225)) (node (node (lf 53328528777241) (lf 9298086856935755857978) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698537163) (lf 10066837526) (lf 14698537163) (lf 14698537163)) (lf 15906480301) (lf 927840484519739397)) (node (node (lf 11745452195) (lf 9150566958536455831630) (lf 11745452195) (lf 11745452195)) (lf 8855446076609906933904) (lf 16980549861) (lf 1026919677798285340))))) (node (node (node (node (node (lf 548899) (lf 12482723868) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 9298239990318203011150) (lf 26941055131685) (lf 26941055131685)) (lf 14698602707) (lf 8121147479)) (node (node (lf 13624254603) (lf 9371783753541599313964) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 9372063007504822370404) (lf 31339638464533) (lf 31339638464533)) (lf 1135030266232520908) (lf 3260687)) (node (node (lf 10256777027746147745798) (lf 9150422829054728552500) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 1859804) (lf 4765294659) (lf 4765294659)) (lf 136905372803303) (lf 3457381)) (node (node (lf 1297089471455625232) (lf 126456320278586) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535388872717) (lf 10335272986) (lf 44535388872717) (lf 44535388872717)) (lf 7584210991) (lf 963869285229969460))) (node (node (node (lf 303109) (lf 1144027563506122780) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 13872496543863466164280)) (node (node (lf 11745239183) (lf 9371909854331165917228) (lf 11745239183) (lf 11745239183)) (node (lf 101167016493206) (lf 1022425976460066828) (lf 101167016493206) (lf 101167016493206)) (lf 53332689952801) (lf 3244321)) (node (node (lf 5972959257) (lf 9298086853637220974644) (lf 5972959257) (lf 5972959257)) (node (lf 56630687948871) (lf 8560081960708442816524) (lf 56630687948871) (lf 56630687948871)) (lf 909421) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 9371954898024021098554) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535523106831) (lf 8560081973902582349860) (lf 44535523106831) (lf 44535523106831)) (lf 16040714415) (lf 13690830853))) (node (node (node (lf 335879) (lf 1144034160575987740) (lf 335879) (lf 335879)) (node (lf 62125695688749) (lf 136354877866086) (lf 62125695688749) (lf 62125695688749)) (lf 123709622509769) (lf 2056411)) (node (node (lf 9731956877) (lf 102266258800686) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 1022435872735952918) (lf 12416622761) (lf 12416622761)) (lf 1859779) (lf 3547567)) (node (node (lf 12550627475) (lf 8855419039062914973748) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 9529966606) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3408255)) (node (node (lf 15503581351) (lf 9298122895628379537484) (lf 15503581351) (lf 15503581351)) (node (lf 62127843434513) (lf 118759067680816) (lf 62127843434513) (lf 62127843434513)) (lf 974931) (lf 16912449543))) (node (node (node (lf 1384581) (lf 7527082324569524437036) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 9298276023513268551766) (lf 3959857203) (lf 3959857203)) (lf 12765696389844702937114) (lf 17114808566)) (node (node (lf 12013707411) (lf 9298122879135705120814) (lf 12013707411) (lf 12013707411)) (node (lf 8389091373) (lf 1022425978204897318) (lf 8389091373) (lf 8389091373)) (lf 9076870068535266394278) (lf 3178841)) (node (node (lf 1946329101) (lf 9372080995515052818484) (lf 1946329101) (lf 1946329101)) (node (lf 14564335817) (lf 101165002326036) (lf 14564335817) (lf 14564335817)) (lf 8389500973) (lf 810742499986800684)) (node (node (lf 12416589993) (lf 131955220676686) (lf 12416589993) (lf 12416589993)) (node (lf 123709085556937) (lf 13959413840) (lf 123709085556937) (lf 123709085556937)) (lf 9224480056518695862450) (lf 1008900880973791260)))) (node (node (node (node (lf 1138823) (lf 1080966172666970140) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 9372081009808703979598) (lf 3020201997) (lf 3020201997)) (lf 14698569875) (lf 17114800375)) (node (node (lf 42334217805837) (lf 9298077842039919706156) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 9372081023002843512934) (lf 101716973625493) (lf 101716973625493)) (lf 53332690034767) (lf 3277077)) (node (node (lf 14429659287) (lf 112162266251316) (lf 14429659287) (lf 14429659287)) (node (lf 14161600707) (lf 5682263784414951669772) (lf 14161600707) (lf 14161600707)) (lf 136904835915945) (lf 3457383)) (node (node (lf 1319057) (lf 139650460008506) (lf 1319057) (lf 1319057)) (node (lf 12249124497688531337228) (lf 10335535130) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523735119) (lf 1080962875541815348))) (node (node (node (lf 1351813) (lf 15301640220) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 125359358771296) (lf 34637904994319) (lf 34637904994319)) (lf 1108004270019068102) (lf 1121531563521933528)) (node (node (lf 13892968591) (lf 9371927868729675431980) (lf 13892968591) (lf 13892968591)) (node (lf 135252279607446) (lf 15234859020) (lf 135252279607446) (lf 135252279607446)) (lf 1585320401457250336) (lf 3457327)) (node (node (lf 14563877015) (lf 123157382692916) (lf 14563877015) (lf 14563877015)) (node (lf 118211393167559) (lf 118756651761676) (lf 118211393167559) (lf 118211393167559)) (lf 1007727) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 9372080998813587701818) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929465358) (lf 11006361636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312605488510992432) (lf 13825515598))) (node (node (node (lf 598033) (lf 1080989262411497500) (lf 598033) (lf 598033)) (node (lf 11879702701) (lf 139654083887216) (lf 11879702701) (lf 11879702701)) (lf 136903762043033) (lf 139105000128748)) (node (node (lf 10805715085) (lf 7896125293534955274286) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 15234973722) (lf 16711622809) (lf 16711622809)) (lf 107598678076773038304280612) (lf 3260743)) (node (node (lf 14698373275) (lf 9298167918430513791028) (lf 14698373275) (lf 14698373275)) (node (lf 5973286981) (lf 118756785979406) (lf 5973286981) (lf 5973286981)) (lf 2056363) (lf 3539327)) (node (node (lf 3825541159) (lf 8855464088253328293964) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418129) (lf 12348538936) (lf 62127843418129) (lf 62127843418129)) (lf 2023669) (lf 1026938371845161046))) (node (node (node (lf 1646737) (lf 8264952087519248678956) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 9371954915616207143002) (lf 12148170899) (lf 12148170899)) (lf 121510733373595) (lf 3514795)) (node (node (lf 12013756563) (lf 9298194936729743179822) (lf 12013756563) (lf 12013756563)) (node (lf 8389042205) (lf 11812167728) (lf 8389042205) (lf 8389042205)) (lf 66527500755045) (lf 3359067)) (node (node (lf 10403111055) (lf 8855355991966666555450) (lf 10403111055) (lf 10403111055)) (node (lf 6107537483) (lf 972858889681436692) (lf 6107537483) (lf 6107537483)) (lf 16175177933) (lf 981879285692973100)) (node (node (lf 3154485291) (lf 8043744299713359953998) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579089) (lf 1802334) (lf 132505178579089) (lf 132505178579089)) (lf 8121131061) (lf 1144008871808172060)))) (node (node (node (node (lf 1597579) (lf 13690830876) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 126458199326806) (lf 130304007577765) (lf 130304007577765)) (lf 52232775720983) (lf 17114783975)) (node (node (lf 774698310208405636) (lf 119858310889516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476296319140) (lf 1022395190134030348) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 69825498701903) (lf 3227927)) (node (node (lf 1677910037) (lf 8855355988668131672116) (lf 1677910037) (lf 1677910037)) (node (lf 112713432342723) (lf 666609716973174796) (lf 112713432342723) (lf 112713432342723)) (lf 136905372803273) (lf 3285391)) (node (node (lf 2617548835) (lf 9150548933142830039098) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323533) (lf 1044923081460006944) (lf 130306155323533) (lf 130306155323533)) (lf 17114734831) (lf 12482723845))) (node (node (node (lf 319495) (lf 16912449564) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 138553498501216) (lf 97318524477583) (lf 97318524477583)) (lf 1108004270018969750) (lf 1121531562716496056)) (node (node (lf 3288473615) (lf 9298276000423524368428) (lf 3288473615) (lf 3288473615)) (node (lf 1405154423310975000) (lf 1022401787740766228) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1013430876934635680) (lf 3227961)) (node (node (lf 12416458905) (lf 139650057355316) (lf 12416458905) (lf 12416458905)) (node (lf 127007486173379) (lf 127552744914956) (lf 127007486173379) (lf 127007486173379)) (lf 109412288176133264657432618) (lf 3375485)) (node (node (lf 8412526040113757855876) (lf 125358016593996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8781587041621250719886) (lf 96768163708966) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1085498367919587504) (lf 15033171975))) (node (node (node (lf 79791760605869320014184452) (lf 1117019159478976540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686383) (lf 8265123247394833252438) (lf 16174686383) (lf 16174686383)) (lf 1008925627905540248) (lf 2089087)) (node (node (lf 14027071633) (lf 9371873826633658515502) (lf 14027071633) (lf 14027071633)) (node (lf 137451504287914) (lf 1022418281220735008) (lf 137451504287914) (lf 137451504287914)) (lf 8707908163813707907236) (lf 3457357)) (node (node (lf 18143888236557) (lf 9150611980239078457396) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047159881) (lf 84672327663636) (lf 7047159881) (lf 7047159881)) (lf 7584194661) (lf 102263507337244)) (node (node (lf 7046897705) (lf 9298239989218691383372) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573325) (lf 118753564753982) (lf 123709085573325) (lf 123709085573325)) (lf 2007219) (lf 1080983766262743130))) (node (node (node (lf 7379454317793767374980) (lf 9371756731943835041836) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 9298276025712291807322) (lf 12550824099) (lf 12550824099)) (lf 1126020317460381850) (lf 3227913)) (node (node (lf 10182836929063844724740) (lf 7527109350565335220276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416589985) (lf 1022435875957178438) (lf 12416589985) (lf 12416589985)) (lf 66528037642341) (lf 3490139)) (node (node (lf 10738647182) (lf 7896134307331279798330) (lf 10738647182) (lf 10738647182)) (node (lf 13758980291) (lf 9932881940) (lf 13758980291) (lf 13758980291)) (lf 15906676909) (lf 11678031918)) (node (node (lf 11611234467) (lf 9298122896727891165262) (lf 11611234467) (lf 11611234467)) (lf 8265082710607389065360) (lf 16980582645) (lf 837768490630152220)))) (node (node (node (node (lf 7158066364012550996100) (lf 13825064988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 139652339056726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 103367511432038939215151126) (lf 2023639)) (node (node (lf 1171471) (lf 138550008840236) (lf 1171471) (lf 1171471)) (node (lf 1098979476296204436) (lf 1022405085738827788) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 69825364418639) (lf 3195163)) (node (node (lf 2214797333) (lf 113261777895476) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 720652912501719052) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8855486620552901755048) (lf 3457393)) (node (node (lf 11476983971) (lf 8855419042361449857082) (lf 11476983971) (lf 11476983971)) (node (lf 8707800064226900869260) (lf 120957017243680) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055) (lf 1080966174076698682))) (node (node (node (lf 1368199) (lf 1035945568885194780) (lf 1368199) (lf 1368199)) (node (lf 1071953480082866318) (lf 136354743648356) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 53332287348761) (lf 1007707)) (node (node (lf 5435957261) (lf 7896017207143898185774) (lf 5435957261) (lf 5435957261)) (node (lf 1515689) (lf 1022435872601735188) (lf 1515689) (lf 1515689)) (lf 827491) (lf 3473723)) (node (node (lf 50029725442067) (lf 9150548929844295155764) (lf 50029725442067) (lf 50029725442067)) (node (lf 8486430125394151096454) (lf 90169483231246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941707) (lf 3473789)) (node (node (lf 11745435815) (lf 138552156323916) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 11811668016) (lf 1712209) (lf 1712209)) (lf 1085497268139327664) (lf 16644087928))) (node (node (node (lf 1384583) (lf 1144046255204073500) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 9298167937122211463254) (lf 132503030833297) (lf 132503030833297)) (lf 1117015867454455960) (lf 14093884496544902398014)) (node (node (lf 1812111379) (lf 131953073193006) (lf 1812111379) (lf 1812111379)) (node (lf 3959857197) (lf 1044959918857977888) (lf 3959857197) (lf 3959857197)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 1946378253) (lf 9150666023434607001652) (lf 1946378253) (lf 1946378253)) (node (lf 15638012103) (lf 738671709057744916) (lf 15638012103) (lf 15638012103)) (lf 8389501029) (lf 131950321729564)) (node (node (lf 15637749927) (lf 117661569302606) (lf 15637749927) (lf 15637749927)) (node (lf 132505178595529) (lf 120959567380550) (lf 132505178595529) (lf 132505178595529)) (lf 2056403) (lf 837764092583575580))) (node (node (node (lf 1812062219) (lf 8264979109117012951084) (lf 1812062219) (lf 1812062219)) (node (lf 3557187621) (lf 9298194966416557129828) (lf 3557187621) (lf 3557187621)) (lf 139103322218701) (lf 3195149)) (node (node (lf 98966046916740) (lf 8043618184630142189620) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441952) (lf 15235416144) (lf 1441952) (lf 1441952)) (lf 132506789404901) (lf 3490145)) (node (node (lf 1297054836503805968) (lf 117660227125306) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893197963) (lf 7674566195271317061658) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 927840484519739399)) (node (node (lf 12550791339) (lf 9298140911126400680014) (lf 12550791339) (lf 12550791339)) (lf 8855446076609772716176) (lf 16980549813) (lf 1080962874132037660))))) (node (node (node (node (node (lf 1204357) (lf 963872580610506780) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 9372026966613175435342) (lf 3288703013) (lf 3288703013)) (lf 14430134467) (lf 8523800679)) (node (node (lf 10403045515) (lf 112161729380396) (lf 10403045515) (lf 10403045515)) (node (lf 3557072917) (lf 9298240003512342544486) (lf 3557072917) (lf 3557072917)) (lf 138553297944780) (lf 3178773)) (node (node (lf 1252047977019793414) (lf 9297996781644673400884) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 13356277955) (lf 127558583386206) (lf 13356277955) (lf 13356277955)) (lf 132506789404873) (lf 3359079)) (node (node (lf 10625756950164750401552) (lf 131953878499386) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531386436) (lf 118757591285786) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523735143) (lf 981883683739484212))) (node (node (node (lf 565253) (lf 14362001436) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 136354072559706) (lf 26941189349391) (lf 26941189349391)) (lf 119311441649815) (lf 13872496543863466033208)) (node (node (lf 13892722831) (lf 8855419034664868462636) (lf 13892722831) (lf 13892722831)) (node (lf 135252279705766) (lf 1022431474018287628) (lf 135252279705766) (lf 135252279705766)) (lf 53332287299617) (lf 3277089)) (node (node (lf 5973155865) (lf 9371873829932193398836) (lf 5973155865) (lf 5973155865)) (node (lf 98530627489893313900199942) (lf 96766418878476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 893003) (lf 3375481)) (node (node (lf 99517413499043) (lf 9298239979323086733370) (lf 99517413499043) (lf 99517413499043)) (node (lf 52232238784527) (lf 96768029491236) (lf 52232238784527) (lf 52232238784527)) (lf 1974385) (lf 13691297868))) (node (node (node (lf 204805) (lf 1135030259721961500) (lf 204805) (lf 204805)) (node (lf 62125695688745) (lf 138553901154406) (lf 62125695688745) (lf 62125695688745)) (lf 136904298930391) (lf 2056379)) (node (node (lf 10805715087) (lf 8855274920576303972398) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 124804636852246) (lf 12416622745) (lf 12416622745)) (lf 1859747) (lf 3195205)) (node (node (lf 14698111123) (lf 9150566944242804670516) (lf 14698111123) (lf 14698111123)) (node (lf 4899528773) (lf 107761669537806) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 9371909871923351961676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750395977) (lf 14765391920) (lf 53331750395977) (lf 53331750395977)) (lf 811091) (lf 16912539772))) (node (node (node (lf 1646725) (lf 7600869300864496861228) (lf 1646725) (lf 1646725)) (node (lf 1482931) (lf 9372062999808240975958) (lf 1482931) (lf 1482931)) (lf 12765696388194831515674) (lf 17114808558)) (node (node (lf 14161191059) (lf 9150566940944269787182) (lf 14161191059) (lf 14161191059)) (node (lf 8389091357) (lf 15235072038) (lf 8389091357) (lf 8389091357)) (lf 9076870067985174806694) (lf 3227993)) (node (node (lf 10805797015) (lf 112162668904506) (lf 10805797015) (lf 10805797015)) (node (lf 15638077641) (lf 81370169196564) (lf 15638077641) (lf 15638077641)) (lf 7315497005) (lf 837764097616855084)) (node (node (lf 15637815465) (lf 136353267253326) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579145) (lf 120960775340120) (lf 132505178579145) (lf 132505178579145)) (lf 2007157) (lf 1035922479140667420)))) (node (node (node (node (lf 1204359) (lf 1116994970222805020) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 119861129461846) (lf 97318390292645) (lf 97318390292645)) (lf 981902380672499858) (lf 16712130791)) (node (node (lf 80999653353768227677749252) (lf 113261241024556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025317) (lf 9298276037806919712880) (lf 134702591025317) (lf 134702591025317)) (lf 69825498701915) (lf 3293461)) (node (node (lf 1237139) (lf 7896125296833490157620) (lf 1237139) (lf 1237139)) (node (lf 8338874188302428700867) (lf 6493920523659648335884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136905372803301) (lf 3391851)) (node (node (lf 15100813457) (lf 8043744288718243676218) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082829) (lf 738678306127511584) (lf 114912724082829) (lf 114912724082829)) (lf 8523735087) (lf 1080962875676033076))) (node (node (node (lf 1613957) (lf 15435874332) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 126458870415456) (lf 34637770711055) (lf 34637770711055)) (lf 972895731106496662) (lf 1121531563521933496)) (node (node (lf 7600842263877932630150) (lf 9298167914032467279916) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135251876954262) (lf 1022425976594284558) (lf 135251876954262) (lf 135251876954262)) (lf 123709890961617) (lf 3309873)) (node (node (lf 10805780629) (lf 131953475846196) (lf 10805780629) (lf 10805780629)) (node (lf 127007486189767) (lf 120955675066380) (lf 127007486189767) (lf 127007486189767)) (lf 909387) (lf 3473785)) (node (node (lf 8412490009117514285188) (lf 113263388508236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858267791) (lf 118758262374436) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510795824) (lf 14362386518))) (node (node (node (lf 335897) (lf 1117018059967332380) (lf 335897) (lf 335897)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 136904298930377) (lf 139105000128732)) (node (node (lf 11879456909) (lf 8043699246124900122670) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1022407286104293408) (lf 1531963) (lf 1531963)) (lf 134705812644005) (lf 3342663)) (node (node (lf 120409073868939) (lf 9371954894725486215220) (lf 120409073868939) (lf 120409073868939)) (node (lf 7047028805) (lf 9530228750) (lf 7047028805) (lf 7047028805)) (lf 1663147) (lf 1089543)) (node (node (lf 3825541157) (lf 9150611993433217990732) (lf 3825541157) (lf 3825541157)) (node (lf 101553310987325458780586000) (lf 118759604551736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056437) (lf 1035945571099918422))) (node (node (node (lf 1384601) (lf 8855247897879028072492) (lf 1384601) (lf 1384601)) (node (lf 1532083) (lf 9150621008329054142554) (lf 1532083) (lf 1532083)) (lf 1126020867820241098) (lf 3383707)) (node (node (lf 14161240211) (lf 9298239972726016966702) (lf 14161240211) (lf 14161240211)) (node (lf 8388976669) (lf 16845766704) (lf 8388976669) (lf 8388976669)) (lf 66528037642343) (lf 3391835)) (node (node (lf 87971266216078) (lf 9150503897146556252218) (lf 87971266216078) (lf 87971266216078)) (node (lf 6107553867) (lf 118757188632596) (lf 6107553867) (lf 6107553867)) (lf 16175177901) (lf 1026915281966759980)) (node (node (lf 3959791659) (lf 8265105228598277226574) (lf 3959791659) (lf 3959791659)) (node (lf 132506252353737) (lf 15570108510) (lf 132506252353737) (lf 132506252353737)) (lf 8389566565) (lf 11677319196)))) (node (node (node (node (lf 1335443) (lf 963882476215304220) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 131955757547606) (lf 130304007577741) (lf 130304007577741)) (lf 48934106488855) (lf 2089207)) (node (node (lf 918813498284261508) (lf 123156845821996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098979476296319124) (lf 1022398488668962828) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 52232909938767) (lf 3277079)) (node (node (lf 2214797335) (lf 9150503893848021368884) (lf 2214797335) (lf 2214797335)) (node (lf 125907840311491) (lf 81373255860236) (lf 125907840311491) (lf 125907840311491)) (lf 136905372803241) (lf 3375473)) (node (node (lf 2885984291) (lf 9298122885732774887482) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 10737926176) (lf 121509793800333) (lf 121509793800333)) (lf 16175194319) (lf 12483338298))) (node (node (node (lf 581639) (lf 17046683676) (lf 581639) (lf 581639)) (node (lf 131403519221927) (lf 139653010145376) (lf 131403519221927) (lf 131403519221927)) (lf 1108003719927611542) (lf 1121530463204868280)) (node (node (lf 5435957263) (lf 9372080991117006307372) (lf 5435957263) (lf 5435957263)) (node (lf 1405189058262794264) (lf 1022405086275698708) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 123709823844512) (lf 3277113)) (node (node (lf 14563942553) (lf 8043744285419708792884) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 81373390077966) (lf 127008023044291) (lf 127008023044291)) (lf 1958125) (lf 3391869)) (node (node (lf 1368103) (lf 126457528238156) (lf 1368103) (lf 1368103)) (node (lf 1071971074416656526) (lf 101166210285606) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8892402629997261095088) (lf 15301910628))) (node (node (node (lf 1106053) (lf 1135033558256893980) (lf 1106053) (lf 1106053)) (node (lf 11879686313) (lf 9150566962934502342742) (lf 11879686313) (lf 11879686313)) (lf 1117015867454570648) (lf 69826438225983)) (node (node (lf 14027202705) (lf 117659421818926) (lf 14027202705) (lf 14027202705)) (node (lf 137451504287898) (lf 1022425977802244128) (lf 137451504287898) (lf 137451504287898)) (lf 9003074083391570215076) (lf 3490125)) (node (node (lf 2214830107) (lf 9298185932829023305780) (lf 2214830107) (lf 2214830107)) (node (lf 13490512069) (lf 7674566191972782178324) (lf 13490512069) (lf 13490512069)) (lf 8389533805) (lf 1089564)) (node (node (lf 11342766245) (lf 9372026965513663807564) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595533) (lf 14764720190) (lf 132505178595533) (lf 132505178595533)) (lf 2023651) (lf 1035953267547095140))) (node (node (node (lf 1006739467) (lf 7600896322462261133356) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 9372063002007264231514) (lf 12550824083) (lf 12550824083)) (lf 123709890977997) (lf 3260681)) (node (node (lf 810731505810817156) (lf 7600896326860307644468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12349472928) (lf 124807858077766) (lf 12349472928) (lf 12349472928)) (lf 66527500738633) (lf 3318163)) (node (node (lf 10335993998) (lf 8412643141396086767674) (lf 10335993998) (lf 10335993998)) (node (lf 14698520779) (lf 90170020102166) (lf 14698520779) (lf 14698520779)) (lf 16980484301) (lf 963865986829303854)) (node (node (lf 12550774955) (lf 9371909873022863589454) (lf 12550774955) (lf 12550774955)) (lf 8855378520966094717072) (lf 16712114405) (lf 12080021532)))) (node (node (node (node (lf 1089541) (lf 963883575726948380) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 123159932829786) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 103367511405016791359471638) (lf 2039929)) (node (node (lf 9961448974183116652550) (lf 139649520484396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416508055) (lf 1022407284762116108) (lf 12416508055) (lf 12416508055)) (lf 1843297) (lf 3277083)) (node (node (lf 3825410069) (lf 8043708256622689763380) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878448541828) (lf 87970325725196) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9150634525732254580904) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 9150566947541339553850) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 14765260832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911023) (lf 1116994971095728186))) (node (node (node (lf 1630343) (lf 1117010363385823260) (lf 1630343) (lf 1630343)) (node (lf 1071953480082833550) (lf 138553766936676) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 66526963769417) (lf 1007675)) (node (node (lf 3288604689) (lf 8043591159733843034158) (lf 3288604689) (lf 3288604689)) (node (lf 1515673) (lf 124809334915092) (lf 1515673) (lf 1515673)) (lf 843875) (lf 3522875)) (node (node (lf 50031738724379) (lf 9298122882434240004148) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 91268994875406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675) (lf 3506557)) (node (node (lf 15503532199) (lf 139651667968076) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412365) (lf 107763951239216) (lf 53331750412365) (lf 53331750412365)) (lf 974965) (lf 16643981319))) (node (node (node (lf 1646727) (lf 1135043453861691420) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 9371954913417183887446) (lf 16174686377) (lf 16174686377)) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (node (lf 3959857181) (lf 15235022880) (lf 3959857181) (lf 3959857181)) (lf 128108608413863) (lf 3260753)) (node (node (lf 18143888187405) (lf 9298239976024551850036) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399365) (lf 8560027921910960783380) (lf 14027399365) (lf 14027399365)) (lf 7315693645) (lf 136348368306204)) (node (node (lf 11879653541) (lf 119860592590926) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353743) (lf 13288325190) (lf 132506252353743) (lf 132506252353743)) (lf 1859795) (lf 927836086473162780))) (node (node (node (lf 9597722763) (lf 8855274919476792344620) (lf 9597722763) (lf 9597722763)) (node (lf 3557187605) (lf 9371981942711529554020) (lf 3557187605) (lf 3557187605)) (lf 1135030266232520908) (lf 3162383)) (node (node (lf 98966248267908) (lf 8264979113515059462196) (lf 98966248267908) (lf 98966248267908)) (node (lf 12349472928) (lf 124809066037336) (lf 12349472928) (lf 12349472928)) (lf 136904835916005) (lf 3375461)) (node (node (lf 10625756950164750401552) (lf 119859250413626) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698504387) (lf 87971265249306) (lf 14698504387) (lf 14698504387)) (lf 7584211047) (lf 12080685108)) (node (node (lf 11745452171) (lf 9371927887421373104206) (lf 11745452171) (lf 11745452171)) (lf 1728595) (lf 16443547829) (lf 1116991671687872540))))))
set_option maxRecDepth 524288 in
private def p18941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34365c08155164d18de2c7858711d918d631a85cd0c6d342e1ad8361061d31562278c549a13165c1b983b69a0f338c00b80e9038e0aba682cb7102be2cba678c59707ae16e2161c6130586042c15443dd8b2e14541ee85b28013002412a8cd185820be2004ccdd0f8600246684cc58c2633c239bccc50e6d3346014802d00ae33443bc82eb0ecd015e12d82228013015c032800900ce002c0318613058209bc67882a9192a071c28285930b6618d4271842708aa0f7c19d4d038a0a183c6764b7f96b62c7c0ac8b7e9a03165c1ef85b899ff164c2da4cfd83462e9a67dc4010932118a36cc71f0db133e624c865899bb17e466e4cf78a8e16e266ec02b005a099c66e4cf58b2e0f7c2d94cf387ae16ca678c2c1054d33be16082fe99db164c2724ceb8b3209542da4ce98582184c3174ce7858209bc15347058e3e1c1266ec2c10531335635381848ceb1c9433a8054999f333c02a46e980aa1ba40d246e58dca1a46398869098ab114403a4a7b826a3352535c17f14bf337434a46898e661a2252dc87505c2221252ac6a5030d280606d810493ef2804245848d091e27da500ca551402125c52f4a558932126c4f749f993f2127452a49ff94b612444ff49ed892612544f64a5d94f629ac24c8a5c8cfb315433e4ce587e201d2671c03b007a0aba390c72d0e42172a373c7250dcd3386350867f8e6219fa66fc17f0dce337639286a4996733746598a5899bb126424e89fc99b70b043184cd98e6619f266bc13719ab034c03a4cd3807600f41554cd185ca0b843b146e98d5219ca33bc0550cee1ba2667c6750e4a1b7212ec25d00e933360658074999704e403a4cb3893627d2331c26104be01d230ac405061a0cea2cdc6430c2a166c331453b8a7e14ec29b8cb30cc51b8e39686e28e1b1c7c38643398672138a664c40109161182663c6470c9a175416a46d38da6331639c86fa9987181c2c386588dfb0c9426d46498c921bf2660c56b0c9932fe2b3808d184532f61eb83b498370d8c03a464f8c8e193c32885d5183532ee3538cb98cee015235ac7250d691ae637b86b8996f100420e4cb589be147a659c5db05a932c62c08658995f16642dc47118e2214d2656c56f06f6326a655c4790c9e174c2374ca9864a2f7a646c6470bc609d413b8c8d08e919ae3358736994f0f042d74ca584de31b2651c13b08ad31ee31e836d0ac631ea16cc64703fa0b623a0c0ad076d1bb63a186ec8dfb18f423284630a5e321a32fc63b0cbd19be19c8bf08ccf163432f46538c8e194a2cac5950ccd192631c87410e8a19bc33587350dde1922336c66d0df930163238c048c93119423185270b861922650c2030292320a5fdc24305ed115e3238bfa88a7114c038845685b7191c16d4c9f822605c264ec61d02260aba21ac113085f10d42ec842e9937165c2a84c9986fa0de400e465b8c76181c2c3865a98870dcc6214c9783ba075c2694c958986131c0e3419383260afc17d46f58cda1bd2649c5631823126c31d8c910c921cd433786ed0e823042648c49b06de163431d85bf0b8619641fc8460991f1ce43774c8d86fe0072645c1f7180d0fe61fc86ee99131c2c3a34c878b8a1962642c4c5098e0072641c64704de0b6a640c609093a196236ac71f0da931fe23e85770ca131f62d687370e721c6238bcbf50e2d310e2bd8c4298f71d1433586ef0e8219bc39a86490b86118263cc58118ef18ec32d4c75972e2dac0af8b2a98e702b4638c1fd047931be0c882fe98db187408982a898b7316c3a04c6b8bc610da634c26f0a651c2e396870a8e1f1c3c29a45438a6a1bcc38f87108a67151c2a182d48a53096c10d42278a5214cc2d782270759319e2ab8c658c721922631c4050c3a044c21b46598c761962630c3bd0b55317e230838b0dda1d0c3684c5d8dda316e3a187348d5b1c7c35646778e2a19da075c2730bca03ac1544c59860e0cf214ec02d03ae06640d842938526175414e4c578d12315639986a298a710142384c51817205f2073c0e701ca1792627c26905a9313613382a897e3186c5f84c4b805604c403a4c49833206bc0d685ff052d311e0cc81ae861700fc1858373067531161ab83590731310e32381f70aa103de07180f69883074415a4c3f81c604c407b4c3d807e0d7403a4c3b81c60a3407b4c39812a025c2bd821a812b00a404a46a98e661aa2364c7310d9130de1f28074859b19042b885fb0c990b2e16582cd00e930d616082fa98670d9c03a4c31829a307a617c0e101f91b5e36b85350cda1c4a616c5a5077530ae0a3814b003906ee13882bd03760a9a614c189021605d2613cc0f09510fe6335874487e70fcc03683f8984b044c0bb4c23877e0dac1c54bf397e611d2610c3bf0959307e32381f705b13076323864d183714fc16a4c198aee120260bc11308613056134829a89a31304268465385ae0b642ea853f0ca5304e30e85e4982318ec2c6836f0cb217142304c0f97ea1be2606c6410c9d302e18b801c98131914202837b08dd301e323826f05a91aee39c86ba980b09bc0fe82d498070efc2544c0186c614825ffc63b0dda1bbc337866b0e6a1d1432485250cb12ff6323814d17f709bc16b470f8e721c3a5fcc6430ccd2fde18383570bee0c725fac7430e812fce205840d00392fc6261859f038a139a28dc30b0685146628c80730a35) (ReplayFast.packedGroup 6 0x3c415a86b90d1d372609780f8809f03740a980f28007014c02786890d8203cc00183129b8f12bc2dc43b98d8a1a6a1d9c3b307713716034845a87fb0e4c1fe4dc3913610ec4494dc18af635d263ec13708b531ae2ab8c7c8c2f185c33243958c3a044c6358c9c871f186c2cf81c509c90ab61c783950aa10a9615685db054936fe3d6849b0f6103b607685e49b7b036c0794dbb84ce17926dcc4cf036136de07180f89b6b0a842f24db38102025a340ccd90d0136c6139801c9b3f367c3414daf8106034404b4dad86f611d26d5c1df036131f663e8c649b5307840d74695822e368406f86830d2a041260dc02f1835369e37086249aa312646a84da5880228a26d1c6050876122c20d4da180fa02826cfc6950205367630d84e69b3734442184d998bc610c23a1c3570e85365e37087469b2b084c0d744238646108a609c64704de304a6c9c13301fd3646066809a9b1f1a243494d8d8b1e19824e1c3bf1385362e300865c9b13285c21d8a489acf184c6b34d878c1219726c2c1c5055d360e3a5873f0cbe19742928d818b7e31926bfc5790c9935f60d084cc8be7068c2f984cc8a770ae417d45338a6614ec3264d7b858217d43184d798bfa19326bbc1f3047935d60f985509117158c4454d1384d2344c6274d7387f211926b8cc990aa134962ff8d2490bb0b9c42e4d6f8bfe1342298c53108c1183630686649adb15946324d6b8876189a6b4c6111acf17e416486309acb06ac269488b8aca222a500c5911401358e1018c829ac307f46274d5f8bd2292265dccbb02f93576039806f08b9356e2f48d169ab335644af82df134d356617682e7120514ce2e685d50a6619a26abcd5705da0ba44594d5792be0bbc4374d55866a00726a9cc0f0955333e0fb82d486a70d4c0ea8ccf07a1354630085e91a8d353e3a2866b18c935362ae85ef18c9352e0fb8c4e9a93020c04a4cc986ee33226a3cbff08c2149c2978c6518b6196237dc6fb0df219ac5fa8c650a4a19626a2cbf508c214bc32c4d438646138a6a0c6f508c534fe183833a9a0f345c1df8d070e7d347e23e8d1e9a7b0da42714d3b991e118269cc5710bf6192a69bc6fd0c461c0c39343198ae60c642684d3585620a52690c5711a4134ce2fa8c5f06d218c2698c66b0e5134be1f084ba9a5b17ac27686248d5f1abc33c4d2b826203ea694c1fd05a9349e1ea847d097134960d582949a4707540e6871e9a4317ec2684d1f8aee192a68ec53d0c95346e1ea83730761094e129825100e934661b687068b47168c5fc4d178ac63192687c57708f6192a685c5770c99342621d8bea9a0f19b42544cfb86da1182664c47708dd32ae0ef81b498bf17d43174c4983ce147261dc36f08c130e612c825700e9305e202846e97e710ec3114a7b83e20b4a500c1ed0ded0ece2a283b28e9b2f443108bea8e870c1c19f473989da188a113c591044d1cce31e8c5e8e6309cc683472d8c8a2fca395c02d18911c960148c388dfb182c37e47238c8a32aa38fc4bf1a1d1c7630e8c168e2b00cc50040578ade015a389c1e514f51c4631d8cfa8e0f18f466444db826230ea265c4bd099503c601180f0834b12fc26d4025804a0692189c0270625023e010808e8123008404840938042024a082c033020904260198108820f00cc08341038066040a07ac02301e9027e018809e814300c405040a38062028a0dcc035037103ce01180f2865300dc194432b806e0caa193c037064d197631d865c89bb12fc26e47018e721c02381c7430e0d1a1638a86848dbf1c5436f46cd8e2a1b3234ac7250d291a2e392868a8def1c7c38846eb8e3e1c72370c72d0e551b3e39687028d871b0c37546c78d861b82362c6c30d9d1abe37b86ae8d831ccc363469d8e661a72355c7310d8119ee39886aa8b971c8c2e545358e2614d202ac67b00a919e633c80548ce719cc02a46718ce2015235fc6bf0d8a1d3433046ef8e8a1ce437784688ccf18ec33342d38c7e0b4a330c63b0cc1119631e846488d318f423444618c7a1182231c63d08c5119e31e8466899b12f42664cf1898a342a676c4c319d933061eb8d088c8715b46784615807e18522cac6430b29325e3208cc0992b130464b4c59807e3162639c5a518e531fe3208c7e990316346404c538c8a314a627c647189d311e0eb8c46987f00ac61f40f7805603da0e3c03d038d0cfe01f833e868700fc1a1433d807e0cf219dc03f06750d0601f83408a3700fc28d46658c861992334c6430cd106be01681ae88e7191423944718c8a11c223ac64508e911be322846e813300a404c40978052025a0cfc4c7033d0c3e262830e81fb00ac07e40f9805603e2057c039015d139e26184e6985f00ac617409b8052026a07dc02b01f503fe01580fe89a7130426944e589861392271c4c309c506b601681ac836b00b40da41b1805a06c20d9c02d03650c6e017831a863f00bc18f431d805e0c72190c02f06410b5632382d485af191c16b44d58982135226bc4c109ad194632086508c9b1904326464b8c82192a5fbc03d1929082e0178bf6840f082c1038b229a2b0cfc262830d0bc9344e2a5820304021794688c40708120072687c58709b918b62e885d70c59340e26181c51a052ee61378c9c867318442cb84c30a0a0ce25a2c03f085d0eb61b583bf07592986303860914c108ae5a2822b1771)) (q (ReplayFast.packedGroup 6 0xaa272ac57b012a0e6a729c59309c52b3e06d8ace9c6b0d2c18283a31c6936f608a8dbc86130ecc3a18307061616741db40ef86360c1c18483b081db03bc0764e3b860a38ea0dcc3a31c7506560ca81b8855b0ab404b4e51804e0d2c65c49f993f20242727c35b00e93936353817e969303445a44223896204dc22e4219843214fc1114e4b87720caa724c1371c4d0d8e52f8184863b0d8c18e4e47872e025a722c1390c560da422c4e43819a025a720c0cd01290c1e1838357063538fe1b08454817b02f41c280909c7b01e40484e3b86920c9a535c11714d60412710c1e900e92b3e08a8e21159d38e603b80b1014138de03f80c5012d38d620c83269c670d2c1e74e3181c6388a003c007001e01d2147c0e701f10a2614782890bc938be1a483a3079d38b6308860f067d31561f08c549c571674272404f823a013a70ec083010a1542428c3a70141202e117809e8d1b075c70e402380461a323fdc80b0ff60b844284e29818a0252713c029019a01d2078c0dd050a03c2712c01b066a071a33cc6790d720ad2711c13301f138866c780f29867035c6194e1f804e0d3465c4b0d82c2055c5864db582c6055c54d4b018a9613042638221012e01ac06781b104352b8658084a3160d2aee0438c848d2b02cc34a42218a96088255ccab915c20a1c55d4dab8af235962e8864c844308845fc821e85770aec4cd4ad9956e048456c4a3989de28e268ac283023e03c2669c115159f036c08149558986255456749d389d6274a4aac4f512a713b452149518982130c4a8895509de254a55ec125023a2af2346ccb90d1a03ca65ac02d005208825fcc4c1098e36aa5a7c0f9052d2d3614b82a912bb04a407080f892b725744ad4ab985060a0455c4b4b819601fc5a4c393012d2ad60b0815715692a9e05c80c1154d01660068059012d0a36146899a968f086c15c899a968701fc0574b3b82720d6c22e4b398d2e041257bcb0b0f031304261878095ab04bc07f4acf8982130c5248a45947a13ac5224ac7820a2ace372844290a7038c07e47818f02214c425c4ef09ea212a4aec4eb12b927e633e817e9337130426385a09323045c08248598bae177c218485596162c0c3108af090a71304261885309da2132427c0a7076d1efe26084c506391d463a8875300e91ed62eb85e119a51e2e2eb85e105511e0626084c30d6b213c42c84eb10a91abe09880fe899f133c3fb43fd81a20ff2125c6af049519de06883f48c53052c0a38c848b4307840d844e18caa27dc4fc44cf95aa2b3c1428ab6882f2bdc57f8417158d10ae2d08bf8881f16043008c76867717fc6b2430d8932123c4c842b7931e124c4cd40418066010459c42a38cee110a150c6790d723102022c5370a7e08f2020c035167e00dc5a48041053e2d0c02285f9056e2d34150835d05450a862ff85f9006a2cfc01b8b4905420a8a15bc12d084e082e1ad8458808b00d459f829f1686010401b8b49185e2cdc15b8b4d025a109c1ad8459041617dc3148b47053a01145a842b7985e2cdc01a8b3f053e2d0c0208035167e1e041428b3d053a133c2fb82a396a218843df42a183ba32d2075c3070639011659e828509921e2a020c035167e00dc5a48ab3008204b4213835b08b200ec15182a1053e18bc26f8d14808300d459f8037169200ec5598ab1008201cc15182a1037e011468a4041806a2cfc020829f168501061588041167600d459f803716922acc55882b700da035401d82a3054203ac02285e51a2a0c3420784e1067610a61bd83b6856f010459d812b00760adc3a78074856f010459d8b4f169a00dc5a48359169612840c887b4808b10a421585e4808300d459f803716922acc5588041085210ac6da4041969a387c0bc8035167e00dc5a48041008601143da8e2109be2d4414f8b430c420adc35a86a50309388601a8b3f006e2d24559803b05460a8468a83590975387e2518b4e9c3b06640d64e1b819e02526d1c4011b453866137861b0551385e09780fa9c2b135c0f184d0829f053c6b14e13826603da6edc5eb1bb50f9e06780d707390c562b683e7062a0e72707c03b007205da646c14d191a383a708c37708ee11ca707c14d1c1e0b6a646c5e31919383e2a7820104061cb2706cdd10e4d344e30c8d128d3f1a1434f4e0b8c260aa2704c6091c0f10046a345bd8cc616ee2de85370b7538162b683e90b651bf625f86fc98bb319462e8c3a9a63319469886229a6f160c25f84ef1a6d1c0e38187349c071cf437585aa9c030fcc5f24c8d88ea0e046464dff8402301a67cc60919f10aae0e182aa94ab19d452a4dfd89ea188a6fdc5571a9d37e60408c829bef053416b4df58e8e1b843114df3829a36b26f8c37b076137666ec84cc9bdf099c30e82a89bdb1894370871a89fb13f42c985b29bd7365c63b4d2f831e34ba6f4c1910975379e1b183209bcb16042ac83c90b55378e2bb8d789bc3090c2d64d358e921d1c38286e1099a18940d08d349bab37543a44ddf84d2305414a813101f137760d5857504351c6638087189b4f369c3a34ddb89ea132a6ecc7010e5135f63828d7c9baf0b9c3f74dd58dd616b26e9c613057631326e8cbf50cb1373e38b86589acb15d46b24d138c8e344a004c517001201d26e0c3730b4a37026e6c59f0475372e06d80f4873f14dc2a2839c87370e7c29e839a8d1f) (ReplayFast.packedGroup 6 0x28e260cc5fd1af230646064d758b4a35d262dcc5b1a99312e2b785b48ca315e432843ed83ca312a0c1c2c7058a198c03a83ed0b7106061268ddc80930604024818298a7101423a8c5306ee12226eec1f31bb93aa642980fd04ee0b5a0f7c63f03de0dac7544f1b822618742e985d51e353ca63008cb09e4f1c4467cc3f919f13c962c08cf89e47096c32145318c7a19643a385310e89387e1eb8e1e9e43130c28c8b0a9da7186c7694f1f8102390a78ec5791af132be12a8cae9e373bf463647218e421bc42304f198e82153c11e4f178ad6194278acc4705493c4e13382b9054d3c4612d82fc9e1f02b40ba4f0d8a8e087a785c56909a13c266a5826f0e560ae46b08c4f0b9a186c6ff82d7169e14fc14b8c9512ba0a9218bc317061d3c1e2bd824d04391c7e276871e9e0b15bc10f4f0384ce3c0615c8c6c9dff30146ff81c68e57322c13782b91cbe0a9c4ae872a9dfb10c459d8436854307441504efb83e609346e64ef98aaa1bda77bc1d904c536c61388db09deb39dc60585b89de715ac3254c09891230226f3c02d00560a6a190cde706420d7c2d94ef19716054c5b945318e42323c2984eef8b2e0f5c2db4eed8b1e31da775c48317d133b630d8cec9dd3075c0e34ee787f230ea772c17502e2021c0574ee386c21172203c431085e101c19e4ee1973e2dcc0af8b309a1f17f46874edf87ae0dcc1ce4edd836e3b22735c70d1d9135d62bc8dab1ae91b5e36b8e6a9db700bc01684d69db3186c1534ed78bae09bc641814919c605146424ed58a92179275ac4771d693b4e2ce84e29da300f401f84e69d4315fc7504ecf86da0e2a766c13b05b13b2e0cc81c69d9315fc277860309b913562ba84d499c333840bf49f980f202e40aa89f89d8f039c07e419f84e2067a762c37b08e53b0e1e08e6a9d830dec3a04ebf822605ba395c72b05253af620285e49d23006c18b8e909d7702040a84eb9838a0a9a75bc06f0a453ad6708846f18553ace2aa84f50b551c6638c85aa9d6325740b84eaf836e0ac4153424984d60922756c361063509260fa82489d3f0dcc74f4eab805a00a410c4ea98ace1bda753c1311b6d3a960fb826905b53a8e1b78468994f160c6534ea189de16b274fc3d5076d134e2ff84d2951f2a3c54084ed150d3a7627a8a8888cf0db42334e9b9c3a025a605c0cf01351b1e2c285ac89a715cc2688c0b09a5015602a86c7079d0cde01f8337003934f622c820b1a793a662a184669b9b07146e64d858c36361253fc4ef14fd3a5e01d8a77807205d2533c30709a20d7470a4a0b94ee282c24b8a669c2b385429084d09d2b116409681390549325664a81c69803134c60084d69d2702b40b94c0b8352302a748c4d71c2a06b2746c6010c12286270fc56d0b2e0dcc66083b11c5203ac1ce47418b4a1d026efc1fd05b534ee67c8401093234ec3a24da98bfa09a460e4d7d8102026260ac4f50bd615546ea840f04861d246be821a969f09a45a780e3182a36a414b4b4f84d2377c0d7806f03c22d3a620c25b0ade16e2595cbad041a2caa61bc0a70765067e0fd81c1033d1ab62ae85ef099910362388473081a0e0400e446f88160dfc2374249834e067a123c3eb186d08c66ea840f048e09243a48c410d5a00d401882309883103c3a487050dfa1d1c3708dd509ea18047468623024e387c35b8c409d1f165c1db4e8d89ea3a2e6d3840e9bab16042aa840f09ea3752127c987106204fc512423b8b3207cc127856f04760a7410d471d880a1c72744c40519913a1e3288c0d0a6e17343344df98abe158444347238abe15544dc46bd8ca214f439142d38c76163c0f882f10dee1af437982d30b92119a6f6cded0b59020e04c80831bf13a166cb840e99cb0fbc6724a3983220bf2347c4f51471002628a8008823f047c3474d378c1634da399c36d0e651a361a8868c94d7037c53542b7861a0ada580c53916011cae0eb872a863300b418c4e69857239a22bbc47b0aed03c608f80f090a302dc4284d2d8c0634b2741c36108b136e60f18db89bb70dec237431586ea0c5237ec5551bb5088629c82208b13162437e44fd8ad213f26cac1df1b29348e3038d229117155c445471f8c0e1c7a38ac1150e29339e3098ce689b700ac26d4e2980fe38a21abc12f1b6d0106018804081d70d5c0754b43818a2d0a740c3610f7d34fe1ab8d3e98b30d5c62c4c47805a311a1fac5a5015a0902136c26d07e939f609f84648aa7154c73e8a2c8aa7157451a85530ac2225c4158d79125a3a0416f89809d03154c0fb8cc69cff0fe43304e7d9cfa28d42fd8d7f1cfa28d42fd88970ab6325c5184e7d8aba28b42b28897191626046928e7b85c224b2692c26705723492287c50f0bee33a2665c1e5199539e61b385b103ce148a338c351018619c273bc0d1013539d61b284589adf06b46b781ae9ce714f41db468d89420e9c1e74319988e1a342ff83189ce315bc2db4e59819e3962737c0d1072636ca736c5370a8e086a619c1e718650fd6135801c8197032c1fa45518b2e0dcc2b685509cd70dac1c34e6984ce0a52733c5f51a3d399626284c30bbe175c2168dc586b20cf211fc06d1b8908e611f8547047115de1bb85771cc711bc2e9864a9cab175432543999caa0e62730c2e51011395e1378e569cbf0ae46264e5d8baa0aa272dc0cd1cb3020404a4e578582))) (q (q (ReplayFast.packedGroup 6 0x179c2ea85d30b9a332451a82910e8e3c0472f86e30dc2286c7d481010876291c7cb86230842292c2748d42880701147c085f90bfa17542e98403199228d47808a1b08a63422201c5fd0f821f1402283831f02260c2ff85f90bce28a45008f7314963ca42aa85811f2e29143a48745024e1c143758c8f0dfa13342d585ad069a073c06186730d820c4c201837108c1280670f80448afb14641b4859d1d6e34f223fc6ed1a890a8e0468b30808b0114144c1910a7501162ea8f011f02260c25e85fd0baa174c2e68045137a157c1448df71ef6262c4f4829106d61d2479f870d1e263e7c47042899f0217f451a8a1b087617e4229847f17cd01161448f810c02260c2f382a31a9a1cec39a86e117ea330c32c857d0b1a163c2e780450e9b285475c88d6808b180437d8e09087623644ef84a90c46095405683bd09d201122e7ca1f1c0e2842151c9830bfa174c7bd8c5b05233e043008cc30cb216342c789e31d722342144c2891f0218042fe89b91496356c39a8bf5198619645218eb91f350a262fe82891f02260c2f385d31e5215542c084f51f2e29143a48745024e1c14375866b099a16ac0e782a31ef6353414842a38dd613d46a68f470b02155427a86eb0b5616b406187050dfa0d3401389bd0f8a28a415183d386da34ea148cf3513790a260c8849f1f0218044c185e71f5a15745d08a01051210e41488be50182353439d87350dc22fd43138659024616340c286a70dbe188c27b83d2852312bc5f6428993063e040c88fad0aba28045d085d30c0217fc2fc85e70ba2173c2e684bb077a353439e873b0e6a1b543708bf50cb214bc5f7874d05220a245ba8bb102c213241c3881897df18945f782b11cf20bfa500cf290b0213d45004fad83223e044c185ff0bf217f43918a4b1ee63ca42c08a019f2e1d2421c86eb18c212ea2b0c56114013eae2c98e049f53330c7d3c7471d5f1b843858f81130617542e6871f1d5e34b27d2c2b906013d061b58f409a87164c6a14fa398b63ca27d0c2ef05ca20127cfc1b7038a1c7c5234f9d858e28927cdc5810b1e23727cccd610fdd3e5e3008f291b2e37f27cac38f11c93e4e09f8f929f1702b47c54f93891e19227c8c609107d3e3e2ea85cd054d387e79185ff1c3d0b1e2ff85f90ba617442e785cd0ade096c755830105120b141638f8f1cda33941f785b51da2147a7c7c56f1cda16e27c6c5d30b9a10da747c37b1b5a05b47478f8b99823dea7c4cf231c3d3e1e2fc8f1a9f0b316c32c4f818bf23e042fe8a4e9f033e042fc8f0913113e062fc8f809f07160432f4f8185ce20ca7bdc4891bb535566a68982947f16740e183b7076202a46aa46658b9a19924c1c5ff147e3dec4c14a3f8bfe28fc173882c9d730ae475c4f7f86ba078c2914eb98baa173475c4f7d836e1c0a199c333086d3dee2e6872a9ef312ac2548123018219e27bbc5d51e0116de2cc82550b6d34c6301855709de34c2381c5571d921c0c6324a3f8bfe17f451f4045808a16da7bac58d0936196273fc4991cfe1c426d3c36f1ed929163008da71e5123562c1858511a9254e51d895314911a3e3478a449ee7292c52784f5147d2a0e27784eb15053dc679483c9184d3dbe1d88f0586b60cfa6c1c25b1e0931ee63d8d830cba1bd42e28cfa9c430d9c7104f6d8b1a34ea7b5c5811a753c661bd8c2c8e67159c0468732984b114c5f547378926182465847138786155c254873718c910d608582bf05510cb630086588113044c30e85a5015a30940ba8f191ed607040de8f6d1b3610d42188089065a178c11e871305513db609b807506b60d941d94f6b872a32741fa833303fe36c278cc0ad0b4a03540698f189ed310240a845e58026005c0a843b5815a0ed204fc077013d03b62f280ed08d605427b3c12f01ed3d9604c8d7d04060b6a7b1c01100d203ea683c43b1a0d3d86200849718753d662b68f589e430db437b4e9189823c822b9c5731d213a3e1ef8e8e8d1b02dc3464e09891e382276fc56d1dbd3b5e2a58ed68be715842f94d7b8c2635ea7afc56b1af13d7661e807500720eca69ac5eb1a6901ae035852291db2394476832511a53d6e16f82e310e934166828b9c9113222478e89109eb30fa42dc4f5787ae0ec27aac2dd116d3d4e03883f6981b17f4606441f806e00cc20f4edb8ae23b6a369c6d3095130b60568c2c8daf0dac36b43f780d20fda7a8c583078616aa690c31109d234827a7c3bd0975329e2ac8ca69d67160c1e18eb2915b22b478e894a9e9b287c21d8a0e9e9713a41de8e709e9312247624f47937a37945254f458b0216aa7a1c5591119308624a8c209ae3165c6b84ac782362b1a475c24511d53d0625e855f1e7f18fc2c781f10ded37f62f58dfc9aeb19046ba4f3d87be12e2773c47309363b9a79dc5eb0abe13326d7c56f1b5d21be79d886f05be1fa279dc2dd05c61ff26d7c25b043239b410d8daf18811af623c86bc9aef02b412685a51aed3ce621d84a89d2706447494f3784aa31ba797c3e91e5d3cd61e089e899f7123c67d4f3389de1622233c13f08cd300e24a8c0299e7165c2b68cf29a3b12541e184a899d715ac67544738b1a126c330447188e211cc2e98d1c9e5b163c7964b5b96b6055c0b18b551b662c5a798c53d0a8a16d2797c56d195d39d625b8e7509713cb62c688d29e57093451c4ddd84aa) (ReplayFast.packedGroup 6 0x1b461b486d08dfb07a432d46d183ce0f32004c0090cc2152c15c899b0a52301c37e8009057225944cd86610a9614a460386d08dfb1bf452d45298a9614e429446fd85d60b9448446e98a8214e42dc46ad83ba071a004c6610d5a0022368cf551359002636887b50cc2175c2f082a9054e04ac2a084c10a72130c2dc85b506ce03540ee80090a3d1b4626186610bae178426386d1054d0cde12a83368da30bfc12f8255038d1b0612a82fe84bb1304263802d03be09740d746ad8bae178412f825517ee0a9a305c3d9090d047e142811e89bb182c26e46618cc21b0435646618cc21ade2e88ce88cc31adc33046c18cc20b0435bc6b71d211afe2bf8583140508265718aeb04122ab235bc4c30d6e13d42758a8a8d6f13042618a7f150916a62d48aea8d67077c0d746b18c620da462446ad8bae178435482a68d5703a455d46a98bae130426185d10a320774318866586d21472330c54b180e26a429c85d10c9a2174548465b86ce0f3232bc53f0a8e16d219bc59918e1076e650826f05ae076c0a283368c972dac5b1822d166d0cde2fe8ed71772070c30e826f19c634446098113066e3e320edcbb9194a076c77f464986ca3332310c5371ce517fe5568ac102be2b7a2fec5fd19161da22fecf030eae0ba43bf45f98ec20ba43c945cf880235422b0c5630bd213bc7018d168abb145428b80748a6b17a469845278b2e00fc01c8373197913e63018738865b163419644f786de34ea273c35b06ca0ec2272c741080630b2206c46f18561032271c03b007e10da265c097013615bc70e4461807e393a220cdd10da110fe2bc864a884317642f1843487ef12e473a836507ed106e2008ea288070d6419f43d98c8a3b5423a43d18c0e19821c6c4bd1df10e261c6852707110f3626184c10a3d09d625e855f06d614d2100c27504020b6a1e2c401093218246a343298102007218ac6451d790c4e2e485c505e21afc53d430b82e2021c0ba42f387b2213a163c00504d2379c68942a193ee27fa148cc4709ce3dfc272424f84ce001415c8b4c8463106c65b83290772040a0c1c3231b4502261b98f5680a335340d0873d0e0a1ab2002c665000a20dc2fe8a5305ce0bbc4c68c8b113d011e3028bf2808b12f42b0404380da0c2c1f340258c023a146fe4005800a1754012848f0926010c7808a0e8087010c01280050926127c7c38f0912f9010e00280250926125424f80451f0217f42f385d30b9a011c7bb89dd11ae3e2c78980431efa285a023c5fd1f0e286a022cf81000a009424989830bfa17540448420804b01140128f8113063c2402388db01122602023c5cd1cbe3c242ea8f01008e3e040228025000a18044c185fd04f2179c2e98cc9030623144be87990f2a259c2c7849d12e63534747873d0e7601444c341839f0201144c180250112375a028c7050dd61b8402840898c02163c62d82f118ed011e7c080451306009400282790bce1754023858f0112287c0c88f0912fe07c417882e504623e7444a4089800a175424c8f010baa001401280470b1e3e04022898304f2179c50881911e1225f40f882f105ca08c444982c7142d011e46c8f010932235a022c0250bfa00142ea80451452126421040458bfa23842fe85cd0e56262c17881f10b1e00147c0898304f2179c2ea85d31e02286c72f849d13d23a3c1188a4a804b00147c089830bfa17542e985cd004a28d415c8eb9189a0a9c5238f9f09da1c243808045145233244ae89bd1e76068414940458f8e1f0c24d8499008a27a2012c5cd000a011c04485d50b9a0ae415381b71f0208942f38ddd030600943818a24830737742ea8f010b9a0ae415381b71f02089400285e70932010c3818a168113287c15c8499189a044c5084047808e358475c8089130a0b9c41740899f4e196a028c55d09ea31ac37e8dfd0c4a16ac1a68127079a0a82023cd550e7a1bac39d80050cae3e044c1855d044a0ae475c8eaf145e010c79b849d1486278c27a8c611d8101160448a1a800b174c022800519923e040c186011306179c6a68bff0e6a2fd479486590b1a163c0238a251f3635841278648808f387c79788d0800b3e040c18601130600142c68f84800b3e040c189831f46060c4c18d4d1f0218040c1873517ea19642c7865d0e7e19b439d86e10e7a1c140228383130617f413c85e70ba6011c20880051462236c4f08f8b0b9d00160028d6a808f3e0430086590b1e330c021c5d51e021d32012c8d91d72288a002c025000a0144021804708823de2012c4f9039e1ab2002c55d056a1ac435986b70d561aa436086df05e60a4431186ad099610fc189800505ca0092148c4f70c4212a425580c107a108160c882fa832f13d452241838c763e044c184bd0bfe17e42fe82790bce1f143e0840313d216341488a2906de060c7b98a4b1e5215547cb8a450e921d1438781270e0a1bac37e84cd0b5616b41a681cf040a065c1e286e8830717f420189e9052228a41b780451f0218042ea84611eea1d146478183146a10ec21041838bfa1f1c3e18183131639f441a4183832215b42ea82d7189e07dc101820114720bec0a28e590a8e007418a818288c301142fe840313d20a445148f810c02260c2f385d50b9a3dd43a386e30dc2188c27484ed148e3eac2c98a3509c60c8c6d184219e02286a148c403008a3e0430089830bfa)) (q (ReplayFast.packedGroup 6 0x19413187ed005a1f643b78789048a19c45d3402f80c600bc033857903e5019e0178063047a163c3eb860100ca015c03387ed0c3e148c0cb80610016098c2fc85fd0f6d19c60158029041a0a1c58745fd805200b42f5855509ea2e946f68b2505021aaa0cbc02f032e17e622b813b00ae08f42c785fd029a1f4479387d4832f090c755802f047a163c1228457027617f40a6876b1e4e1db2017c06500ae019c03187ed0c3e148c30087d7047a065c015802d0ce217e412182451d5600bc3b387630bd613d41788e8b05020a0c5af467180ae1e743c682df0eb917e603187ed0fae065c2fc86810f120b7c3ad45f98c0208f42c785eb0aaa13d46ea85ad1bda0bc438d87790d9e0a04266455f82b22e02031c1970f85015e03180570a7b00a4016820680c7015c03182dd05d21d5402b806305d208f4014802d0abe14f422b8b2b0bf20a1c5d38b2305ea2e4408e8c510d421a446698b77053e2e8c117816d167917e60158029005a2d841068b168abf00ac016828105062d8229ec02b005a2ea41438b6480c714f43eb8c970baa018c3bc823d0b1e115c09d85fd1bee1e14793878680c71f5c02b806300c2019403382e30ea114f60cb853d0fae1e4a29ec19700ae09e42fc4057805200b402b876889af15ac19ec5f50c990cb62fa8d7e847b002c3ba4197832e1f5c3b4877f05c2322c3cb41f383ee32d20cbc7d705d61dfa0cacdfb1961049e00282c90c5d00be3b987ed0edd007e2c085ac8017002c00f87c2801700bc093800b19ba1dfc0d181970f4e00a401681950ead065e3df8769032e1ebc2fe87970016337416e877e832f002c733806300ce104422a8d7a832b023459141278fda1eda005c00b003f007c60287d712a1007e42e87688017002c00f802f8f7e1da2005c01f001600a401687ab0ee607cc783401f8f861fb400587b70a7a1ef400f85eb005600b43d3877f000a3d7c68782931a3e1eec19e82b1032d007e174875680171f0c03380650f7a1fb43db855f0bd614f4300874f044a007c00587490e8e1c1438686eb0dc2135c01787b90a3e161c2768d230e3e33ac3118f3b032a1eec093867b0b5a19c42d5402f871e071430d8efb09d23c4c3b485f30efd002e29e806500c60184033802f00163ca4661832d0f761ee43d682550cde08f226bc5eb0a7a18043128d2d09d2135a4a8c2eb05ca1de23d9cc03181e0cb23d8c25518e51e8e0fe81c507e91e6e24a832c8d5708343b146818f361fb43d144d7871e1ee2203c07701621a0404f402f8b461aac03a87c9005e1aac03a840709ae1ec424c87ae847b02b42d2823d0472153c0e284e489af002c78c833f0c3607141fa81f303fa3c4c3cb877f05ba1da2203c6ab00ea17f478187970eae0b7c3bf433d8f62123c3d9402f8d5601d44a88dbf0d5601d400589590226101c2fe802d005e318c19e84c31b0a231418a85d509ae305c22e84790f2e1dfc17087c292b3254435580750f5a12743d749518d5601d429ec5a30f91135e1c7853d0a9e135c6e682550a4523161c781c50c560a92203c61d022610c420385e31b090c5630e800504ce0c5242ec24d1d551fb62fd8eda8faf00141338de68f7f07cc2bc8cb4855f00f401d85e30bb20aba2a2c03d0072153c2a282408d5700f401c803b04720a9417a817489b3032477b44c9828a09dc6ef428f9b260014147432b83b20a92026c04d01d602e405987ed0f7e2a9c54a85a90f322aac550885d154a0c1426c84c915321aac54d80df0fae0cac1dc89908faf2174552841915511aae075885d154a0c143a68a97155210647258714899302e43df87ed154e16a455580b3152a1e64550885d154a136426480390d562312264c0eb0982130c01684c90fad23163df80b90fda02cc54a879915422a9c2d48aab10ba2a9426c854b0bc2130c54d82db130a0b4455144c989922a7a3dfc0b30f7e2ac242ec3af10c11efe42e85d70f7e1fb42f08799055d218626184c51b89217603f8039005232140bc810f02e116a61b385a88fdb02fc575469f869232e233ec15514d516c60aa8e3c812719f404944eb904e20bc192881c885b055c5654035806e00d4572431d898625443f684eb09ea256216ac0df158d03ae579831d0d3e3a042eb85410a92177c26080eb085a0ec457c8afd16062c241d182d4863b2bcc7408af3063a1a7c2d847ed8986256c4a8469f8d3e2bca2d8c5410a7216c2384c7090f9d16c62d9862d15ed16a626084c30b623122270cb0b0b522bf216ac41309420b5218fc9ed09c10b5657989ef063e0b5220bc7ed082d0b562a585e113ea0b9c16a89748fdb1fb4209841515851fb657a841915891efe01d80e906511a7e1af87be863b1304262831c8d031a0404741438d3e050a3e3c5d70bbe00ec01f84328f8b0e4c24447c1872639da3a6c0390e99100e26184c508050ca626384c500520ca23ccc1d9046a2fda3cac5e10ba20a5c5fc465b83ba196a275c4ed09d629223b0c5d70ba218bc31881330ab91ac62eb84c109861744358862e8e9b00ac26384c5010e038c00e47418d4205f239cc73905da0b7c4d6473990c20b84409472b8cc21fb218fc4c1098a174468f831e8e1f2b5c56884d915b91c265858ae709b22be2381cb0b15e613245714701828a052464246618cc226b417788128cc30b941718860801317443308c970011) (q (ReplayFast.packedGroup 6 0x1c546c78dbc875f1a4466942c5858a0eba3efc5390a920e72070c0e11b91072e5db81cb17751f6647d894105e222f23ebcd6300391f562498f708fa3058c5864721891e35cc39046158752185237bc3490746185231cc1cf03a22e9a2afc55f164d171e247883887130c441c445c18aca07b431c836f0b22170437b86f30e7a30ec2e18d6c8b83171c2e08c5c8e2717a421d871286bb14641ae8c591c291eee22787ba85170a2c61f43878ab21bac36a83871a4216aa3e4c0050986186c6dd47c3826a03542914649807219220d6c19b03590b561a882d48f7f3474607879a8f7b17d425c43b58b4a0ed23ddc45104a631ba3dcc83b0932210a399c3c90e651dfe61b877e8f6f00ec01e82a48f67383c0bb8171018e01d23b0c7610de5077601e81dd00e91ebe36a8c8f0cda197a3d6c16502c62d6226bcb671652059426b479f82d20bf22fac3e107b601d228ec51d091e124c49b451d9286126449c4505929e252c245894089af2d9c5d5850509ad139624c849b103d135e14387da865b17d46748cd10bea193429b82cd09ae079c196851d0c1e3b443cf432d99a20cb426b84e50f5701b403982628f1b0f0c5f24407926a227c16e898c841b083420344e5859a135c2fa8d7b0c260b046748d3309ca00ec3c647a7827e3c9a3cfc2c109c9115630b89be854327dc150431f80e601bc22a42a1863e0a84536479d8b2e10a23c6c2a5118a077428e455d831206342ae465f86da15641e4865f08c906be13581ae8d9f0ba444243f59e120fd429989348c7b058458f427784ee051416b45258bd61b3c37084cd0c4a0684158829489cb149417c43f599160fd429982e9106d0fd6299889e86a718f474c42ad83c607a414c41c189ca153c3ad81c107e909fe6fd873684fb09f413f8b5c84231e3467741fb8876011c2778352830b07140fd414180f205740a0411f81ba047a068c0d1042238741564103830a297c08147218c02123c32c4667892a1eca32fc4ad02aa3b3a32ec36d1ed50d4e06086270c46048c1a9452b8a5e14ac39043398672123c6a045bf84ce0a520ffc1331c7d027e0588ce1013d07ee2ce8d9d066a02b412081ff03f61dd400e810f1b090f461788d8c875f0be40ef829486730ce45ec40cb86b20ebc065433986720f442fa8d0b093e117c24045258bea317c318867b05f51416594820d17550f46247874b1b163e0c52483391ebe24c43d38a1903b6262416f88328673123c3a58d87091e1d2c6c583390e7e0f44333865d0cbe16fc292858f18ca1e7219cc48f0e963e0c39f879f0f4e199c32e865f0b7e14942c78c6506721414502866f14c51e9e247874b1b0d0ce647788d3067223923cfc48f0e96197c3a5873f091e14943cf8d810cb91e7e247874b07a2291a282c58f0a0a3e5419c8d031e591e765448a6511e219bc50443d18b0e0f423cbc5970ad616ca3c9c1a91929075e0eb8eca8f2310d461480a90ee90f8e1f1884e8a1306fc2848cec8f1b10d43314789831a062403a46c7848a1b1a3b0c63d1e4115ce2b9801c804300840138760831f062c0c780748b1316246448c808ecf184c16086310baa18d40c88cef086a1d9c25d47878c560c023b0c3c90711002e00587608c93002c324470180161c022aec00b0ab911860058460881b002c2064785801628fa2dec00b0b791dfe0058f5c8ef3002c6b84775801636c23b9c00b18551dc60058eb489a7002c269476f80163232123c00b048d1db60058ce484db002c136476b8016332a3b4c00b18a91d9e0058c328c53002c31447638016366a3afc00b1a21094e00582528ebb002c61c46638016198a3adc00b19311cb6005872c8eaf002c61e401d8016007203ac00b00e90b2e00582ca8eab163c3a7475190ee224417387de8817102c20283428207046408146ab800a1aaa338c0370ce100be1a8802e8543127c150474f8c1239fa2eec48f18f50df62ee81b0832f0f040cb43138b1e0c4a179c37305e501961be806489b308d426c47438b02235204fc0b1013d1c7e0028e68852b001414a429b800a0a6a14bc005052d1b960028db8837b09440de82388d9b001469a46ab84ce2d3234fc005169d1a062ac8ec28cf7002c1b481e719ad19ce42884a519c119c6060869e83e70e140f94615822a036c20c8001167100be250802e8bfb0b5c64185d50a7e1932091c1250246189a1cdccc91c220ddc7448d3f0c2a0d641ad8c45073612d42bd8e5a8bf31d0c76f4299800a0a622d8ccdf088514f62848cfe8a47002c7104433883229aa000c6850d9a0284000832686370d2c01380c1024619ca181c38306060c6a147c61d022610ca142c6010c0e29ba11ec5e90be224c210cce111c6d07ce05c85b0836304cc147419786d6160c1d540ab802a00640a8408b82c23452033c11b020901960ff80ab0115018e2bc8219043e066c0d84061801601d466581e70c5d015e00580d71866332c317402f8242105422186e50e29002e30b800a805b17c4633400b80161f22015c56b0b7100a62cb83df1be1002e031800b065a00bc3eb87910af232d40fb879f05be1d7a005c7690a7a015c3eb8061001601941318029005a00ac3b18ba7041a2c9a015c06100ae002c0328263005e00ac01680670ee22e9c5b1828505822eea033c23d00ae018c3eb806700c2002c0328263005a33f2033c0610016) (ReplayFast.packedGroup 6 0x20ec2ab8d4f1901212617388f890770bb417388f690470bb417388fc8ff3064461a435386da0d4a10fc617043d09262ed8630843f20ac1248a36802f15bc0fb8c31183e096c00b821e8a870dbc2a18f6088470b5c2ea8c968493092421187f91ac2284450f88db0b1e328c79348098b1e0f4a211c2491916225c174892c80b304042114017890a016478f80168a8b13d42f9438187020dfc2a247f997fa09222a2c54500391aae2f883c48c6b38dc3e8424993021fe41248f5f05be24b20cdc597192e36ac3ef8daf0336297a124c7f9065a28cc5088a371462092446d863505c6225a31acd771df6278428a8a2e84930cb451b8a3305e2103c3a4870d05be24b415c826704921aac4ae861b054a3b7451746138b0e1e9a20dc13f0835145627785888423184c16086310c6a1edc2ea85150aba08423fcc98105ce28d2283c5930c36141c73883591ca51f962958f268c7b059431e47ad9a1a2e4a3bac5df0bae1f92235c7ad163a058458a439985e601d21bbc4df1c4a3c12057c087019205b44c180ae81db0d843228377073203b42358cf10ee91f962f0862907b107460df8e2a839b07340e88bb48337066c37247df84b6312a2a9c0eb06221f7a289c9e708762772288c881087621ea0a5c14b13650fee038806907f510fe4c4843b12f91036494843b126109b6289851100e909ae1388e0a834f252c620414b887626ea071c64506f62544503401794d6038c0a5826b0aee28dc508840d093a005c4f08ec51bb6174c210882b087e03e453f414b94d6038c1968f171a72154a071c0e314d63c24645894d10da1fe2071ca6b01c6052c1368ec5034e3ac44d641a7834e21220a5ca6b01c627fc4048b8905a22f5a071ca6b0296038c136c9a514ba0b9c24540e3829629ac4158b9d154a058c0718ebb165d09ae5088a370932287a124c2b9052d052e535814b0fc9069e41d849d1045052e0a3814b081a11bc457826b0492069c1368ea7052922be5358aa68aa728cc51b8a310aa628b42f584f50b023ca4522874905621bac6f082f690fb099c4ae829690db253417682ef10d91f963f288af05de0b9c43e48af915e0b8c4d14aab8572069c2df484785723c542df47e5908e39843f247f98ff20bac3f2494d915e211c174894c9553184c72b4aa7946a39ec4c04a7b9066216e21d882690233d34513480d9f2e2262049c0b9012520061788a7a8fd7204440082dd0fd51fa6406885b05ca1fa2552cb9d02c22dc2437c86f10192a8e2e68e5c954321bc43f82e912052a7e2ab855b0fd52a6e39c890905ce25923fecd590ffa216c170880c80d701b403541c5838a0a92155c77505551476059851c9533237c21d88d6875f0ebc3504a978e72200a54ac35f06b20c3a545c2bf057a01d2542c2ef10c51fd617282eb0fe92a0e3008e0d0c4908865808081044129fe6be8ee094fb16047934a6f943a29b621d8a5083eb19141bd81f5140d29ae5cf8be909462fb252fc64519591bbe6488e0888e71bbc23949a5856e269252dc8f105e226aa503c56f19351c062a585e10e020b6a042ce29013239dc04283b682b32e34599815916e9275e4eb83bf140d295e2cb83ba947f0af417f4a39807200fc1d94a2383860072505c7b70cc528262418bec940715b47774a018aba33ba115c5551bd908a61158229045a2cfa2afc55f16c527ee20284808ce701f4339415f82be2d8a4d4c32d1323314c241484581be2642421c775055120e6059817e8ce70304339467d817219f21f1c59707c51b1e2ad86c6873711dc1cd457f8aae3d42195c2bd06550dd608a8dca862f0dd418b40898b2e02221bec5d906f908c62e4823080af0d9402b45618afe15820b7c95d02dd03be1b080ee90431c5434886a102f91c660898174891b1c642468825091e2082246c48d092a211238cc8491046126c42144cd8e321332272c9a909ca208424e88389353210442284971049212e42589a893e7282c4fd849b093227ca4fdc9fb093a295a38bcc790e2e007a3dcc4c5098615242a08f6e8b8f1dd476c448b8b8e212424588408b8f1ee424585c693ff2e240ab8b9c93df373c2d749ed8aaa156c44c49d385061fd2392c013033a1c924e7cc1f1a92320a4e5cb9f166205545c549a993a6273a49cc9a91725030e05b80c316811f5e49c8b530fae2df249cc9390fae0554588493992722d5a26acacf16c5057e0af8b268427084c26a4061819e018222dc05f00b6116a4d6cef1173d26a65b181531701260e11a82a48faf054c0af8b18835f06bc14b42939bfe09dc3eb41af835e0a4a4adc267052d07d60fa840c92a307d439648ff91ea0f2447f407380e625424acc06d00d21162290c3690a42254603784588fa31f445bf40938126314242fc85f101e0b843ff494f9b6a2b6a4a5c5371e19212e27a84ef13951ad62d3884b0d69250e1ad83409273056458d48eb8aea30020d9c19b036523562aa85eb1bb237f235fc5810d7d234e62b804e918b155c2ad8f42912323ac44c487795063a7453e485d8eb60ec2428c0c10066045c7288e4c909f00f40ec807483e72e0459381f3177d207e01e80748e83077c0f28292824f184c09345f78072031403a459f8b3e3b420bec11d02f909b601e826d003a066414d451d814219fc3a0431b8d120c6a268c5f709a1122e249848b1089141628e85048fdb))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c449418b9e3a1e9c0c541ab92b234ba042c28901090616144808505be24aa042c47906f63b142bb8e6310a614dc2bc808503223b8207ecee11c26272a028c61700a226340c280510052087c07e897d1b4e25ca07ec97d12e612744c3897f08f211c42bb8ef3028e001407e81910ca235f46824185843e00a4028898d12e616040c2836f1a7625f20c2c97d093a2fb423c897e80a3185c014821f05120142076c4f511a9014602880ed05be24bc3c1856b19d63cdc65781e9073503b6076817385be24d2076c05101da0cb40b98f2b030a062e16f8928830b12740c2841b0dea0b8c3a58f291135061644a82dd125505ce07689dd0b020b7c3d3891e81df0f041c3405181de014446e8f5f05be22ea028c05102e627ac50e8a2b08361bd40c28c7f137d06164f5859103e218fc13a82cd148105ce028832d05be0b8c1788e8d02e6061409f8ee709360c4a0b9c2f113be062c4ee4051865a11e40c880511cea3bcc2e685d5086903be63f80ed02e6238c3a180ef11a2236446b836b1a7505ce3a181f102e60b7c0d5855905c60b7c31f82cd115a27ac50e8325148106ae144891a82e70b7c17181730ab20b8c16f82cd05e2061409f836d05a61d5425e8a12830b24ac78e889482e70bc40c88889027e1d5429d890e81df233c3d388cc81db169c028c47903220cb425b857707ed00a61a1898b00a210ac01440ab8c7a2d6a014c0510052087c034c069015501ce598816516e500a610f8191043e014401483db07c23a5c54582fa8053087c0c8821f00a200a410f80510686102c25d807301da12e42438185037a346c0b9839f06c203bc7414173843e03b402883430972121c2058185097614840b983971c5207440d58a5283a314ec17e8d93042607445ca816116d106f6039835b05ed06ae17881bc82e705d40b9810f1d7503be74a80ef0bca071a0c2ca390b3a061474f8d1b05e606aa076c21f0322014410f8343081603b425d41d190ee2a3a076c1d1050a28e407682aa85ef3c147128e9485571ee41558dad02e60df431a42ab92b236cc7188c7514a60bc447041d186f628e42ce861b1a7a10a41d8810b027202a419a82ab03a10a162588ec508de05a478283b2842b0b7c1718872831f16743078ed10376063c107c32f0a163b4a0e8c7730e5906ee307850d03a106ae1978a8b037506160c281ab11e606f647288e90c6e1e9a0d5c1f1030a06440de8029050a04fc0d58a9114d22a344ed85850ab2100425f8352835718dc53082f1027e108463b82b90e8a323c35d82e31002172423382f70b7e275444681ab041e085460a89d0850b29e45398a71050a272445782f10ab213bc15c8bfb0e2d06160c288f311ca23a409f80291e4e16044774185830a22bc210873912c9108609f82f10b1e0b7c3a7893e86ef0bc40c541bd94ca2a4c4788a7514b6062e09f875481df042c0c58170811302247c48cc109fa38a42fc402987be064425d8ddd042201cc014808919e60d6c1bb8e94805308441ef8191097601cc79e8a390b2e121c077802906b6082c74a81bd1c4a0cfa1a1c2e706850fe6300860913290d0e10f8051068602ac0c888f705720bdc2df895b03be257476582a48687087c028818511ed06f630d82bf0f22108461481bb06f20c3a034c61b00d103a621c8f4e8157064474b80ad0b4a02ac0de8c290bea10a2055c1911d2e3a4c78780ab01d207020ddc0a70152186c19a832f0f22171c0df8074830b186c0c88e9704ce3c4c72f8435038606fc2fa810f0eb61e12034c59f03090146028859500a2087c6ee806880b32fc402c8d8480d306ec034898a864b12f42a140698376087c0288069064a064416f853b12c90c96028821f19660c9409f8211068627d44728a6506de0bc4189860108e50d0e79685150ea10c9610f8289115d06ee10f81bb00a108460c88211058233bc228844f141501a66ee81bb14a606ec192897b132e12740c887f900d226141a18ca8864b286c0c887f900d20d0c4f4849d064a0bc44768bde864b12745e98325148d06ee173819103750e6e15f876c83770bbc17682fd0a76096c43141a58c023bb2034c191034a01a40858ee4834b164c30d8ed10a1234f43b684ba80a3185c0288a1d00a2069450d40ed8ee2004c66485df0bb2174c7088477032210840dd8247096a25640768458834b0144436821f0ff20b9c4c98975130a265435f85570bd213bc633873517ea330c39e86eb0e1a181c0d283a31e8901460288a5310f601464368051073628142c689a7043e0fe4539851599f2106a1fcca05150e0c9424e851a87370144436821f0ff20e6c4bd89850a2a26aa1cdc21f10da01443fc86bf073632cc49283f9190216243a284ef191e106c53a43f994e22a2420d83f91e5124963d389fc8737087c43680510ff227a45238325093a32042c4874909de1b640cb89d908ee0e6c5ee475185be064429d892480a3102c43682e7130e2614028858909de2622028c98512f213bc177883b0ea2349438f805112ed146e0c8834317bd102e3fc821e8687250c1a1851b0682102c54a84ba90db21b44a689970c360b7c127893e929b0b9c4be486d90da087a47bc2ed11f1106e24b841a915f0b7c4a4486d912e21b4457898a91b70b7c4b048af90da0b7c499486d90da225e30d824e90db1fe4436887b85ce2632436c23d1ab2) (ReplayFast.packedGroup 6 0x29641708c8b131d03f607e8155042a01ac1968d57065a02241968251093e120c1428a7d027605740ad8ea9190626b41018b12850b05cc4a44251865a0bb45148ca314f90916174889c842b0cb464580888383085417681c0842b06ac49f40fd865a03f4109cbfd03d103f61968099986202260c58849126500b60aa806b005a084c19680fd0132127c2428089091e2fb2044c49f090a22844e0808d166235f46c880891359084e196806b02aa00b404c849f090a05962498bec81fb165c2b787df07ba145c16080fc828f08f41e987a712e102661968147013202161798084828f0cb4249837b07c6127c7a481471b660592107c20f04250596599816302ca2e8470b8b74841f0ba416f82ed110502661bd8098805b0cb401641a38e921d143d7874a805b068c0aa806b041e09143fe802d1aee0852016c02d126e24fc48787d90bb900b60d5802d0e7a1cd439f86d50dda19b4128848f1f26197c4b4425185c2263a122c20f034601ac0aa87fd0e6e1d14647866b048a09fc01685c310460b9c67d88f4848b1cdc3a28c8f0b0208f43d38d1912e108f645789a0841f068c0aa8c8b041e355c035821585e623142c08a5911462714247836d011a1ccc1e4838b0b8a1102107cc8b034605546ab8581041e08544a483d3123108562c0817307a60bbc432420f80d61cdc3a28c8f05da36945148cfb1379068e0d1832d00d6127c7a4814d03d307a4107821390e60b8c483420f85ce2a120f4c2ed042a0ba444141a3865a068a0dfc1f7029a37cc2f182da83470554035849f1e9205340d181bf03a324fc0e0c2e711f506fe24f8f49029a24cc249849f1ab20b9c39b827f11ea23fc3a4874b0bde1b54375866d12023794256857509d2058c1c484d083770bb40d5c2df132d068e035849f1e9205340c5c2ed05be262a0aac155065a061614581d082ab0cb46458a9a81fb1edc3c482fa815b155426640998b2e096c3ef8a01012b00e401f8a56811302647b1809a80d701ac0348da9043e01ac0348191065a31fc6458ea9010606ac055406b808610ac02c404380d23c2402c8069043e02b410f805900d2322c0448d57043e016403480890086322c5fe81bb01fa01ac0f4818480d7022407e8c8b194209bc0c88e970b3a186c21a823d09d20704107829100d602540c58a8112be298c45985f30346126437f8b21171e1bb40aa87108317322c0df893f12c2230c43989570c1217ac0c541bf991627b42c081911d2e09bc30d8435047a13a41098601037e1cbc39387050dd62fd42d68f2511221514451421385d222d2107c1911d2e140c28085f50efe082c25d41e9810a238479287490dd6293c44e855b048a3a8452341bf8bda06fa0e0cc8b17fa29645398a75129223a445586090bda062a056c7a3015906ee64581d0831f116425d418b84de064474b861b037e10d4397823d0dd607a207ecc8b17fa064474b82130ece33bc0c78ce7089e076426c81c70ed20ecc00d833e808701a464582f3043e01a402c82850086322c5fe818b02e502b60c88e970159010e6458ca104de02245fe81911d2e010a044cbfd03220f7c1698f3d0112121a056c4c9015a31cc2d281c104a230a41bc85f5076d010e1098767058633bc67387ab1b26386c26c884f1dc203f41d986210612010c24340fd895e03f20c7c59d0c1e3b44107826f058606ec1cc859d0c1e3b44137818f058606ec24387bc850b0a1403442758bd217c449e41bf83223a5c2ce826f0c3610d411e84e90c4a0ac415382a9037e070c26f810f0bea217211ec61b19423b4c715823d065e06fc0a2810f0f6508f630d8ed31c560cd4511418b847a0f1202cc61700d2087c13a818b05120bdc6b08a0d14d201645488497064901665348a0d05562a4c302849706de100416c813b08d21bcc378870d0dc63ccc02c8a8c85ef0a240348d61031609d422f8cb300d20a2410f82f7064b117c79784870992064479583371e6e38a46958d0485ef062c50d8275031601a417b828880b309bc02c42f79b4e28142c08ecd1e4d0a260c58a5303160a2450d420384063902169c1911e210a2613a818b1e5a13dc4f4818b80d2062c6b0818b043e0a24795828a851309d40c5828905a6369c179c2ed05de21a2169c18b05120bbc1768866855709bc109803d19890a26795821e8317087c144806903160a12145c28b05de21d2145c2eb113d0a1617682ef191621d20c5c27500d2087c0c589dd0936322c17688bd0b8221a20c5cda70b9e062c10889e68317322c1e285f10316248213ac06904ea2ff45144275843e0a240348c8b17fa05ca12ccc1f199e0bf417d81490516096404b80aa84270b043dd876683e32ff44ef41e989d21b1a0e8c96505d222da0c5c2ef05da155c43a8c1110cd061645582e9129105ce17782ed10d5021649f82e9114501a6028842b005301a44c6806912fa087c014805100d20644693832d02e606ac042809b10f2259c0468b33093225fa0b9c57903220cb46bf8d791a4e17342ea85fb0d7a35dc0c88ce303260bec17e80ff0eba0af412d83db09760d6c2be83b31da602a471b87d10e620542034c05108560144014821f030a0644693806907be15ac2cb8f5f188212ec77a8d931eb606f424c846a80d306140b98a4d031601a47cd417383a205cc171889e82e73c740b941d18b02062e0c587a7037b)) (q (ReplayFast.packedGroup 6 0x5c49480171266005c004805900562474035884919021d1433586ef012a322c14240959a9a30c40a6820105de09dc6fb814f11321d942ea857280d7005c49a402b8012016400b802b00d6025464087490e961b5433680b5122e17a413f82ef05ce2454432809911e90256248891b12c617a4683406b924e1dec3be890b124618242498d5b0bd210ec39d86fb095212ac37083cb078e05ec023862703aa19e2015c059005624d464087490e8a1d2c36a866b0cda353405a89130a1e0164015893519021d2436a87450cd61d2c33680b50dd61bbc248849f07e6025403582e711e902d62b180b480d730c40a68083111631942f38d571bee09dc2ed806a812b127c4a283c3012900ae41d80591216127c64580830056219a05acc2302c63082046c13b06de1c82044c3bf0da632fa00bc0170111008639b874b0cda1d2437586d90daa163424980211bca1a040cb83ad194e300c65f834f006e074c05a843d0495005e0048017011a038e1768a1a811b0164249808d093e282204cc1f71e22307c78f8d82812b0fcc2428be2811b30c4176824480d716341e188c51a3a16ac256843909d205e43198d2b0fad00ae24482a2802f0bb452940098856005c004802a805b0b7c4b4402b92520ba44494009802e00b4035849f001200ac3208095011a3c5c64b85cd0ba2175424085510a4e190c679825f04c2352476f8435183502360358095011a124c3048099080224c423f843b0df212ac2548157077a29f4793871115421e3c2c786f11bfe09dc46086e30eb6060c1da409992560236174808d0c82127c78b8c97059a174422984811b861544293864319e606cc12f8261175e352414082871dbe2f3c5b7813118350236174809911361824249840108fe1c9c37c863b087617b40464099892622a4453843b059a203204ac493093e2ff4229809505d20b7c2888bea812b10345f5402b80d600242498609002e00b4109802b012a10ec04c820f1292100423f86f90956055c53e8f271aae163c3d888c28133173c0b9409592c20bbc438408d8956189c0ab827b0fc900ae0168017001200ac035843b0426127c0d1402b84260ba445486ab1169002600b800907ea00ac7ad890880570fd4015400980d600b400b8009093e06fc5284009801215dc0c2400980d6127c229800880573d6c367400994da002401589bf011a227a015c02b1afa2cb2015c37b0c8a11d42e985d91d8e2cb45c38b6f1b22054c5cd4017813215bc2cb80170c8236ac12d8c97005617ec3ef8f231b5e03440f18062802f03f404c8597005a01ac12d8d77002e149c50184e9012a038c0a380f7042a04644a4890706ee230a08cc4930c12173c2f48119027a0f4445f40f78926182407b85ed008e1ca43938c8f17ea196429782ed0e0e08f207bc2030be2382416f899e81c707041eb879d0152127c22985270926062c2068aff01c6214c0b48b6d02c22e6204ac7011885005e6bb825b0b2e01ac24f8095002e03dc0a3c1bb03f503de07b8215027a0b9c4a48421118503de24986090c7603dc2f682ed047a051c200858f0a56099446440f7840609642f8858f1c12239a00bcc1f0442005a04ac06b093e0dec7a480950c5203da09ec4930c12241c45c85e90b1e196408cc43b0e8e1d2c370866d008e3d2c25440fd813201ac24f80fd04b6190c328819b090103f60048099005a01ac24f8017153503de24481f4802f165c32381f71886005c6c1823f0995026607e80f706e600b40358099023235d409e8c8b035607ee24f8505126e23ec45e87d9027e0c4c19c41ab85be25f209ec3731aea0e84645813d03562514155890283570b7c4c3413d8b0204f449587a711f104f639b87470dc21b8c2c084930c120a2c21d85ed008e189c27d84ef056606ac2008a7d1a7614c409e8371046106ae16f897e82ab20445138dfd1441046604c80fd01ee0e0c016806b0742322c08c829102aa123c0d5893d127e180413a8194835709442f68601032a06aa08cc7fd0b021cdc3a28c8f023207ec14485cf0f4e241a144c8fd05ce08f20fdc90504063e4c4a341198e6e1d2c33687470dc21b8c2c084930c120bb411e8203080229f43d38d3b1b4610ec79c85ed0a62107c20e813d0f420dc41a484ab0c4e04640fd8230813303dc2bb8098837f10ec0d1c4531dd503de016806b01fa06fc07b8d770512068c148c2c31275068e24f829105be141449e8937121e068c7944291893e0adc1fc898f12d2068c658428985120a4416f894505570ddc4604291933a25b440488c68513124c24f85810e6e1d2c3368289052210ec79c8f7111fe1e9c4884291920a1e9c4a342898e6e1d1c37086e30b02124c12c843b0bda011c7b884e909de0b7c4b589851b460c8c769425985be267c1e9896e81ef127c07b85790902395466740f7893e121460f825903123c7c07b8072837f03f4016806b06f606fc1448d7505220aac49442c385be264a155c2df037e25f2148c49f08a6124c148840d12620aac460890305e22f52155c4931ee22432148c28b05be261c21d84931ee2259a145c2df13110a260df808884a326541708a64842b241417389608407236c4d541d192820b7c4cc40fd9916021649a82df131900b601680850ada149c3218cf307ba09842ae82cb05f5021619680fd010a0cb464581d1065a322c0dd4155926e) (ReplayFast.packedGroup 6 0x2b6c0b08abe81a338c40714061802e049c0a3811101d60c442a4853900c20e7419e848901a2253a030c0f702660da431585d70a8217842608539098617440a680c900c216e40a7c29503c619920a6cd9301ed051e07b862b0a82178426085390986005c15682990cca1e542dc413d885a2b6a08cc7c51b561f02088c32d01ee175c2a08669088e03f624f804281f336ac24340f78bae174466d40ef956a2b240ad8ab681c736d454e815d159103462eb85d11c623a9c31840c9801e016c07c40b5989a16fc152861b1dd102be42382b90ad2001442385bf1cbe0a9430d879281571c0c1048898811b150429c808d0b69017602f805d0799023637e85b8811309842a3853f0cc609b42d9835f1e1502162a681d9046606743e481c6810307340e5407381a6098a008c2a51c32071a006c013001a00440fc8778805b0e4c33b4021868e0d3457a4017811a00260048021005a1abc0394009810206340c88021026a002404281130c3a005c77e8d0b13f5021604081910042002404280ae803b0a4c0a4801c805b020406680210012064417a81130c3a076c77e85e3080a10241578c9d1d7600b40bb807f0ebd021e3008deb0c4d020604080090042021c09c81e5022618740ed817102ea0c2c064846118c63da421b40878012044c0ba879f02e1021604a84828103002404080ab010e0222040c085001202d40408089822618740ed871d011102d664f8008815f1c7424140ab81560022044c5e5011102ae0ed8ebf0e3a0162042c0850fa10236160802080c70b3403140858d5e0082041c61d108501ae0608e50808b3a4455c831c80430814035808d031a062400480b5011a02140b38ad505f206340c48009004201cc2418489080a11b40f482570af601b423080828043021417c808d031a06240048e5904ae18743db804500a20082042c08d15aa06340c48009016a02aa00bc085002e3e32055c99101550236004811300120be464f8e97061605d430e8c6d04e209cc04680ae816b0cb401040ab96e6056c5c54083886e18440418ee30739026629f8cf6812f137c35640959676318a046c01d0ebe0cca044c42f007e1d8a010c113004102162e685d30861016674b81130c3a0c2c02c408386ca088a036c61d0089008630e8c6d008a178c010406b83b6002202cc5e50ec604440a84051889a112c03a404582263664636402d83321c92015cdff0bc9008621b80179aba1182004c0170056008410f8c7f00120144645856b0c9a17547b2819105fa3aa413080aa804300ac2ca8085002e0cb424f80090042114c01682a1008a322c5f5840d05d2370a022c49f0542277424f845317d63d34537843f06de163409f8720805b005c01580450aee00b2022c14d084500b6010800913ba008400b832d005a25042068667121d00b6010802d092a2872016c021002e00ac196802d1afe01ac166823b008a0ef402c879b0e921d2c33684a9029610fc54c8f41142501166d7825b0b76069c37281e30026147c0368096805b020c3cd87490e961b54336802d077a12a40a58cbf1b8500b602283bf0059020e4e38a6f01122292022c79b0e92163424f845317c22bec0a58dc303de10fa015c02b043e064400b800900a20bf47548c7f1916020c19680ab01ae256425d402b802e0cb40108a19002e00840158533035624a2015c0210012277450b80450012127c150802b002e0cb422985830f1a0fec07f8bed17d60e4c7a68a6f011a0562015c017093e0114010800909023a1c015849f0542127c700405987ea0742022c059008a02160108017065a286202cc00917fa0142022c617004200244ee8021008a0f0c50b40458042005c00485770c3e127c22983f317c229bc6c4814b0b1a1e6c1b587490dd603bc7598a12805700ac4d883c913e100ae1e189c2804300ac00b832d1262005c010802b0a660cb4145402b802e00ac02c843b065a124424f8c248043005c196805900560114010808514922944248860919621d145138c8f1ec1021604a83f501090256302832d093e1e6c3a387450dc2323c7b08a25059a0552010c017065a00ac0228059012a2924528832d004226ec23d86510132226c16e8988812b005c196802b093e114c0228059001202541fa80b508f6194420340b58876127c1f980b517c10086248860919621d2437586d90c760f0c2c1836b004203bc113838d147902d61e189d6812b00ac00b804500b215dc04a4099829a194a04ac43b0cce1efc4dc4045802e0cb401580590922127c2b5809507ea0b3464584230c9a331c754863b0c12114c0a685e703fa06cc13e8d09144e237c44d8a3d08020dbc25e80450b95025600b832d0056016424f845305161244684406b8b26130c2b5864104b631041668daf0a7a034403140598c2e0024015849f00b227dc00b832d08a6144c5f5405980b2002448e800905be25ca02cc00903e100ae00b8009043e01a401586bd123a0fd42c684f7125500ae0348017005601641b78f6d07e9016600b821f00d21af464582e9112900ae034800919160ba4447401780d624a4035893300d6005c00480590056183404a8595125d02562488713126101ae0718017001201ac176860d0b3602542ca8a4a812b016452785ed087634dc523406b801227a4015c017001200ac2ca89e480570164306859b13ce10ec29a89e2802f))) (q (q (ReplayFast.packedGroup 6 0x198a00ec617001b00740068479009220a202bcf030051007630b8057001a11e400e805b106e017c02c80e280bf0f7c25d405b803a015c006847d08f2016c02c8831102a1974413405b80ae20da00ec00d08fa016c137856b059a31a460382fd183a09dc0c9801d0642153c12f82610ba61db418787570b65016e645826f05fa0bec69481e504c6035c25d40578c2e0126024849f0052003423c805880930034015cda9002d003630b800d017620d2006c4bb001a0f7c1f783f115161b046378ee50216198a006c00d009211dc41480cf00550126015871d090d00ae006849f005611dc0218828805700ac07e80ab0976121c3b3805b0e7a1cd43758bf51062015c1de85811e8a31e42d784e904861dbc0248817107e201c2b082f100bd012617f8c81147e0afc2fa881c805703f441b400d805620d4015845f097603bc1c183d507d60f941f48393001a03ac02c400d88be127c272876717422fac59981250172024c02489f90aca1a8c02d8cd90e6a0244376807b08c90026004800c81f7002474d40f980120c5207bc009036103c60048dc081cf0024073402b897603bc1f483d5093e00ac22f849f00b2010a015c45f002e010c6b4802a81df117c24340eb84de2a2c30e82ff054e0aa4086884e81c720746d388268177033c07e402b802e115c00282c7189e352c0a2802b029202ea02cc059193d03467848016819f3c0c00b40bb803a1d7c34f853f062e0d74269405b98ca016c6af40ab8aae158c40c408d85ce0bbc4404015802a006c1bf872c81071fd43ee82e10fb500766ff801c80df26ac17188b480c3127c306804280bf20f41c787f080bb203c17887f280b7319c2f4883280af18047c840518572256a026c5d50491011610b8c0a807b1edc0414037822e040a01ac1250b6100c6298852d0a55002e0e7811e80132c1400585d70bbe002402f8031006a12c42718c7c806300240188036806b00243e3800b00ba00fc01e803b098600d201bc00b00ba00fc01e803b0bae177c26084c309c6116c20b87d30f961f343e784ed15c21c3a018c00b0012017401f803d0076175c2ef84c309c600c42578035882e1c22018c0090bbe175c271805b00be002c0c74009801214e46b24009801217443ba84828043325c28c400f930a1f9c1728856801300dc00480d7001e00841f783ed0cc604a43c54021806e14e42e8864d001e00242d484af006221542a085d70cd212bc005895d0042216423b83d5006900c601b85390ba219340078009095e04c40f282470041003e01b8539095e00242d4803119ea399443084b3001e17fc26184eb15f1003e01b85390ba2193400485a90062150470285d70bbe1784737860a8013002c01b85390a82002400785b507de0f3403780451ebe03fa022c00b006e002400785390a8216d41f783cd00de3d642a485df090e36dc23a400f8966002c26084c30a32003c0558300806b27cc58440218a8215242ef895d090e216423a84030e9a36dc1dd8f52801f152c29c87c104360a341804009806e12bc259800b01d6009c2a085e10a72034401883ef0b6a3d64680808d07e20f3432d886103920ab40f18021006a011402686750d4a00dc25784b301a2127c004800e808b175c2ef85e10ba239bc1ec80448013002c004404581f2026a01bc00b01d615042608539098637a401b855300a21b442d980451615014625882fc808b2bf45568955070a015a01bc5411bd212c42a485e10982131c01b8e311b2601146ca80cf052a0fb422284e70bc217442ef85d707b20144030404589623e9201bcde90a72150400585e10982131c01b8d950da20a6c2d980451bd2175c2a086690a7200dc00586d10b66033c258854903ca1dac22284e70bae130c05d83291cb2093439840bb8016175c2ef85e10ba20f64077878109ca2c1a01bcde90962150429c8dc70602002c26184c10a3213842e8864d0a96178405d80370536301c3fe40bb9bd212c429c83010a962d1a018c00b1d22002c26084c30d1e00c2030c5410bae19a4071405790962732028cadf02ae2b32018c00b0982130c4a9400f830e02ea005c00b0f6a002c02d800f00c20b244cd875301f6049a005c00b006203dc09b80510bae174402b82f880a3002c01880d500a20d941654051801604d401880d50a4618b2018c0f70016175c2e8803100a219ec317405181ee00c42eb85410bc214e42e8862f0b721aa4662403180160bd408c400b85821ed408885d70ba20b0431780f706d21ac4018800b160900c62f08297052a04cc12e400b8222175c2e882c10c5e079c2d486b10a7203dc03080eb0622152426184c517f204f41f3839d0016014478280310a523964078413d827a174429c864d091104f608885d70ba20b0431780f706d21ac42288662824f2b041438ae28233018431586e909c20aec075831109821c0c42641118d6e1e1c07b40ab851a02aa078c0eb15be2bf45718ac1159a2bc40e7831b01e102ae2a58539043a03ac18884c10155038e2728b08806300c43cc80348177178414c84ce809b013456980bb153900de07583110a72131c0f08d6e804300840754031806e00c455740d1957a2b62030c061002e0b242eb85d101a218bc3da855c81a303dc2eb85e10982130c2e8814f0c5d018607b80e301a2038c03080f702220464718813c81c701842ff80ef1cde) (ReplayFast.packedGroup 6 0x1065e48001043e00545c0803f000e2e4c5e38e3116c600e42528bc31cde2c9c02083a10752124424a8bc11082166c4a1404180ee047428e403f9792001c5c98bc5024a00e400084a310721a94373804106a200fa020c007172600e45e28125094620e435286e70d463364350867f002a2e045e380b300022bb45748bc31cde2c9c03b8091011e027c71c856703da164436b834d007f110c01dc411043d00e600a8b8100722de45e4800717262f1c000895d02be39bc5e184a50226087a01cc007013a03a2017c001022e129c1a8821f08222acc0834015802a04ec04e800702dd005609d8007172602cc5b18939002a1a24351817c802b2d8c003804f1725001e5e4800716f2006400a8bc5026e00bc5c080df00762d0401c80c70c92118403a8bc317820d8420c8bbf1c6a1b1434d8108807700bc003809d02ed00be02a8169168200bc5e183a7018600545e2800716f2006408a80db0dee2f0401f835b1c922c9c6cf8e38805f2ef40b48b41002a2f1409b800716f2006406a836508c2207c03a8bc1176a08e420c822f072a1dda00ac00716f2105400a8b8101be019c349869d005e2f0c5de8177178e0b440a08b4b164d00be20a84a105a900560038b79082a10e40b48b41005e012c029801500e204bc09a8b631776020438a861503aa18e434b8bc117960664342809709be089403683410742028a00ac357002900be0038b79082a00ec5dd8135002a3d9c26d871e802b2ef40b48b41000e2de420a843900322d8c06d802f1786035400a8075103e02dc5da8239045e1dda01dc00716f2046c08386990d720ad413c80171ece135200cc01905620be2015c02b178500b61c98397178601ac5df402b894a2f22011cb2702c62e4a00cc2bd1775002620a8bc8800f000401d812b01c22d8c0038bc301aa059c5c0816b179203740208b41002a01d40e48009178e0c7c4d4845c80132f245b18b8101ba00545de8bc7178a00645c0807d16c603740008aef00122c9c058812101e6008c34383550cfe2f2c40581dd176900660008aef0abe00245e3401596c60d141b2835f06b22f145df8bc102420c141d48413064e1b2c34480f301d603d2003c16717022ef416880e116c6056c22b80e116c6059c5c080dd00022f2430b881302260c340b58b41018601f41d381430141000e4ae8b6280032f1c0018b79093e001c5e284b1095e25745c98bc316c6030408e802b002a24e40b68b410032109c5e083490002335200ac02b000e2f142588b9300062de44ae8b63023a12bc5e180c11792127c0bf86a10d4e1b2436f8015088a109c5e083a31c7606e47178303177d00ae2088015800e2f1425884af1786000c5bc895d16c600645a0816d1272127c5c980c1023a05fc3518cd9002a1a9c36f8bc9005a01fc062802b074213942d18b42805b000c5bc8007178a12c42578bc312ba2d8c00c8b4102da24e424f8b93018204740bf86a319b2005435386df179204b40f98e830c1a00b42724015895e2f0c2588b9300062de401d8015043211dc75681f2805b2e4c5e180c1074202a4053802b03e633bc741402b9c6e391c1c18e33177d00665c98bc9093e00645c08617005a01a40158042805b000c5bc802d05fd006608e81530ce5001e0018b79007610e400e84b312ba000c5bc816717022f0c5e48b63024203740b58b4101860e9c6d086830d1603cc0ad8b62800704040018bc7000e2f0c2578a770039001e003806100062f1c064801c800f001c5a0806100062e4c5778e3102662f245c083a70d2a104420c8bc11c4603dc1ad820b003238b2003c06100062e4c0608bc7093e00e403c8e291c6e031400e8d93072e38c40998ea5177e2f245c0800700d2214421981c9004f11845e0400780062f1c03c80611c6e0e5c5df8027007200746c9800515de388c07380d9026603145c98117082211142128105000e2f0434b81c90ce101e601c806100062f1c593807901761eb203cc03900c2000c5c980c1077a045c24f817f0d46336403c80bd01222efc1c1830717822f2425d843301c738c45c0407980062f1c03c8b81017738c400e406180062e4c0608117093e2d8c030815f075e05fa030cb6301762f140018bc71792036c5c980c1093e038c2088419178203bc71b80c5072e11f45df8037177604e4230820b0392018442840ef800603a6080817481c7000c5c980c1022e127c1b1871481af1bdc06b8e2e817703a4001c49f01762f0c0018b8101be2f1c2588bc9178a10541a88ac681af2d041c18e3680ab0d5c5b14003978e0d5c5b18003177e02ec5e184b117922f1420a835102d22d0406186150e2a2f0434b83070dbe0e0c346400382d202ec5e1835716c6045407180d70696009c019849f01860f3c02a86dd0db61a2c001837501d709e400b40e382d22d041d38bc881af0e0c1c28f1f164d033e06080b3178619245a0402d853e05b45de8bb5168208e411787ee80132d243e083fd005a15bc00440bb89662f1a02cc1e900b102de01d8b44815702ac4968267057231b410f40ab84f2005c41540939986290a046cc8b07ea31fc16684570276301c0f5864f08f230143f7858f104e20544168df910521c4425e876081070cb4419407b892610ec7b8406f955601444ae82b90169017e15c801680b70234037405981061faa000c0b7074a0002024c4450892)) (q (ReplayFast.packedGroup 6 0x200a005cb6b179a2eb40058b8480cf2e345ba8bd100162ec2030c16b185e00146bc8f1d0a6e14fc38f805d859a077c623824100a501363a0804c80ab005c17a887c809b0b3478e81ae807301342ea85db007218ba029cd7f192e01ca010c2cd0041011e72d89ce807f198444282e7116d00ee01d82e705c622ca01dc87f05de269a006c4b3001900c63798749190e118a001c5330322193c6d4800d002e000c046402b812a1c72014cc7f070600ac0148de31916005c2bb87f7091a20ac196858110660094402881d0c0217b4794826507860dbc3a486d907560c8c3df8031087200bc1ff828e805720dc6f1801680530054014864101e201bc00b88368053005463f802919160cb432080f10aee00ac01d801700a22aac4ae80b48077114c3f7848b005e2f541788804805715dc19680ab08a60ae400b848b005500be53d80aa80572fac5ed885b00b900a61968f1b1afd009e3ef83671881005622a8655004e232c00a802b1ac23c0c4d988150052127c0a5849318490056015802711960b2400a803b1acd005619689bd005e26dc30380150be217bc486803f1369005605589bd002a09fc0ca89b3091e12540128c09135d00fe19689bd004e232c6b08181007e259a017c0ab065a26f401388cb002a00bc27484ff136a17bc6a6827f0e7a26cc375857f0cde26ba017c02f004f009c4de8053121a0b844b382eb008d014e01389bd1e1201aa013c027002a0cb44dd84f5059a26d2013c02b04ce009c4b382f1002a169c02a89bd065a26ec300840f0e921d1c37586c7110e34944da87230a4900ce00b848a802b26e400a8f5f0055005601989bf00ce232c00a82f112ce009e784802a802b26e403089b7002a019c4658033137e014c4dd89bd0b1617a43d287a9034a1d1c370802704b6221c17282eb12ce3c2448640278c0606445cb8123093e000463780bf05620ae40438625002e0d5401340679372377400a4053802a08444dc4015802a014c033406b80aa259a033c96700aa26f2019c595137100564de89bb0bd202ac03089b70c0626e42ca89bf0b0e019c4d9814b092600cc66184e909da13c427987470e8a1d2c4da86e10cd619b42f487a50f5200542558d6d0182048c4438cbb0676005a033cf030055018644b802a80ab0b9c40a40479916221a01fc2e5110d00be1c788ca8057005c40a4025804a185c5154025805600fc4bf802f004900ae015803f12fe3034495865105ba2252015c047144a01547af802a808f00ac030889500aa0cb430b8a2b144e011c0558d251442015e2aa805680c300fc4bf82e31051015e27a85eb0b021804133871f0d9a068479480ed094202b202ac483008f00fc4bf8617005e28aa01fc0d1105100d604c80430cad00ce24980471b2e330a017c02b059e127c32a8057105100ae00b8828804b120c41480171e0602ac0b28a0e8007000c004c617106d000e22388330c0210e401a803f106a17a400487e1004a188c31384e90562000c41884ef05d63e8441787f704ce191c30c802a804b1c9c5fa82eb05ca06943fb8f991009000e2248445005e00fc41a85bb00060f7c1f48829103a324c40a4009888e20cc01f88350bd200d43008449088a10e40198009106215bc680881d0b1a31dc3a387450dc219ac31184e90b760fa468b8814801317a40128009105a13a419d87f705c2322c402403f80aa00d60c88449088a076c38c880505e21fbc01a8c6f014a00fa02ac1130c3a19042088f03002e03dc5b587ed16f5014e5548c35009f09bc0b382d6804f13cc52a4003804e000a024c02700910036013800c803b009c00e404b804e0222021c0270f8501060138788807f009c545403b804e1eea01cc0270cf500de0138e26806b009c1294033804e1d72017c0270cc500b6013872c805703dc14b4027804e0ae43db4027802e1d62011c58113dd00662498737012500566138658801318046fa840e800f005c3ff40038092112422285bd1e6212bc60b40018002001c5c980151682000c5bc8019178a002459380b9004e2f0c5e38bc90946105401580cb07222efc1a68023006900ae00c8bc500062f240038b9309460004217821e804f00645e280071726000c0178b78801300645e280071726009c5e184a70011009e00a803916810026000803b002a2d0471b80090d361b0c34b8019178a001c5c9800316f2045c0198bc7179200b425180530885002600c8bc5000e2e4c0018b79022e00240834019804e001c5c9802b000e2e4c0018b79002a2d0400c8649026604e45b18bbb01b6334c34986890115009e00a8b410032009c5e18649026604e45b18bbb002a2d040038b93006e02e4593803980fe2d245e3403780062de406d8007006e2e4a013c0071726000c5bc8117002a2d0400c80c100722d8c06d8bc9006e2eec09c803f0e2a1a5c34886df0d4205fc0af80c501ae009a01fc001007500e65e480e30266001c5c9800316f2045c0008039164e19f44fc8411070a07fc5df403980062de400a8b41000e2e4c00c80c50bee11841b08bc1177e106471a83b91089000e0018bc9000e2e4c0008039007e2f1425180aa807f001c5c98019025a033a01cc039002a2d040b68b81000e2e4c0a9817c8073001c5c98015168205b44698b80802b01042088007172600545c0803f1c622d8c01c80b3008620845bc40438226) (q (ReplayFast.packedGroup 5 0x2400680170c2e3c7444f400d8c2e0fd4171898c80170ae4007400781060cb400380171b522622003c32d10660b8c16f889b1e3a001a000c2b9059a002c009856b0c9a17342e985d50002003400d829f1939006e30f8efc801b1abc0f287f70c3e114c0178b6f050e2ebc12d81b48003004c357856b1e2e002c0f282cd0002187c32a8c7f003a11e400680491c8a256400185b704b61e5c04d88050fde06d427282f109ad004e00582430fee0b34158882d0bda1804418858109ea08aa005c2fd0003007c00582cd05721fdc000856b006a331c40282dd0026078401181b48027086c3f040018caa187c00f8191001620ac15c87f70bda0b3400082b1057a20c42c080130036009c103889909ea2a0c24784930fc600ac4134027819a011c40282dd0fc1006e3208579003600a473680cd01f5004e16681b50b42006c01480131c85007e00f88348047000409a80350ade00b410d8037004e141c2cb859903ae1fbc5a18228803f008c64582b9003e1fda011c00b00020af415c87f700b200cc6038457004630140d681690fde192c1168287167900ce15e82b91916301c01181ad16d60a1c5d6402d9296312c0218c40804730fc69580e505ad00867818068803f0b84402401b9e3a018a008c5eb09f10036257800c801f0be417d800b8c2e002c0c882f5048606240078017000a00441528e5f1bde374c38f81b70bb2186c10f808503ae09541268235046e017402d803b007e006c4c284ef1d921c2c38d8747003e1cdc2ad85571145006e17382e3114622c439b8c891d91004600282f51bfe35846a58c4f04d20b1414a807300961aca007c00b05ea0cac55182a50022003c166832d0c9a342c64b8d7f00a6211c14e804509b221bc11281c500421ad45d98b51041a2cd2008cdff180a0042007c00b0656010417a82a5032220ac007802304b600b454b87fd0036071c30d82a90bc600e442f8033104e0cc421b403382f2124c39b843b1aa5006e3fe82a51546006c009826b0386066401e885f104e10ec2498f9711d61fea016caab0169008e19580d300b202bc131400f80160bd415281b70486095412681c50fd20164395802d001e2a7c2c08def1ba6181c41384930e6e008c3a483c90e1a137476484e90632206a016c71f00b1002e4ae819100aa20ac0b3800b009e0bd40288a970226209c2498b8d17b62dd45e882d113a5002e0b385fd03220154415816705ea018402682cd001609346558067021e044c0cf882700660e0424984910aee00b44128d9100c9002e03082f5009a0b3400581df053a3e3c029400b80aa1fbc030816705ea0134402800b05a20bc45aa8b830506) (ReplayFast.packedGroup 3 0x18001000e001478487f6800b001c6458004800f201400082e100161fda002c2eb0fc1000e02f800e800320d40028003093e001c0108000800b00147848006800b0014003c01700010016006801301f2343c028895d05721c7c0038009065a02ac7af80050002005400d8a171b12199c4f28897148600643a386e1002228ec2b881a914ce3c6405a401b80ae01ec5098d250379004e006805112ba0ae4003800901563d7c0008025091e04fc12782a51bde186c0db80130b0229f40188e6b1429004e50b86131485003660c8009065a02ac7af80071a1e03e421f8015130e1f544be40018012001c000800e8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18941 : (runProg 6 (evenMask 217) (s18941,get4 s18941 0) p18941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h42 h46 h64 h78 h79 h91 h96 h106 h111 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18941 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4797 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),Z5737,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2095 57),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z206 65),Z5112,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1299 30),Z5858,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R (R Z2396 u78 78) u106 106),Z3384⟩,⟨⟨Z493,Z5334,Z493,Z493⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6682,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2695,Z3776⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5544 u42 42) u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 Z1917 117),(R (R Z7342 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2808 53),(R (R Z4275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4851 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5762 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2214,Z3072⟩,⟨⟨(R Z303 u15 15),Z5157,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1381 91),Z5978,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2459,Z3469⟩,⟨⟨(R u4 Z561 4),Z5369,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1764 u106 106),(R Z6803 u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2717,Z3837⟩,⟨⟨Z864,Z5564,Z864,Z864⟩,⟨Z1977,(R (R (R Z7487 u64 64) u111 111) u128 128),Z1977,Z1977⟩,(R u117 Z2846 117),Z4413⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4875 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1181 u95 95),(R (R Z5778 u42 42) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2261,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z352 4),Z5204,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z6166 u64 64) u128 128),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3606⟩,⟨⟨(R Z620 u15 15),Z5389,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1816,(R (R Z6981 u64 64) u128 128),Z1816,Z1816⟩,(R u117 Z2742 117),Z3880⟩,⟨⟨(R u91 Z954 91),Z5672,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2033,(R (R Z7672 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z2916 57),(R (R Z4581 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4903 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),Z5809,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2316 u46 46),Z3237⟩,⟨⟨(R u65 Z415 65),(R (R Z5275 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1507 30),Z6358,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2658,Z3696⟩,⟨⟨(R u30 Z664 30),Z5415,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u68 Z1859 68),(R (R Z7094 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2760 53),(R Z4042 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5710 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2065,(R (R Z7836 u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2943 121),(R (R (R Z4758 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4819 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5750,Z1088,Z1088⟩,(R u121 Z2125 121),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z218 65),Z5130,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1316,Z5866,Z1316,Z1316⟩,(R (R Z2400 u78 78) u106 106),Z3413⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5339,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u65 Z1692 65),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2699,Z3786⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5548 u42 42) u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1946 u46 46),(R (R Z7392 u46 46) u111 111),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2818 53),Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R (R Z5766 u42 42) u106 106),Z1134,Z1134⟩,Z2230,Z3092⟩,⟨⟨(R u79 Z322 79),Z5169,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6018 u111 111),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R (R Z2475 u46 46) u64 64),Z3489⟩,⟨⟨(R u68 Z574 68),(R (R Z5373 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1788,(R (R Z6853 u95 95) u111 111),Z1788,Z1788⟩,(R u53 Z2725 53),Z3859⟩,⟨⟨Z899,Z5583,Z899,Z899⟩,⟨Z1995,(R (R Z7521 u64 64) u128 128),Z1995,Z1995⟩,Z2878,(R (R Z4475 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4888 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1192,(R (R Z5783 u42 42) u106 106),Z1192,Z1192⟩,Z2275,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z366 68),Z5233,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1433 96),Z6234,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2576,Z3642⟩,⟨⟨(R u79 Z639 79),Z5395,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1825 4),(R (R Z7021 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3884⟩,⟨⟨Z970,Z5685,Z970,Z970⟩,⟨Z2044,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2044,Z2044⟩,(R u57 Z2928 57),(R (R Z4586 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5079,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z5816,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2321,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R u65 Z424 65),Z5290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1517 30),(R (R Z6489 u64 64) u128 128),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2666,Z3729⟩,⟨⟨(R u79 Z733 79),Z5523,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1864 68),(R Z7143 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2780 117),(R (R Z4150 u42 42) u106 106)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5715 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2070,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2070,Z2070⟩,(R u57 Z2947 57),(R Z4764 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4824 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5754 u42 42) u106 106),Z1108,Z1108⟩,Z2189,(R u121 Z3028 121)⟩,⟨⟨Z250,Z5146,Z250,Z250⟩,⟨Z1330,Z5871,Z1330,Z1330⟩,Z2406,Z3422⟩,⟨⟨(R u79 Z532 79),Z5355,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,Z2704,Z3806⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5552,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1961,(R (R Z7410 u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2822 53),Z4302⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4864 u42 42) u78 78) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,(R (R Z5770 u42 42) u106 106),Z1155,Z1155⟩,(R Z2238 u111 111),(R Z3101 u128 128)⟩,⟨⟨(R u4 Z335 4),Z5185,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R (R Z6098 u64 64) u128 128),Z1394,Z1394⟩,Z2493,Z3581⟩,⟨⟨(R u68 Z586 68),(R (R Z5379 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1799,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1799,Z1799⟩,(R u53 Z2731 53),Z3866⟩,⟨⟨Z914,Z5654,Z914,Z914⟩,⟨(R Z2024 u111 111),(R (R (R Z7565 u64 64) u111 111) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2904,(R (R Z4558 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4892 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1213 96),(R (R Z5787 u42 42) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2287,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u68 Z373 68),(R (R Z5258 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1450 30),Z6298,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2607,Z3671⟩,⟨⟨(R Z650 u78 78),Z5403,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1836 4),(R (R Z7036 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2752 117),(R Z3986 u78 78)⟩,⟨⟨(R u4 Z987 4),Z5696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2053,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2053,Z2053⟩,(R u121 Z2932 121),Z4606⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5085,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5830,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2344 u111 111),Z3351⟩,⟨⟨Z461,Z5310,Z461,Z461⟩,⟨Z1568,(R (R Z6530 u64 64) u128 128),Z1568,Z1568⟩,Z2674,Z3737⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z5530,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u53 Z1888 53),(R (R Z7167 u46 46) u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2784 117),Z4178⟩,⟨⟨(R u53 Z1038 53),Z5721,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2076,(R u57 Z2953 57),(R Z4775 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4845 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z5758 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2207,(R u121 Z3039 121)⟩,⟨⟨(R Z279 u78 78),(R (R Z5151 u42 42) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1338,Z5962,Z1338,Z1338⟩,Z2413,Z3428⟩,⟨⟨(R u4 Z554 4),Z5361,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1750,Z6773,Z1750,Z1750⟩,Z2713,Z3827⟩,⟨⟨(R u65 Z840 65),Z5558,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,(R Z7480 u111 111),Z1971,Z1971⟩,(R u117 Z2836 117),(R (R Z4383 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4868 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1176 u95 95),(R (R Z5774 u42 42) u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2242,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z345 4),Z5194,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6114,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R (R Z2504 u111 111) u128 128),Z3586⟩,⟨⟨(R u68 Z592 68),Z5383,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1808,(R (R Z6916 u64 64) u128 128),Z1808,Z1808⟩,(R u117 Z2738 117),Z3875⟩,⟨⟨(R Z938 u27 27),(R (R Z5668 u42 42) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2028 u111 111),(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2909 u128 128),(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4898 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1222 96),Z5794,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2292 u106 106),(R Z3232 u64 64)⟩,⟨⟨Z387,(R (R Z5269 u42 42) u106 106),Z387,Z387⟩,⟨(R (R Z1497 u94 94) u95 95),Z6330,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,Z2623,Z3684⟩,⟨⟨Z657,Z5408,Z657,Z657⟩,⟨(R u68 Z1851 68),(R Z7079 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2756 53),(R (R (R Z4012 u42 42) u78 78) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z5705,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2060,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2060,Z2060⟩,(R u121 Z2937 121),Z4678⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5105 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5837,Z1288,Z1288⟩,Z2377,Z3357⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5330 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R Z6650 u64 64) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,Z2681,Z3758⟩,⟨⟨Z758,Z5539,Z758,Z758⟩,⟨(R u117 Z1909 117),(R (R Z7237 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2788 117),Z4258⟩,⟨⟨(R u117 Z1059 117),Z5725,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2080,(R u121 Z2976 121),(R Z4792 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4798 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),Z5746,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u57 Z2100 57),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z207 65),Z5113,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u30 Z1300 30),Z5860,(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R (R Z2397 u78 78) u106 106),Z3385⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5336,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1659,(R (R Z6686 u64 64) u128 128),Z1659,Z1659⟩,Z2696,Z3778⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5545 u42 42) u106 106),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1924,(R (R Z7352 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2809 53),(R (R Z4276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4852 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1128 u94 94),(R (R Z5763 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2215,(R Z3073 u64 64)⟩,⟨⟨(R Z306 u15 15),Z5163,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u91 Z1387 91),(R Z5994 u95 95),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2461,Z3470⟩,⟨⟨(R u4 Z563 4),Z5370,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,(R (R Z6805 u64 64) u128 128),Z1765,Z1765⟩,Z2718,Z3839⟩,⟨⟨Z882,Z5570,Z882,Z882⟩,⟨Z1982,(R (R Z7500 u64 64) u128 128),Z1982,Z1982⟩,(R u117 Z2847 117),Z4414⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4876 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,(R (R Z5779 u42 42) u106 106),Z1182,Z1182⟩,(R Z2264 u42 42),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z353 4),Z5206,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1430 91),Z6206,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3613⟩,⟨⟨(R Z621 u15 15),Z5390,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1817,(R (R Z6991 u64 64) u128 128),Z1817,Z1817⟩,(R u117 Z2743 117),Z3881⟩,⟨⟨(R u91 Z958 91),Z5676,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2038,(R (R Z7677 u64 64) u128 128),Z2038,Z2038⟩,(R u57 Z2917 57),(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5074,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1231,Z5812,Z1231,Z1231⟩,(R Z2318 u46 46),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5276 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1508 30),(R (R Z6398 u64 64) u128 128),(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2660,Z3719⟩,⟨⟨(R u30 Z666 30),Z5416,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u68 Z1860 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2761 53),Z4126⟩,⟨⟨(R u68 Z1012 68),(R (R Z5712 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2066,(R (R Z7837 u46 46) u111 111),Z2066,Z2066⟩,(R u121 Z2944 121),(R Z4760 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4820 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1090 30),Z5751,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u121 Z2126 121),(R u57 Z3013 57)⟩,⟨⟨Z225,Z5134,Z225,Z225⟩,⟨Z1317,Z5867,Z1317,Z1317⟩,Z2402,Z3415⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5352,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u65 Z1698 65),(R (R Z6710 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2700,Z3787⟩,⟨⟨(R u79 Z791 79),(R (R Z5549 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1948 u46 46),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2819 53),Z4291⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z5767 u42 42) u106 106),Z1135,Z1135⟩,Z2235,Z3098⟩,⟨⟨Z323,Z5170,Z323,Z323⟩,⟨(R u91 Z1391 91),Z6022,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2477 u46 46) u64 64),Z3498⟩,⟨⟨(R u68 Z577 68),(R (R Z5374 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1789,Z1789⟩,(R u53 Z2726 53),Z3860⟩,⟨⟨Z908,Z5584,Z908,Z908⟩,⟨Z1998,(R (R Z7536 u95 95) u111 111),Z1998,Z1998⟩,(R Z2880 u64 64),Z4506⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4889 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),(R (R Z5784 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2276,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z5248 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1438 96),(R Z6278 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2581,Z3644⟩,⟨⟨(R u79 Z640 79),Z5396,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1831 4),(R (R Z7026 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2748 117),Z3885⟩,⟨⟨(R u4 Z976 4),Z5693,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2045,(R (R Z7687 u64 64) u128 128),Z2045,Z2045⟩,(R u57 Z2929 57),Z4596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5080,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z5821,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2328,Z3331⟩,⟨⟨(R u65 Z428 65),Z5301,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1518 30),(R (R Z6490 u64 64) u128 128),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2667,Z3732⟩,⟨⟨(R u79 Z736 79),Z5524,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u53 Z1874 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2781 117),Z4154⟩,⟨⟨Z1023,(R (R Z5716 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2071,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2071,Z2071⟩,(R u57 Z2948 57),(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4825 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5755 u42 42) u106 106),Z1114,Z1114⟩,Z2194,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z254,(R (R Z5148 u42 42) u106 106),Z254,Z254⟩,⟨(R Z1335 u94 94),Z5872,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2407,Z3424⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5357,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1734 u42 42),(R Z6744 u46 46),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2705,Z3808⟩,⟨⟨(R u96 Z803 96),Z5555,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1965,(R (R Z7433 u64 64) u128 128),Z1965,Z1965⟩,(R u117 Z2833 117),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4865 u42 42) u78 78) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1156,(R (R Z5771 u42 42) u106 106),Z1156,Z1156⟩,Z2239,Z3102⟩,⟨⟨(R u4 Z339 4),Z5188,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1410,(R (R Z6100 u64 64) u128 128),Z1410,Z1410⟩,Z2495,Z3582⟩,⟨⟨(R u68 Z587 68),(R (R Z5380 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1802,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1802,Z1802⟩,(R u53 Z2735 53),Z3868⟩,⟨⟨Z915,(R (R Z5663 u42 42) u106 106),Z915,Z915⟩,⟨(R Z2025 u111 111),(R (R Z7566 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2906 u128 128),(R (R Z4562 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4894 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1216 96),(R (R Z5788 u42 42) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z2289 u106 106),(R Z3209 u94 94)⟩,⟨⟨(R u68 Z377 68),Z5266,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1473,Z6302,Z1473,Z1473⟩,Z2608,Z3672⟩,⟨⟨Z653,Z5404,Z653,Z653⟩,⟨(R u4 Z1837 4),Z7062,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2753,(R Z3988 u78 78)⟩,⟨⟨(R u4 Z989 4),Z5699,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2055,(R (R Z7779 u95 95) u111 111),Z2055,Z2055⟩,(R u121 Z2933 121),Z4612⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5086,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5833,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2345 u111 111),Z3352⟩,⟨⟨(R Z462 u42 42),Z5312,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z6626 u64 64) u128 128),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2675,Z3738⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R (R Z5532 u42 42) u106 106),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u117 Z1900 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2785 117),Z4182⟩,⟨⟨(R u117 Z1053 117),Z5722,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2077,(R u57 Z2955 57),(R Z4781 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4846 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R (R Z5759 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2210,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z5154 u42 42) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1339 u94 94),Z5966,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2415,Z3430⟩,⟨⟨(R u4 Z555 4),Z5362,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),Z6787,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2714,Z3828⟩,⟨⟨(R u65 Z843 65),Z5559,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,(R (R Z7482 u64 64) u128 128),Z1972,Z1972⟩,(R u117 Z2843 117),Z4398⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4869 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1177 u95 95),(R (R Z5775 u42 42) u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2248,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z5198 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1424 91),Z6126,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2505 u111 111) u128 128),Z3591⟩,⟨⟨Z599,Z5386,Z599,Z599⟩,⟨Z1813,(R (R Z6945 u64 64) u128 128),Z1813,Z1813⟩,(R u117 Z2739 117),Z3876⟩,⟨⟨(R u91 Z945 91),(R (R Z5669 u42 42) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z2029 u111 111),(R (R Z7642 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z2910 u128 128),(R (R Z4574 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4899 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1223 96),Z5795,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2293,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5270 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u95 95),(R Z6334 u46 46),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2634,Z3690⟩,⟨⟨(R u30 Z658 30),Z5409,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u68 Z1853 68),(R (R Z7081 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2757 53),(R Z4026 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z5707,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2061,(R (R (R (R Z7795 u64 64) u95 95) u111 111) u128 128),Z2061,Z2061⟩,(R u121 Z2938 121),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5106,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u30 Z1289 30),Z5852,(R u30 Z1289 30),(R u30 Z1289 30)⟩,Z2382,Z3359⟩,⟨⟨(R Z490 u106 106),Z5331,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z6669 u64 64) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,Z2683,Z3759⟩,⟨⟨Z771,Z5540,Z771,Z771⟩,⟨(R u117 Z1911 117),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2789 117),Z4269⟩,⟨⟨(R u117 Z1062 117),Z5729,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2081,(R u121 Z2977 121),(R Z4793 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z5748,Z1077,Z1077⟩,(R u121 Z2121 121),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z208 65),Z5114,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,Z5861,Z1302,Z1302⟩,(R Z2398 u78 78),Z3386⟩,⟨⟨(R Z515 u15 15),Z5337,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2697,Z3780⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5546 u42 42) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1937,(R (R (R Z7369 u64 64) u95 95) u128 128),Z1937,Z1937⟩,(R u53 Z2810 53),Z4278⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4858 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z5764 u42 42) u106 106),Z1129,Z1129⟩,Z2223,(R Z3074 u64 64)⟩,⟨⟨(R u79 Z315 79),Z5164,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6002,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2463,Z3471⟩,⟨⟨(R u4 Z564 4),Z5371,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1782,Z6827,Z1782,Z1782⟩,(R u53 Z2721 53),Z3854⟩,⟨⟨Z885,Z5571,Z885,Z885⟩,⟨Z1984,Z7510,Z1984,Z1984⟩,(R u117 Z2848 117),(R (R Z4473 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4882 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1186,(R (R Z5780 u42 42) u106 106),Z1186,Z1186⟩,Z2273,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5225 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1431 96),Z6214,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3620⟩,⟨⟨(R u79 Z637 79),Z5393,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1818,(R (R (R Z7008 u64 64) u95 95) u128 128),Z1818,Z1818⟩,(R u117 Z2744 117),Z3882⟩,⟨⟨(R u91 Z961 91),Z5678,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2040,(R (R Z7681 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2921 57),(R (R Z4583 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5076,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z5814,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2319 u46 46),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5283,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1509 30),Z6422,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2661,Z3725⟩,⟨⟨(R u30 Z669 30),Z5417,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u68 Z1862 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2762 53),Z4128⟩,⟨⟨(R u68 Z1013 68),(R (R Z5713 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2067,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2067,Z2067⟩,(R u121 Z2945 121),(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4822 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1093 30),Z5752,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u121 Z2128 121),(R u121 Z3026 121)⟩,⟨⟨Z248,Z5136,Z248,Z248⟩,⟨Z1328,Z5868,Z1328,Z1328⟩,Z2403,Z3417⟩,⟨⟨(R u91 Z529 91),(R (R Z5353 u42 42) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1700 65),Z6732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2701,Z3789⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5550 u42 42) u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1950 u46 46),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2820 53),Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R Z5768 u42 42) u106 106),Z1137,Z1137⟩,(R Z2236 u111 111),(R Z3099 u128 128)⟩,⟨⟨(R u79 Z327 79),Z5171,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z6026 u64 64) u128 128),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,(R (R Z2478 u46 46) u64 64),Z3540⟩,⟨⟨(R u68 Z581 68),(R (R Z5375 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1796,(R (R Z6877 u64 64) u128 128),Z1796,Z1796⟩,(R u53 Z2727 53),Z3861⟩,⟨⟨Z911,Z5586,Z911,Z911⟩,⟨Z2001,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2001,Z2001⟩,(R Z2881 u64 64),(R (R Z4514 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4890 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1210 96),(R (R Z5785 u42 42) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2278,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u68 Z371 68),Z5249,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1439 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2582,Z3647⟩,⟨⟨(R u79 Z641 79),Z5401,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1833 4),(R (R Z7030 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2750 117),Z3886⟩,⟨⟨(R u4 Z978 4),Z5694,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2046,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2046,Z2046⟩,(R u121 Z2930 121),Z4600⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5081,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z5822,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2330,Z3337⟩,⟨⟨(R u65 Z430 65),Z5305,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1519 30),(R (R Z6491 u64 64) u128 128),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2668,Z3733⟩,⟨⟨(R u79 Z742 79),Z5528,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1879 53),(R Z7164 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2782 117),Z4158⟩,⟨⟨(R u53 Z1027 53),Z5717,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2072,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),Z2072,Z2072⟩,(R u57 Z2950 57),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R (R Z5756 u42 42) u106 106),Z1115,Z1115⟩,Z2196,(R u121 Z3036 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z5149 u42 42) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1336 u94 94),Z5954,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2409,Z3425⟩,⟨⟨(R u4 Z548 4),Z5359,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1739,(R Z6745 u111 111),Z1739,Z1739⟩,Z2709,Z3823⟩,⟨⟨(R u1 Z814 1),Z5556,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1966,(R Z7459 u95 95),Z1966,Z1966⟩,(R u117 Z2834 117),(R (R Z4381 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4866 u42 42) u78 78) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R Z5772 u42 42) u106 106),Z1161,Z1161⟩,(R Z2240 u111 111),(R Z3103 u128 128)⟩,⟨⟨(R u4 Z340 4),Z5190,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6106,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R Z2502 u111 111),Z3583⟩,⟨⟨(R u68 Z589 68),(R (R Z5381 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1803,(R (R Z6883 u64 64) u128 128),Z1803,Z1803⟩,(R u53 Z2736 53),Z3873⟩,⟨⟨Z916,(R (R Z5666 u42 42) u106 106),Z916,Z916⟩,⟨Z2026,(R (R Z7577 u64 64) u128 128),Z2026,Z2026⟩,(R Z2907 u128 128),(R (R Z4563 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4895 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1217 96),Z5789,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2290 u106 106),Z3211⟩,⟨⟨(R u68 Z378 68),Z5267,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6306,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,Z2609,Z3675⟩,⟨⟨Z654,Z5405,Z654,Z654⟩,⟨(R u4 Z1838 4),(R (R Z7067 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2754 53),(R Z3994 u78 78)⟩,⟨⟨(R u4 Z990 4),Z5703,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2058,(R (R Z7788 u95 95) u111 111),Z2058,Z2058⟩,(R u121 Z2934 121),Z4634⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5087,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),Z5835,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2347 u111 111),Z3353⟩,⟨⟨(R Z464 u42 42),Z5328,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1649 96),Z6634,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2677,Z3739⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z5533,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u117 Z1903 117),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2786 117),(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u117 Z1056 117),Z5723,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2078,(R u121 Z2973 121),(R Z4785 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R (R Z5760 u42 42) u106 106),Z1125,Z1125⟩,Z2212,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z281,(R (R Z5155 u42 42) u106 106),Z281,Z281⟩,⟨(R Z1340 u94 94),Z5970,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2418,Z3443⟩,⟨⟨(R u4 Z557 4),(R (R Z5363 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1762 u106 106),(R Z6790 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2715,Z3829⟩,⟨⟨(R u65 Z849 65),Z5562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1973,(R (R Z7483 u46 46) u111 111),Z1973,Z1973⟩,(R u117 Z2844 117),Z4406⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4871 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1179 u95 95),(R (R Z5776 u42 42) u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2249,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z347 4),Z5199,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6150,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3594⟩,⟨⟨Z606,Z5387,Z606,Z606⟩,⟨Z1814,(R (R Z6958 u64 64) u128 128),Z1814,Z1814⟩,(R u117 Z2740 117),Z3877⟩,⟨⟨(R u91 Z948 91),(R (R Z5670 u42 42) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2030,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2030,Z2030⟩,(R Z2911 u128 128),(R (R Z4578 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4900 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,Z5800,Z1224,Z1224⟩,(R Z2294 u106 106),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5273 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1505 30),Z6342,(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2635,Z3691⟩,⟨⟨(R u30 Z660 30),Z5412,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u68 Z1854 68),(R Z7092 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2758 53),(R Z4034 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5708 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2062,(R (R Z7827 u46 46) u111 111),Z2062,Z2062⟩,(R u121 Z2940 121),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5108,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 Z1293 30),Z5855,(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2388,Z3373⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5332,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z6670 u64 64) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,Z2693,Z3762⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5542 u42 42) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1913 117),Z7301,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2806,Z4271⟩,⟨⟨(R u117 Z1064 117),Z5730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2082,(R u121 Z2979 121),(R Z4795 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4817 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1087 30),Z5749,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u121 Z2123 121),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z5128 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u30 Z1305 30),Z5864,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2399 u78 78) u106 106),Z3412⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5338,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u65 Z1689 65),(R Z6702 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2698,Z3784⟩,⟨⟨(R Z784 u32 32),(R (R Z5547 u42 42) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1945 u46 46),(R (R Z7391 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2817 53),Z4282⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R (R Z5765 u42 42) u106 106),Z1132,Z1132⟩,Z2224,(R Z3075 u64 64)⟩,⟨⟨(R u79 Z316 79),Z5168,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6006,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,Z2472,Z3472⟩,⟨⟨(R u4 Z566 4),Z5372,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1787,(R (R Z6828 u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2724 53),Z3858⟩,⟨⟨Z895,Z5582,Z895,Z895⟩,⟨Z1986,(R (R Z7511 u64 64) u128 128),Z1986,Z1986⟩,Z2859,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4887 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1189,(R (R Z5781 u42 42) u106 106),Z1189,Z1189⟩,Z2274,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z365 68),Z5231,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1432 96),(R Z6222 u111 111),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3633⟩,⟨⟨(R u79 Z638 79),Z5394,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1822 4),(R (R Z7015 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3883⟩,⟨⟨Z966,Z5679,Z966,Z966⟩,⟨Z2041,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2041,Z2041⟩,(R u57 Z2926 57),(R (R Z4584 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5077,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5815,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R Z2320 u46 46),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R u65 Z422 65),Z5289,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1510 30),(R (R Z6446 u64 64) u128 128),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2665,Z3727⟩,⟨⟨(R u79 Z732 79),(R (R Z5522 u42 42) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1863 68),(R (R Z7142 u95 95) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2763 53),Z4134⟩,⟨⟨(R u68 Z1015 68),(R (R Z5714 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2068,(R (R Z7843 u46 46) u111 111),Z2068,Z2068⟩,Z2946,(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4823 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z5753 u42 42) u106 106),Z1103,Z1103⟩,(R Z2131 u106 106),(R u121 Z3027 121)⟩,⟨⟨Z249,(R (R Z5138 u42 42) u106 106),Z249,Z249⟩,⟨Z1329,Z5869,Z1329,Z1329⟩,Z2404,Z3418⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5354,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1706,Z6736,Z1706,Z1706⟩,Z2703,Z3803⟩,⟨⟨(R u79 Z793 79),Z5551,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1954,(R Z7408 u111 111),Z1954,Z1954⟩,(R u53 Z2821 53),Z4300⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z5769 u42 42) u106 106),Z1146,Z1146⟩,(R Z2237 u111 111),(R Z3100 u128 128)⟩,⟨⟨Z330,Z5176,Z330,Z330⟩,⟨(R (R u91 Z1393 91) u95 95),Z6074,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2491,Z3550⟩,⟨⟨(R u68 Z583 68),(R (R Z5378 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1797,(R (R Z6878 u46 46) u111 111),Z1797,Z1797⟩,(R u53 Z2728 53),Z3862⟩,⟨⟨Z913,(R (R Z5653 u42 42) u106 106),Z913,Z913⟩,⟨Z2010,(R (R Z7560 u64 64) u128 128),Z2010,Z2010⟩,(R Z2883 u64 64),(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4891 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1212,(R (R Z5786 u42 42) u106 106),Z1212,Z1212⟩,Z2285,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u68 Z372 68),Z5250,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1447,Z6294,Z1447,Z1447⟩,Z2601,Z3651⟩,⟨⟨Z645,Z5402,Z645,Z645⟩,⟨(R u4 Z1834 4),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2751 117),(R (R Z3935 u42 42) u106 106)⟩,⟨⟨(R u4 Z984 4),Z5695,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2052,(R (R Z7726 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2931 121),Z4604⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5084,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5829,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2342 u111 111),Z3341⟩,⟨⟨(R u65 Z431 65),Z5308,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1520 30),(R (R Z6492 u64 64) u128 128),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2671,Z3735⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5529,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u53 Z1885 53),(R (R Z7166 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2783 117),Z4166⟩,⟨⟨(R u53 Z1032 53),Z5718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2073,(R (R (R Z7852 u64 64) u111 111) u128 128),Z2073,Z2073⟩,(R u57 Z2951 57),(R (R (R Z4774 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4840 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5757 u42 42) u106 106),Z1118,Z1118⟩,Z2198,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z276 u78 78),(R (R Z5150 u42 42) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1337 u94 94),Z5958,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2412,Z3427⟩,⟨⟨(R u4 Z551 4),Z5360,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1744,(R (R Z6747 u64 64) u128 128),Z1744,Z1744⟩,Z2710,Z3826⟩,⟨⟨(R u1 Z817 1),Z5557,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,(R (R (R Z7460 u64 64) u95 95) u128 128),Z1968,Z1968⟩,(R u117 Z2835 117),(R (R Z4382 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1162,(R (R Z5773 u42 42) u106 106),Z1162,Z1162⟩,(R Z2241 u111 111),(R Z3104 u128 128)⟩,⟨⟨(R u4 Z341 4),Z5192,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6110,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R (R Z2503 u111 111) u128 128),Z3585⟩,⟨⟨(R u68 Z590 68),Z5382,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1805,(R (R Z6900 u64 64) u128 128),Z1805,Z1805⟩,(R u117 Z2737 117),Z3874⟩,⟨⟨Z917,(R (R Z5667 u42 42) u106 106),Z917,Z917⟩,⟨(R Z2027 u111 111),(R (R Z7587 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2908,(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4896 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1219 96),Z5793,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R Z2291 u106 106),Z3231⟩,⟨⟨(R u68 Z379 68),(R (R Z5268 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6322,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2611,Z3677⟩,⟨⟨(R u30 Z655 30),Z5406,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u68 Z1848 68),Z7076,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2755 53),(R (R (R Z4010 u42 42) u78 78) u106 106)⟩,⟨⟨(R u68 Z999 68),Z5704,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2059,(R (R (R Z7791 u46 46) u95 95) u111 111),Z2059,Z2059⟩,(R u121 Z2936 121),Z4674⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5104,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),Z5836,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2376,Z3355⟩,⟨⟨(R Z487 u78 78),Z5329,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z6642 u111 111),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,Z2680,Z3756⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5536,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u117 Z1905 117),(R (R Z7214 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2787 117),Z4220⟩,⟨⟨(R u117 Z1058 117),Z5724,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2079,(R u121 Z2974 121),(R (R (R Z4789 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4850 u78 78),Z35,Z35⟩,⟨(R Z1126 u94 94),(R (R Z5761 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2213,Z3052⟩,⟨⟨(R Z302 u15 15),(R (R Z5156 u42 42) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1375 91),Z5974,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2454,Z3446⟩,⟨⟨(R u4 Z560 4),Z5365,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1763 u106 106),(R (R Z6792 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2716,Z3830⟩,⟨⟨Z859,Z5563,Z859,Z859⟩,⟨Z1976,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1976,Z1976⟩,(R u117 Z2845 117),Z4410⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4873 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1180 u95 95),(R (R Z5777 u42 42) u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2259,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z351 4),Z5200,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6154 u46 46),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3596⟩,⟨⟨Z609,Z5388,Z609,Z609⟩,⟨Z1815,(R (R Z6970 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2741 117),Z3878⟩,⟨⟨(R u91 Z952 91),(R (R Z5671 u42 42) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2032,(R (R Z7666 u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z2914 57),(R (R Z4579 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4901 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),Z5801,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2295,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5274 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1506 30),(R (R Z6346 u64 64) u128 128),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2649,Z3692⟩,⟨⟨Z663,Z5413,Z663,Z663⟩,⟨(R u68 Z1857 68),Z7093,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2759 53),(R Z4038 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5709 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2064,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2064,Z2064⟩,(R u121 Z2942 121),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5111,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1294 30),Z5856,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R Z2395 u106 106),Z3382⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5333,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6678 u111 111),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2694,Z3775⟩,⟨⟨(R Z780 u15 15),(R (R Z5543 u42 42) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1914 117),(R (R Z7306 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2807 53),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u117 Z1065 117),Z5731,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2083,(R u121 Z2981 121),(R Z4796 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18941 ok18941)
