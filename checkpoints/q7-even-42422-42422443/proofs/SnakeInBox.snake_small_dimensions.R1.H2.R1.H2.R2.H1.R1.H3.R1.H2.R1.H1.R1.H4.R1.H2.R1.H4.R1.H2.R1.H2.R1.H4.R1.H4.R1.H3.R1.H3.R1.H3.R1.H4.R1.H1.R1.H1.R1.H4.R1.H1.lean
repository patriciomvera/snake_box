import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s27372 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1130524462816133142) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280612) (lf 8560136008302017871892) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476770955) (lf 7516422151) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 113261912113206) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1022431477239513148) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 936836688792502304) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836931263069331460) (lf 1135030260460388448) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407855654) (lf 8043744299713359953998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8117288045344570212364) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 8117459208518689669180) (lf 8523800631) (lf 8523800631))) (node (node (lf 778273) (lf 981896874993221660) (lf 778273) (lf 778273)) (node (lf 69823216672815) (lf 17046683760) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 8191147080333092323342) (lf 69825364451415) (lf 69825364451415)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3342685) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 927837188266770478) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 1022439171941974048) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407143297191) (lf 7969714098252183502870) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401540) (lf 1026919680013271092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 918836586081779770) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1022439174357893188) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523735119) (lf 8560081973902582349860) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910037) (lf 1106032) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 126457662455886) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 8191201122429109239820) (lf 15101272279) (lf 15101272279)) (node (lf 2056411) (lf 7969930296323065118788) (lf 2056411) (lf 2056411))) (node (node (lf 6375858191) (lf 117655261069340) (lf 6375858191) (lf 6375858191)) (node (lf 14161600707) (lf 1022438071088152588) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 999877188910563342) (lf 140202699612375) (lf 140202699612375)) (lf 3162407))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 9371765743541136310324) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1022418281623388198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542568) (lf 7674674279463350894614) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473615) (lf 981886982408585274) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 9298167921729048674362) (lf 12550840499) (lf 12550840499)) (node (lf 14832787653) (lf 1130525567025397852) (lf 14832787653) (lf 14832787653)) (node (lf 974947) (lf 8117396146029278461990) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 927836086473162780) (lf 14563877013) (lf 14563877013)) (node (lf 137451571470514) (lf 8412724223781565628506) (lf 137451571470514) (lf 137451571470514)) (node (lf 68725987057755) (lf 7674512145478718750734) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443678942)) (node (node (lf 55528894341157) (lf 15301640220) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 936826796073680910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321753) (lf 675621312126959636) (lf 6510321753) (lf 6510321753)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 1026919678603984948) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945543) (lf 1022438073504071728) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958059) (lf 8191345243114743496726) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 117656670568534) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995733) (lf 981896876469731404) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070428668052) (lf 7969660049559096819724) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859763) (lf 8117504237917893689392) (lf 1859763) (lf 1859763))) (node (node (lf 4093878285) (lf 1035926877187244060) (lf 4093878285) (lf 4093878285)) (node (lf 12685107373) (lf 1035951067114553440) (lf 12685107373) (lf 12685107373)) (node (lf 139103053766861) (lf 7674566188674247294990) (lf 139103053766861) (lf 139103053766861)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 8264979109117012951084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1022435872601735188) (lf 7047028805) (lf 7047028805)) (node (lf 123709890961569) (lf 8117306064141126238228) (lf 123709890961569) (lf 123709890961569)) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3293521) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 8264952088618760306734) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1022408385615937568) (lf 14698520779) (lf 14698520779)) (node (lf 9003074085041039229092) (lf 999880487445446676) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 909820592747806859) (lf 138547391594524) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91277957943850287122137102) (lf 8412724203990356328502) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 1022439173821022268) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 1044923081460006944) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 125353251962980) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 963883577471844430) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 6936714439023520940044) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 936857579513495614) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128783) (lf 1135019264605519900) (lf 4228128783) (lf 4228128783)) (node (lf 12685090977) (lf 1022399588180606988) (lf 12685090977) (lf 12685090977)) (node (lf 8523604059) (lf 7674674275065304383502) (lf 8523604059) (lf 8523604059)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 119858445107246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849541) (lf 1022418281489170468) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076843046387410583718) (lf 6789140491931134230550) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723237347941498886) (lf 12080685108) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914660876304) (lf 927843785336537146) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 1022438074980466758) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 846766894060372004) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 139651802185806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 990868890009976844) (lf 15101272265) (lf 15101272265)) (node (lf 8389369917) (lf 8191345268403510935620) (lf 8389369917) (lf 8389369917))) (node (node (lf 53328528777241) (lf 1008926169741606940) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953832472922519257092) (lf 675618016075104270) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1008928926708973774) (lf 8191237152325639897102) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 102266661453876) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139655) (lf 1022431475763118118) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108407095464) (lf 8560136009401529499670) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 16443482329) (lf 7305550241306580729868) (lf 16443482329) (lf 16443482329)) (node (lf 2023669) (lf 936839987327385638) (lf 2023669) (lf 2023669))) (node (node (lf 483357) (lf 94565516541980) (lf 483357) (lf 483357)) (node (lf 1548349) (lf 9371954915616207143002) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 5903633721598635327502) (lf 68725718605853) (lf 68725718605853)) (lf 1148555360443678942)) (node (node (lf 88255274414894044227608580) (lf 917532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 1044959917650018318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510321697) (lf 6493974571253223391252) (lf 6510321697) (lf 6510321697)) (lf 3522871))) (node (node (node (lf 1646725) (lf 3309953) (lf 1646725) (lf 1646725)) (node (lf 130304812884109) (lf 1135006070466281524) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 1044931878828441648) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056363) (lf 6789149504627947126816) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 1144031962157006934) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1008918474234003532) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 5903633720499123699724) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 8560289146082511536176) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477269) (lf 837769590141796380) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058221) (lf 1135030259722092640) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 8560009904213916385294) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 100616656707747) (lf 113261241024556) (lf 100616656707747) (lf 100616656707747)) (node (lf 13490512069) (lf 1044959918052671508) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714764448) (lf 7674638249566820237332) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 9371756733043346669614) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1130506871300915232) (lf 13893197963) (lf 13893197963)) (node (lf 1892455) (lf 8560226080294565445652) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 11543814188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 125356540198966) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573325) (lf 124809065988158) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135037413527748780) (lf 8560226086891635212320) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782161559) (lf 1135032459349426276) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 8265123242996786741326) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 8117360102938608271372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 1044949469739221054) (lf 16577781943) (lf 16577781943))) (node (node (lf 516119) (lf 1026933971449659420) (lf 516119) (lf 516119)) (node (lf 12617973936) (lf 1022413881831981068) (lf 12617973936) (lf 12617973936)) (node (lf 8523604047) (lf 8117414147233648443406) (lf 8523604047) (lf 8523604047)) (lf 3440927))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 126455514972206) (lf 3959808043) (lf 3959808043)) (node (lf 130306960662733) (lf 1022425978070679588) (lf 130306960662733) (lf 130306960662733)) (node (lf 57731273498665) (lf 747680005676646422) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 783705509597364358) (lf 1026920779524898870) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686313) (lf 9298122885732774887482) (lf 11879686313) (lf 11879686313)) (node (lf 1728659) (lf 1022438075651555408) (lf 1728659) (lf 1728659)) (node (lf 16040714415) (lf 1044925280483262500) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972959257) (lf 17046741118) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 9371927891819419615318) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961290) (lf 8191291194421656813580) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703836) (lf 8117540284307098763344) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123156108083344) (lf 1135026961187029020) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 1022408384407977998) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144036915530088654) (lf 8191345238716696985614) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3440943))) (node (node (node (lf 335889) (lf 3449251) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 113261777895476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 1044959919260631078) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 972859988790198294) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 13691297868) (lf 9731956877) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 139650460008506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443449493) (lf 5903624713299868942348) (lf 16443449493) (lf 16443449493)) (node (lf 2056439) (lf 1044926379994890278) (lf 2056439) (lf 2056439))) (node (node (lf 6107389963) (lf 1026916379263352860) (lf 6107389963) (lf 6107389963)) (node (lf 33539064438813) (lf 9298185953719744233562) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718491165) (lf 675618013592076302) (lf 68725718491165) (lf 68725718491165)) (lf 8389533793)) (node (node (lf 6641602578041397330052) (lf 1144052852273938460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 1022408384810631188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510223393) (lf 7674566191972782178324) (lf 6510223393) (lf 6510223393)) (lf 3309881))) (node (node (node (lf 1384601) (lf 117656804573212) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 9372080995515052818484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606491791) (lf 1022425979412856888) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194661) (lf 8117360113933724549152) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1026932872743518284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 8117243009348296425484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 1044936275599540280) (lf 2072821) (lf 2072821))) (node (node (lf 51131384602653) (lf 1144014369366392860) (lf 51131384602653) (lf 51131384602653)) (node (lf 1135011022429913260) (lf 138553766936676) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701915) (lf 8560027918612425900046) (lf 69825498701915) (lf 69825498701915)) (lf 3326217)) (node (node (lf 127005875314855) (lf 1008900882047959084) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399365) (lf 1022413882503069718) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 828743699457835028) (lf 827491) (lf 827491)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 102266258800686) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 1022431475360464928) (lf 51132727140421) (lf 51132727140421)) (node (lf 108202919607636519910162470) (lf 6125039690877872898070) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 112711552835723) (lf 95666572230702) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 139650191573046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1022425980218163268) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 8560289137286418513952) (lf 7584211023) (lf 7584211023))) (node (node (lf 7896026202252887867526) (lf 15435874311) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 9371927887421373104206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438467608) (lf 846753699920838668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007707) (lf 1044956066809086014) (lf 1007707) (lf 1007707))) (node (node (lf 778303) (lf 1135020364117164060) (lf 778303) (lf 778303)) (node (lf 103366442483872) (lf 1022424876948422668) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025162959) (lf 891790796243058702) (lf 123710025162959) (lf 123710025162959)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 1130524463755657252) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454227497) (lf 8191147084731138834454) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 927837190347636870) (lf 1135007170581987382) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3691421747) (lf 9298140900131284402234) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1022438076188426328) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 8560081975002093977638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 783720896249823260) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 14362214486) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 8560280119092047478796) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9335178535360133824700) (lf 8560289163674697580624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476967587) (lf 123152819290140) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1022424877082640398) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 6051207677487115059220) (lf 53332690018385) (lf 53332690018385)) (lf 3211569))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1008905280094470196) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1022424879364341808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941675) (lf 8191246163922941165590) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 113258758275150) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9371873843126332932172) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 6789068428839538032652) (lf 16443285653) (lf 16443285653)) (node (lf 2056419) (lf 891809487940730928) (lf 2056419) (lf 2056419))) (node (node (lf 6241394717) (lf 1135002771930857500) (lf 6241394717) (lf 6241394717)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977997) (lf 8191029986742780477454) (lf 123709890977997) (lf 123709890977997)) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 98967589650476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 124804502372372) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179345) (lf 8560009907512451268628) (lf 123710025179345) (lf 123710025179345)) (lf 3440955))) (node (node (node (lf 1138699) (lf 125353386082332) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 9297996782744185028662) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 1044959920468590648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501029) (lf 8560118000500578123808) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 13691125836) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 6936696424625011425292) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 972880879511126076) (lf 2007221) (lf 2007221))) (node (node (lf 51131384569869) (lf 102262098051100) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341807) (lf 1135033558256975974) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 8560036925811680657422) (lf 69825498701903) (lf 69825498701903)) (lf 3260685)) (node (node (lf 8486322021408760414342) (lf 126455380754476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 1022425977131155478) (lf 15638077641) (lf 15638077641)) (node (lf 1859779) (lf 7674692292762348781588) (lf 1859779) (lf 1859779)) (lf 3457357))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9372080991117006307372) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1022439171270885398) (lf 6107553867) (lf 6107553867)) (node (lf 130307766132901) (lf 936830091722735636) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 1089564) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 117659958689846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 1022435875286089788) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 972865486348337184) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 1144037459715145824) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 8265105228598277226574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 8191075021639542636556) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 8560226102284798001212) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780943) (lf 1008918473160097820) (lf 2214780943) (lf 2214780943)) (node (lf 8523341879) (lf 139654889193596) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 8560081961807954444302) (lf 6376087639) (lf 6376087639)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 113261375242286) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 1044959918857977888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394310) (lf 8117288050842128351254) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171471) (lf 1035926879268028468) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 7896134307331279798330) (lf 26941189365777) (lf 26941189365777)) (node (lf 1008921229322190992) (lf 1044959921273897028) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523735087) (lf 828752495550857252) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 138547391594608) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 13825343566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 8560136003903971360780) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 8191291225207982391364) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613844475918) (lf 14362001436) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8338874188302428700867) (lf 1022439170599796748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 1044913185855356942) (lf 140202699612367) (lf 140202699612367)) (lf 3211559))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 8043618184630142189620) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 124805710331942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 846759197478977558) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 102263507779642) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9371954898024021098554) (lf 12148170915) (lf 12148170915)) (node (lf 14832787605) (lf 1044959922884509788) (lf 14832787605) (lf 14832787605)) (node (lf 974899) (lf 8560118003799113007142) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 963864884028997660) (lf 12416458905) (lf 12416458905)) (node (lf 137451571470506) (lf 1008926170815397978) (lf 137451571470506) (lf 137451571470506)) (node (lf 53332555816989) (lf 8117234003248553295886) (lf 53332555816989) (lf 53332555816989)) (lf 140204511772910)) (node (node (lf 88253503491431971867082756) (lf 1135032458745249820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1022435872199081998) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332555800609) (lf 7674521155976508391444) (lf 53332555800609) (lf 53332555800609)) (lf 3408183))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 125356405981236) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 1130524464560963632) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 8560280124589605617686) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 117656804786262) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 119860458373196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 8117234002149041668108) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1728691) (lf 8191291214212866113584) (lf 1728691) (lf 1728691))) (node (node (lf 6241361933) (lf 98963563118620) (lf 6241361933) (lf 6241361933)) (node (lf 16980091067) (lf 126458870415456) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 7969714093854136991758) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 837764096207568940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1022438071625023508) (lf 5973352521) (lf 5973352521)) (node (lf 123709890896033) (lf 6789149498030877360148) (lf 123709890896033) (lf 123709890896033)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 810743597954924590) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1022413883174158368) (lf 13758980235) (lf 13758980235)) (node (lf 8707908163813707907236) (lf 8191246162823429537812) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 783720902088310828) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 123157516910646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553310987325458780586000) (lf 1044959920737026108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 7969930276531855818784) (lf 16980484301) (lf 16980484301))) (node (node (lf 5838921751) (lf 15301640197) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 117661569302606) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 747674508118507532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 999907975236206654) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612431) (lf 963883575726948380) (lf 6375612431) (lf 6375612431)) (node (lf 12685025441) (lf 1022405085738827788) (lf 12685025441) (lf 12685025441)) (node (lf 69825364418639) (lf 8560117990604973473806) (lf 69825364418639) (lf 69825364418639)) (lf 3162391))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1008901981559586862) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1022420480512458788) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870067985174806694) (lf 6936714444521079078934) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96216999387275) (lf 12080021511) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 113262180548666) (lf 11879702701) (lf 11879702701)) (node (lf 1761491) (lf 1022439174492110918) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 7674692301558441803812) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423445192728) (lf 981902374027870294) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272217) (lf 999876089398935564) (lf 15101272217) (lf 15101272217)) (node (lf 114852565098911132447113276) (lf 8117504250012521594950) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756950164750401552) (lf 1026940568519524380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953940561512800755716) (lf 1022399588314824718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1144037465621479638) (lf 8191246159524894654478) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 9297996781644673400884) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523139599) (lf 1022435873809694758) (lf 44535523139599) (lf 44535523139599)) (node (lf 909355) (lf 882787994900611094) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 927853682350473292) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 12483166266) (lf 12282388627) (lf 12282388627)) (node (lf 14832836757) (lf 7674485122781442850828) (lf 14832836757) (lf 14832836757)) (node (lf 2007267) (lf 972868784883220518) (lf 2007267) (lf 2007267))) (node (node (lf 745501) (lf 11543085084) (lf 745501) (lf 745501)) (node (lf 33539064504365) (lf 8486529214475047567450) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057741) (lf 6124994650483552600078) (lf 68725987057741) (lf 68725987057741)) (lf 8523849841)) (node (node (lf 99517413499043) (lf 138546787516444) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1022399588717477908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510288977) (lf 6789122476433113088020) (lf 6510288977) (lf 6510288977)) (lf 3178809))) (node (node (node (lf 1253521) (lf 98959536390151) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 1144013269855240244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439694991) (lf 1022420481854636088) (lf 122609439694991) (lf 122609439694991)) (node (lf 1663147) (lf 747685503234785312) (lf 1663147) (lf 1663147))) (node (node (lf 172051) (lf 1035947770123173978) (lf 172051) (lf 172051)) (node (lf 6936804533563976614036) (lf 123158993305676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 6124994649384040972300) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 846777889176649784) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521685) (lf 1035927976698888220) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091061) (lf 138553498501216) (lf 16980091061) (lf 16980091061)) (node (lf 1135030266232520908) (lf 6789140487533087719438) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227913)) (node (node (lf 127004935774371) (lf 963864885774172204) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399367) (lf 1022405086409916438) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976714698912) (lf 8117360107336654782484) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 7896026214343152943150) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 124805307678752) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 8117540251321749930004) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 1135001673023848492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 126456051843126) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 124809334456382) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 8117540257918819696672) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 126452763590758) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 981897975981359182) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061472918) (lf 8560081960708442816524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 999917870841004094) (lf 16577650871) (lf 16577650871))) (node (node (lf 778263) (lf 1035941170838618140) (lf 778263) (lf 778263)) (node (lf 12617973920) (lf 1022418279878557708) (lf 12617973920) (lf 12617973920)) (node (lf 123710025195735) (lf 8191201123528620867598) (lf 123710025195735) (lf 123710025195735)) (lf 3473695))) (node (node (node (lf 1155205) (lf 3506535) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 11677859886) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 1022431475628900388) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243913) (lf 7674593214670058078230) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 927820697673220230) (lf 1035927978779656246) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 8265123232001670463546) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1130524466708447312) (lf 14698602707) (lf 14698602707)) (node (lf 7584194665) (lf 8191291207615796346916) (lf 7584194665) (lf 7584194665))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 1008923971792142422) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350227) (lf 8560226075896518934540) (lf 122610379350227) (lf 122610379350227)) (node (lf 1139548161054703804) (lf 8560262142076933308496) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 1144034160575987740) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 1022413881966198798) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 8560280120191559106574) (lf 1843297) (lf 1843297)) (lf 3457327))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 963869283820683316) (lf 97318390292645) (lf 97318390292645)) (node (lf 43435743043599) (lf 1022418282294476848) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941731) (lf 990874387568115734) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 13691314252) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 9372080998813587701818) (lf 1482805) (lf 1482805)) (node (lf 16443482309) (lf 6051198665889813790732) (lf 16443482309) (lf 16443482309)) (node (lf 2023651) (lf 828759092620623920) (lf 2023651) (lf 2023651))) (node (node (lf 2214830101) (lf 1035923578652311580) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839366271999406604316) (lf 7674521152677973508110) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 211114689167456)) (node (node (lf 8412490009117514285188) (lf 6862999537914772619308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1022413882368851988) (lf 1646665) (lf 1646665)) (node (lf 123710025212121) (lf 7969714097152671875092) (lf 123710025212121) (lf 123710025212121)) (lf 3326265))) (node (node (node (lf 1646745) (lf 119855693643804) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 7896044233139708969014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 1022431476971077688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 8191147090228696973344) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 125358016593996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 6125039685380314759180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 8191291218610912624696) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 918836583665713180) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338139) (lf 747675607630135310) (lf 6510338139) (lf 6510338139)) (lf 3178765)) (node (node (lf 127005875298467) (lf 123156845821996) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 1022418280549646358) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 7674674278363839266836) (lf 843875) (lf 843875)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 9297996778346138517550) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1022435873407041568) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563297027211302) (lf 6493974572352735019030) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 11678031918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953480082866318) (lf 7600977394952135344186) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085556881) (lf 1022431477776384068) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584210991) (lf 6789149506826970382372) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870386017198214) (lf 1135033558861054054) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1107986675685179542) (lf 1008919573745631310) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1549287205854838808) (lf 7674692288364302270476) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 7674737355146901635140) (lf 1007675) (lf 1007675))) (node (node (lf 4228046863) (lf 1144027563506122780) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 936826793187852302) (lf 140202833862871) (lf 140202833862871)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 139649654702126) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1022439172210409508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960214593576) (lf 8560081966206000955414) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 918836587491065914) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 9371927876426256826426) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1022439175700070488) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 6936804525309719674918) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563877015) (lf 810742494416699420) (lf 14563877015) (lf 14563877015)) (node (lf 4228358203) (lf 1135024762163953750) (lf 4228358203) (lf 4228358203)) (node (lf 1126021967331868874) (lf 5534689832924518449166) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8523604031)) (node (node (lf 12013838499) (lf 15033171996) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1022425976594284558) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 6124994653782087483412) (lf 53332690018337) (lf 53332690018337)) (lf 3244337))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 123157382692916) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929432590) (lf 1022425978875985968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958115) (lf 8117504223624242528278) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 13825515598) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 8486466156383682871372) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691524) (lf 6936642381429482881036) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056403) (lf 990888681219276848) (lf 2056403) (lf 2056403))) (node (node (lf 1946329101) (lf 819754091852234780) (lf 1946329101) (lf 1946329101)) (node (lf 68723570810909) (lf 139652607492186) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 8559964868217642598414) (lf 139103322218715) (lf 139103322218715)) (lf 3285391)) (node (node (lf 1368103) (lf 9297969755648862617644) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1022424877485293588) (lf 7047028807) (lf 7047028807)) (node (lf 123710025179297) (lf 738671706910261268) (lf 123710025179297) (lf 123710025179297)) (lf 3473723))) (node (node (node (lf 1006739467) (lf 126450682527751) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9371783759039157452854) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 124807186726972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693645) (lf 7674692299359418548256) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 15033475168) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 1135019264605814860) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 720652910354235404) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 990895278289043516) (lf 2023543) (lf 2023543))) (node (node (lf 270359) (lf 12482723868) (lf 270359) (lf 270359)) (node (lf 69823216705583) (lf 138553901154406) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338127) (lf 792711603903922190) (lf 6510338127) (lf 6510338127)) (lf 3326221)) (node (node (lf 8486322024707362447494) (lf 11543642156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638143177) (lf 1022431474689376278) (lf 15638143177) (lf 15638143177)) (node (lf 1859747) (lf 7969840197942238478356) (lf 1859747) (lf 1859747)) (lf 3359055))))) (node (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 6715425586424339398702) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 1044959918186889238) (lf 13893214411) (lf 13893214411)) (node (lf 130307497435301) (lf 972858889278570516) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476787339) (lf 229383) (lf 11476787339) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 119858981978166) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192783) (lf 1022438074309378108) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 990879885126254624) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147957909) (lf 1035953267547095140) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 8412679181188222074958) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631447) (lf 8560009903114404757516) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 8560280145480326545468) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128791) (lf 112157702848540) (lf 4228128791) (lf 4228128791)) (node (lf 8523341871) (lf 1022395190134030348) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451407) (lf 6936804512115580141582) (lf 69825364451407) (lf 69825364451407)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 117659421818926) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1022408385884373028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266394278) (lf 8191075027137100775446) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5301739535) (lf 98964972896308) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688749) (lf 8043708259921224646714) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322158224) (lf 1022431477910601798) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449731119) (lf 7674674287159932289060) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410071) (lf 138547525812336) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423445291048) (lf 1135020364117442638) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14564384921) (lf 936825693676224524) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 8560226106682844512324) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1135024762163740700) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1044959917515800588) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 7305793436785970806798) (lf 140202699579599) (lf 140202699579599)) (lf 3227943))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 8264979113515059462196) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1022424878693253158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1049465172316979368) (lf 7674692293861860409366) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214731789) (lf 12483338298) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8486529196882861523002) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 1044959923018727518) (lf 14161584277) (lf 14161584277)) (node (lf 679987) (lf 846767993571999782) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 981879282806915100) (lf 14563942553) (lf 14563942553)) (node (lf 1126003273486450858) (lf 123159932829786) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605901) (lf 8191020979543525720078) (lf 68725718605901) (lf 68725718605901)) (lf 140204511772894)) (node (node (lf 88255274378863047984037892) (lf 126451354222620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1022438071222370318) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510321745) (lf 8117243013746342936596) (lf 6510321745) (lf 6510321745)) (lf 3424567))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 126455917625396) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 1022439173015715888) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 8560289131788860375062) (lf 1859755) (lf 1859755))) (node (node (lf 7674638256168252850316) (lf 14362402902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 9298140910026889052236) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 8191020978444014092300) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056518695862450) (lf 8191345257408394657840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241624093) (lf 12080021532) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021045) (lf 9298194964217533874272) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980386013) (lf 8117288046444081840142) (lf 16980386013) (lf 16980386013)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 1130524462681915412) (lf 7047094345) (lf 7047094345)) (node (lf 123709622460577) (lf 747678906165018644) (lf 123709622460577) (lf 123709622460577)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 98967723868206) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 1022418281220735008) (lf 13893198019) (lf 13893198019)) (node (lf 9003056068993060733092) (lf 8117504222524730900500) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42333143965709) (lf 918828890909671468) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510351) (lf 9371954895824997842998) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 124807723647038) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484269) (lf 8117504229121800667168) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546404981246148614) (lf 15301910628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 9298122896727891165262) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 8117315066942334484492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 1044943972181000254) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858209) (lf 981897974504865820) (lf 6375858209) (lf 6375858209)) (node (lf 12416589985) (lf 1022407284762116108) (lf 12416589985) (lf 12416589985)) (node (lf 6376054863) (lf 846754799432466446) (lf 6376054863) (lf 6376054863)) (lf 3211543))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 124805576114212) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 738672806421889046) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 12080701492) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 1794259) (lf 1044959921408114758) (lf 1794259) (lf 1794259)) (node (lf 17114718415) (lf 7969840206738331500580) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893717) (lf 16912449543) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 119861129461846) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1008925627905540248) (lf 8191237151226128269324) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104664395965) (lf 8560226107782356140102) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813465) (lf 119854284357660) (lf 15100813465) (lf 15100813465)) (node (lf 13758931139) (lf 1022405085873045518) (lf 13758931139) (lf 13758931139)) (node (lf 1144037465621479630) (lf 8117504219226196017166) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3359023))) (node (node (node (lf 139271) (lf 3539315) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 9371783757939645825076) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 1022438072832983078) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 891795194289569814) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 981896877879017548) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 1144016568390123578) (lf 12550824099) (lf 12550824099)) (node (lf 16443449541) (lf 8117206980551277395980) (lf 16443449541) (lf 16443449541)) (node (lf 2007251) (lf 990883183661137958) (lf 2007251) (lf 2007251))) (node (node (lf 6107389981) (lf 819750793317302300) (lf 6107389981) (lf 6107389981)) (node (lf 33539064504349) (lf 1026940569324912730) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555702301) (lf 6493929531958414721038) (lf 53332555702301) (lf 53332555702301)) (lf 8523849825)) (node (node (lf 99517413531813) (lf 16912449564) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 1022405086275698708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332287299617) (lf 6936696429023057936404) (lf 53332287299617) (lf 53332287299617)) (lf 3211577))) (node (node (node (lf 1384593) (lf 102263507337244) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 138550545711156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491847) (lf 124806918291512) (lf 131406606491847) (lf 131406606491847)) (node (lf 9224444023323630321834) (lf 792721499508572192) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 119855693824090) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9298167931624653324364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 675616914080448524) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 7674692312553558081592) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 12214255644) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091053) (lf 139653010145376) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 738668408375377934) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 100617059377319) (lf 117659287601196) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 1022407285433204758) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976446263456) (lf 8560081965106489327636) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 100067235512366) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022424878290599968) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798918) (lf 8191345242015231868948) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136398098436) (lf 1135001672419213319) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 792729753094504590) (lf 12214730806) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573321) (lf 138003473989694) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211047) (lf 8191345248612301635616) (lf 7584211047) (lf 7584211047))) (node (node (lf 819738705199775878) (lf 15435874309) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107986675685277862) (lf 119860592590926) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 6936804511016068513804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 1044953867785797694) (lf 1024123) (lf 1024123))) (node (node (lf 516111) (lf 113257214492700) (lf 516111) (lf 516111)) (node (lf 12617908384) (lf 1022420478901846028) (lf 12617908384) (lf 12617908384)) (node (lf 123710025195727) (lf 8560136005003482988558) (lf 123710025195727) (lf 123710025195727)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3539303) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1135002771931398190) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 1022435873675477028) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243881) (lf 792716001950433302) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842263877932630150) (lf 1035927978913873974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 981886980865081402) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 1022439175163199568) (lf 14430134467) (lf 14430134467)) (node (lf 7584161873) (lf 6789194543922755797030) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 125358687682646) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 8117540246923703418892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 8191345275000580702288) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3422855203) (lf 1026943867054456860) (lf 3422855203) (lf 3422855203)) (node (lf 15369609413) (lf 1022418280012775438) (lf 15369609413) (lf 15369609413)) (node (lf 53332690051153) (lf 8560289127390813863950) (lf 53332690051153) (lf 53332690051153)) (lf 3506479))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 117659824472116) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 1022420481317765168) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056429) (lf 999881586957074454) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 1135019265209892940) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 927853680941187148) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 6124985642184786214924) (lf 14832672917) (lf 14832672917)) (node (lf 2023635) (lf 8191183127821809025072) (lf 2023635) (lf 2023635))) (node (node (lf 2214830093) (lf 95665028186140) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860061) (lf 14630649946) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441746460) (lf 7969669057857863204878) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 8264952087519248678956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1022418280415428628) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212113) (lf 8117288049742616723476) (lf 123710025212113) (lf 123710025212113)) (lf 3359035))) (node (node (node (lf 1646761) (lf 123151744991239) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 8264979114614571089974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 1022435875017654328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 8560081971703559094304) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 123154228707424) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1035940071998275660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 6493974566855176880140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007269) (lf 8560289150480558047288) (lf 2007269) (lf 2007269))) (node (node (lf 51129237020685) (lf 1008908577555300380) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341815) (lf 9372081021903331885156) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001999) (lf 7305658328797149446158) (lf 53332690001999) (lf 53332690001999)) (lf 3195149)) (node (node (lf 6715398561535624495238) (lf 9298167914032467279916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 124804636590102) (lf 15638012101) (lf 15638012101)) (node (lf 1876195) (lf 8117396136133673811988) (lf 1876195) (lf 1876195)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 9371783754641110941742) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 1022438072430329888) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407277777063) (lf 720658407912374294) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918813498284261508) (lf 1135002772535476270) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953480082833550) (lf 8043699252721969889338) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322191048) (lf 1022435875822960708) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449927759) (lf 6789194542823244169252) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870385950048390) (lf 1135033558995271782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1107986125593821334) (lf 9371954909019137376334) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210438467608) (lf 7969840193544191967244) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 8191246189211708604484) (lf 2072827) (lf 2072827))) (node (node (lf 6375530511) (lf 981902372551442460) (lf 6375530511) (lf 6375530511)) (node (lf 13356277955) (lf 1022431474018287628) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 972855590743687182) (lf 140202833862863) (lf 140202833862863)) (lf 3260709))) (node (node (node (lf 122887) (lf 3441003) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 6863008549512073887796) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1044959919126413348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608659657) (lf 6936804516513626652694) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140973581) (lf 963872583899070522) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 1008908578629353530) (lf 3959873587) (lf 3959873587)) (node (lf 14564352197) (lf 1044959922616074328) (lf 14564352197) (lf 14564352197)) (node (lf 111225344864161882050265136) (lf 828753595062485030) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805780629) (lf 819749693805658140) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 138552827412566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 5903624714399380570126) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 12013854883) (lf 1135030259721961500) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 936826794463068174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 6789077440436839301140) (lf 53332689952801) (lf 53332689952801)) (lf 3260721))) (node (node (node (lf 1253511) (lf 3441021) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 9298167918430513791028) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 1022431476434206768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056431) (lf 8191291199919214952470) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 13825531982) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 963882477960216652) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679371776148) (lf 666609714825691148) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056371) (lf 1044931877553029168) (lf 2056371) (lf 2056371))) (node (node (lf 4093878293) (lf 1008905279020367900) (lf 4093878293) (lf 4093878293)) (node (lf 68723570745373) (lf 125359358771296) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853197) (lf 6493974567954688507918) (lf 14832853197) (lf 14832853197)) (lf 3416479)) (node (node (lf 56628540203047) (lf 9371756731943835041836) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 1022425976996937748) (lf 5436416069) (lf 5436416069)) (node (lf 123710025113761) (lf 7231862348601457147924) (lf 123710025113761) (lf 123710025113761)) (lf 3506491))) (node (node (node (lf 106507) (lf 126452897726492) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 8486421108292781178934) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 1022424880169648188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 7969840204539308245024) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182728842672787832836) (lf 15033171975) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 138552156323916) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 7674566187574735667212) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 999902477678002236) (lf 8523800679) (lf 8523800679))) (node (node (lf 270351) (lf 1144016568389681180) (lf 270351) (lf 270351)) (node (lf 8523341883) (lf 139653412798566) (lf 8523341883) (lf 8523341883)) (node (lf 8523620447) (lf 7674638246268285353998) (lf 8523620447) (lf 8523620447)) (lf 3162383)) (node (node (lf 8486322024707295297670) (lf 1135001672419770412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 1022435872735952918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731139018789) (lf 8117414150532183326740) (lf 57731139018789) (lf 57731139018789)) (lf 3408207))))) (node (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 6862999539014284247086) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1022407286104293408) (lf 13758980291) (lf 13758980291)) (node (lf 9003074085041039229124) (lf 990873288056487956) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 1105948) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9298140897932261146678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 1130524465366270012) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 999887084515213344) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 1035953267681312868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 8486466157483194499150) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 6493992581253686394892) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 8560289152679581302844) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612439) (lf 13690830876) (lf 6375612439) (lf 6375612439)) (node (lf 12685090993) (lf 1022398488668962828) (lf 12685090993) (lf 12685090993)) (node (lf 6376087631) (lf 828740400922951694) (lf 6376087631) (lf 6376087631)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 981880383795314734) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022413883442593828) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 8560009908611962896406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5301985295) (lf 12080021509) (lf 5301985295) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 8265069188806141919290) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008921229187940496) (lf 1022435875957178438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718439) (lf 8560118002699601379364) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 139647037456496) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423445291032) (lf 138552290541646) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509769) (lf 972854491232059404) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566557) (lf 8560262135479863541828) (lf 8389566557) (lf 8389566557))) (node (node (lf 6509830173) (lf 1144031961552699420) (lf 6509830173) (lf 6509830173)) (node (lf 55530505183301) (lf 1022398488803180558) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161194702) (lf 7674728318260832927758) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 837768494254080052) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1022425978204897318) (lf 1695823) (lf 1695823)) (node (lf 128108541313192) (lf 8191201127926667378710) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288473613) (lf 12483354682) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 9371972912422530613306) (lf 12550856883) (lf 12550856883)) (node (lf 14832836805) (lf 5903597691702104670220) (lf 14832836805) (lf 14832836805)) (node (lf 111830139851395718072385586) (lf 8117414160427787976742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 1035922479140667420) (lf 14564139161) (lf 14564139161)) (node (lf 137451504287914) (lf 9298167939321234718810) (lf 137451504287914) (lf 137451504287914)) (node (lf 51133398229021) (lf 8559955861018387841038) (lf 51133398229021) (lf 51133398229021)) (lf 140204511707358)) (node (node (lf 88255274414891845003001860) (lf 15435874332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1022439170734014478) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332555735073) (lf 6125039689778361270292) (lf 53332555735073) (lf 53332555735073)) (lf 3473719))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 12080513076) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 1044959919931719728) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 8560027928508030550048) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 1135024762902249558) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 9371927886321861476428) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560280138883256778800) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 1144013269854748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021037) (lf 15033303136) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218701) (lf 8191075022739054264334) (lf 139103322218701) (lf 139103322218701)) (lf 3178761)) (node (node (lf 96218610196643) (lf 9297996777246626889772) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047159881) (lf 1022439171136667668) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764496) (lf 8117315071340380995604) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 9297969756748374245422) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 1022420480244023328) (lf 14698537163) (lf 14698537163)) (node (lf 9003074083391570215076) (lf 8191291198819703324692) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217805837) (lf 94566926385196) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 8486529194683838267446) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 124808529051710) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906480301) (lf 8191291205416773091360) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879251) (lf 15301640199) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 9371909873022863589454) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 7674638245168773726220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 972891874627551294) (lf 16577781975) (lf 16577781975))) (node (node (lf 188431) (lf 1008919572671741980) (lf 188431) (lf 188431)) (node (lf 103366442483872) (lf 1022408384273760268) (lf 103366442483872) (lf 103366442483872)) (node (lf 8523604055) (lf 7674692289463813898254) (lf 8523604055) (lf 8523604055)) (lf 3326231))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 1035923579323858990) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 1022424878559035428) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454243941) (lf 6936723451720333836310) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198697611) (lf 963870384875814966) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 117660227125306) (lf 11879702673) (lf 11879702673)) (node (lf 1728707) (lf 1022435876628267088) (lf 1728707) (lf 1728707)) (node (lf 17114718383) (lf 936838887815757860) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825475609) (lf 16912539772) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 9298140915524447191126) (lf 12416639157) (lf 12416639157)) (node (lf 6376104027) (lf 8117504218126684389388) (lf 6376104027) (lf 6376104027)) (node (lf 139104127525053) (lf 8117540278809540624454) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100813457) (lf 14630469660) (lf 15100813457) (lf 15100813457)) (node (lf 13758963909) (lf 1022407284896333838) (lf 13758963909) (lf 13758963909)) (node (lf 1144037465621446862) (lf 8560226076996030562318) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3408175))) (node (node (node (lf 204817) (lf 3252619) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 112162266251316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1022439172344627238) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 936831191234363414) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 112159112429644) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 138550948364346) (lf 12550824083) (lf 12550824083)) (node (lf 14564237461) (lf 8190993956846249820172) (lf 14564237461) (lf 14564237461)) (node (lf 2007219) (lf 999890383050096678) (lf 2007219) (lf 2007219))) (node (node (lf 745531) (lf 927837185984806940) (lf 745531) (lf 745531)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 6936651389728249266190) (lf 68725987057693) (lf 68725987057693)) (lf 8523751521)) (node (node (lf 125906229502117) (lf 17046683676) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 1022407285298987028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510288929) (lf 720657308400746516) (lf 6510288929) (lf 6510288929)) (lf 3277113))) (node (node (node (lf 1646737) (lf 112159246352412) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 139650057355316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439662223) (lf 1022424879901212728) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 7674638256163890004000) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 14630821978) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 9371954907919625748556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 7674521151578461880332) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 936849882932035640) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521677) (lf 1135007169977434140) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971885) (lf 126459138850916) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034767) (lf 7674584203072756809742) (lf 53332690034767) (lf 53332690034767)) (lf 3293449)) (node (node (lf 127005338443943) (lf 119858310889516) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 1022408384944848918) (lf 15638012103) (lf 15638012103)) (node (lf 1013430876934635680) (lf 6936804515414115024916) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3293529) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 837765195719196718) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1022425977802244128) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 8560280123490093989908) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112709673787531) (lf 95666438012974) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071953480082866342) (lf 138550679928886) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085573265) (lf 127558583386174) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523751535) (lf 8560280130087163756576) (lf 8523751535) (lf 8523751535))) (node (node (lf 963853893275631750) (lf 15436128358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986675685277846) (lf 9298140911126400680014) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 8117396131735627300876) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 999920069864292414) (lf 1040507) (lf 1040507))) (node (node (lf 778255) (lf 13825064988) (lf 778255) (lf 778255)) (node (lf 12349472928) (lf 124803965501452) (lf 12349472928) (lf 12349472928)) (node (lf 140202833862875) (lf 882783596854099982) (lf 140202833862875) (lf 140202833862875)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3260777) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1144009971320356910) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1022438072698765348) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227529) (lf 7674638250666331865110) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 927837190414786694) (lf 12214902838) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1044959922079203408) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 8117360117232259432486) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805780631) (lf 1144052852877934716) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 126458199326806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967399051474) (lf 8191345237617185357836) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1139548160517701820) (lf 8560280156475442823248) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11208532131) (lf 1035951066443415580) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 124804099719182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338141) (lf 5903633724897170210836) (lf 6510338141) (lf 6510338141)) (lf 3522863))) (node (node (node (lf 598057) (lf 3375485) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 119858847760436) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 124806381420592) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941707) (lf 1044917583901868054) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 981897977524863054) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 113263388508236) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482261) (lf 6493920523659648335884) (lf 16443482261) (lf 16443482261)) (node (lf 2023603) (lf 8560118009296671146032) (lf 2023603) (lf 2023603))) (node (node (lf 4093911069) (lf 11677319196) (lf 4093911069) (lf 4093911069)) (node (lf 33538661785629) (lf 1135026961187209306) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305051) (lf 8117243010447808053262) (lf 15101305051) (lf 15101305051)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 810742498443296812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 1022420479438716948) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212065) (lf 8191075026037589147668) (lf 123710025212065) (lf 123710025212065)) (lf 3391803))) (node (node (node (lf 7379454317793767374980) (lf 125351036682247) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 1022438074040942648) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194605) (lf 8117396142730743578656) (lf 7584194605) (lf 7584194605))) (node (node (lf 945853788350218387) (lf 123154362925152) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1499191) (lf 126457528238156) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 6789122472035066576908) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547829) (lf 936852081955291196) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 1026922976333217820) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216705591) (lf 15435956326) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338135) (lf 8117315068041846112270) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 8486285992611741450374) (lf 125355869110316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1022424877619511318) (lf 14564335817) (lf 14564335817)) (node (lf 1892579) (lf 846758097967349780) (lf 1892579) (lf 1892579)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 918829989012013102) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1130524463487221792) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805324288167) (lf 7674566193072293806102) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918828891447050372) (lf 819754097153851444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071952929991475342) (lf 8265060181606887161914) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 1022438074846249028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927727) (lf 792723698531827748) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 1089648) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 125358150811726) (lf 1515577) (lf 1515577)) (node (lf 1549291054346862616) (lf 8117414146134136815628) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2089211) (lf 8560181070686570725444) (lf 2089211) (lf 2089211))) (node (node (lf 6375858199) (lf 1008923970718318620) (lf 6375858199) (lf 6375858199)) (node (lf 13624713411) (lf 1022435872064864268) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 990869989521604622) (lf 122610245099727) (lf 122610245099727)) (lf 3309861))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 100067638165556) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022413883576811558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 828744798969462806) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731791) (lf 981886982274367546) (lf 2214731791) (lf 2214731791)) (node (lf 12282405043) (lf 123157785346106) (lf 12282405043) (lf 12282405043)) (node (lf 14564352149) (lf 1022439175968505948) (lf 14564352149) (lf 14564352149)) (node (lf 1007735) (lf 7674674288259443916838) (lf 1007735) (lf 1007735))) (node (node (lf 12416393365) (lf 918828887084204060) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450858) (lf 139652339056726) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817037) (lf 666610814337318926) (lf 53332555817037) (lf 53332555817037)) (lf 140204310388959)) (node (node (lf 8338730055520019054755) (lf 1144037459110920220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1022431474152505358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800657) (lf 6936651393026784149524) (lf 53332555800657) (lf 53332555800657)) (lf 3309873))) (node (node (node (lf 1384583) (lf 3473789) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 9371954894725486215220) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 1022435874480783408) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958091) (lf 8560226081394077073430) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 981902375571374166) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 8265123241897275113548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269854691476) (lf 7674512144379207122956) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795))) (node (node (lf 6241361941) (lf 1026919677798285340) (lf 6241361941) (lf 6241361941)) (node (lf 12685107381) (lf 9298185957018279116896) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 720654009865863182) (lf 16980353243) (lf 16980353243)) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 7527109346167288709164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 1022431474555158548) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961617) (lf 7674584206371291693076) (lf 123709890961617) (lf 123709890961617)) (lf 3350935))) (node (node (node (lf 9597722763) (lf 8926396444) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743847) (lf 112162400469046) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 1022425979681292348) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 8117414157129253093408) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182836929063844724740) (lf 15033491552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 139651667968076) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 7969714092754625363980) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1044938474622795836) (lf 8523800663) (lf 8523800663))) (node (node (lf 516129) (lf 927853678659469340) (lf 516129) (lf 516129)) (node (lf 4228309039) (lf 16912449648) (lf 4228309039) (lf 4228309039)) (node (lf 52232909938767) (lf 8117360104038119899150) (lf 52232909938767) (lf 52232909938767)) (lf 3178773)) (node (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1022438071759241238) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076773038304280644) (lf 8191201126827155750932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p27372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c330865d038d0726382871504620af40e4833d06920d4c7d141c98be61f5c3ed875d0ec21ebc416883f051607bc30d41c7867e0d843e589d91af63b6411684531f5906d60da86af141a198432e837903d629220dac2f70d4e29942f98a670ce61abc50686ad14a21c5434988a70eda07b452481c7054a07cc1a481c905161adc7788eb1064a1f343ac879b038606d419e87d70fb61d743b0882d107e18640f7c4530c9d07262f987150f5e1ec43ae875f0fae20bc19e86c30d6e185a0e3c7151dba3b4c74f82830c5e0c943d787cd0eba1d643eb879b0392071c1a981b5067907b6330865d03d70b1c1a341e98ec61eda0f3c1110cc219447dd811103ce07a453786fd0e0229940f88a3e83d3079c35f8111042a086c1838a630cfa17c434981db0d5a1abc3538a5114ce2834532822d054a3ecc0f487ad0f5e1ec43b2875d0ebe211441d882f0d7a193c224861883d31abc50686ad14a21a4c0ed8faa83cf044410a821b060e298c33e85f1042e1a4c0ed81e714de1ab435786a714a2299c5068a65045a0a947d98c690c2e20ac416882f0eca1d743af884510761ec435e864f08960a120f3c1e70222085410d830714c617c434981db115a07a453381ed14a21aa43588a6503fa28347d981eb0c2e2924417885106f61ec47de41ed8ada197c32e85850b1615e47748a5683d31c5c088869303b607a451f81ed141a08b40f58a4906f61d6c1528a6683d70b1c7d741e987061c5c088821504360c1c53185f10d26076c39e886510ce1d7c3b0882f0f6607a450681ef14ca299c7d9861683d33ef453341e794ce06f408881e7141a07a451f8fb503d62994382821504360c1c53185f10d26076c7d98fbd0c2e3f063d88fbf90a220ba7dac3731f693ef608886930cc219440ed8fb71f7727641b68f7e9f7308c41414fb7845a0a941414fb59f5e29227d9c62d0c5e0c1c5314fb18e96299a7d7c6610cba0d8c19f4fad8be63eb47a2cf450c9d3eb63d78fab814e0a12360c3bb0c3507ce330865105420a947d1411183e6295c08886c11491044608881bd11551d6e39e875b050522ae330865d068d1b060a689648c3b198432e833e83e70444011801f0d26076c45686c114ca187435586a90d4e07cc5068a6714a229bc51f83850e2e1c047d5856d0e7a219c3b087b310023eb452a80b9023a029c0858d5b0d6e22aa7d6c56d0b26296c05384850516193422c4fab895a197c32e853a9f5304ec08a4fa78e1a1d12360c6c114da299c308865d115a1d2c53786af03f61c343a88a5b0b2e1d127d1c26d13b13e863a58a6e860f196c32883069dd3296c52a855b096614d2360c65d0ca21ace378855f0e61044608886af14de299c32e86510e961d3c5368a5b0c4315943788730860f1bbc30442898d761ad47744111915a3e840fb86210e221aa43538a5114de0444144856d0b0a162c52b8a5509661452144c6a714de1c5c3548a5114ce1874506869303b622b41838a55014e0e1414487af0f661d743b0883b10ce1cf43a786c114b61db47d18e6d1b46368435985930c9e100c52b4e6d816e034c06a8e6d1f4b05ec71a4fa38d6e1aec6d18f1101ae02da144c69305160a241188a490cc219741638fa28edb198432e8231045a29244ec82c706c20cfa183c6a714de1bfc38b869303b61db415b8307058e2924118837b0e7a218c433875d0ec21f5c3d9833d05060d2415083908edb1a9c53786ff0d5229443b68a669f471f2c19f41118d4e29bc3548a5114ce188430e8611141a076c185830f0222295437f858b0edb029c3b6481b9036218442b476d8d26198432e876d14920cfc1b18d978e9629b2455c7170e7a1d6c14447ed908e1eca3e5c2a506c227623b6c71704620dec145873d0eb71ecc4238866890f02e405b801d00d6045a088ca51141a0bdc45688a91156229c08880a7070a164424380b70eab034c06a8396890f139c6cc8d871b4636841ed821309fa367409983290f961f3c3aa875b0fda1db41e08059073602ec2438d9700ee0fc46cd4fa183ea1aac0fc4f9f90861db27cec39d07950bd601b8215036e0752175c2eb0d9e0bd204dc03304c2026a7cdc8550f293e6625985369f2f03c407786e49f2b0b0419f4f93822a1c4c08b4f91857e0c5a7c7c035057e0b2c0834f8d8dae1b8c2854f8b89ee13ec3724f898b961aec2464f87806a04fc03b4f85836e074a7c1c6f905dd3e062fa85f9076d3dfe10b821504d93df6024821900ed3dee02583ef00ed3a4635b86bb1d213de62fb871f0e121b927bbcf75013a1a3c1364f758066026a7b9c8550f353dc610a8049036e07e27b7c049042e07ea7b6c8530fd93dae35787429ed31c7434286ef0e653d9e38b870107061cf27b2c3f900ed3d4625685570e4216547a84f6390c21f527b0c721094712b429a449d893a01bc2514f5f89020ffc2124f3d9e7a14ea7aec723046e0d841a142518d0609427adc71d0d1a1bc41b687329eb30b0417946078bea181a7abc7130dc93d5639084090a713d4e38e868b08121ce436685388b3f1c84259859f1ea3103c29a4f4f8bea0ed43074f4d90b61f5a128c08f04a13d2e15d833c9e930fd43234f478c9e218c7a2c85b10753d0e38f87469e8314e437183449e7f14e479ec4b9097600a279dc70d0e9119062af85348aeb15d41ff83bb08ad18fe31f80750c81) (ReplayFast.packedGroup 6 0x1240fd41d3806e074a29bc7210a6d14ee390853a8a6b1c8429a45398e4214e2320c7210c813d4e2b08f528e6b1c7439a409f8066027a04ec033013906fe2fd81be874717e41d14107806a041a05ac045016902e602280b88c5717dc3154117808e045a08cc04702310476023811c8237011c08d40b7808a02da058c045016102ce02280b2814300cc0504115808e0452304c5f50c1118362fa860c8c5317dc31446278bee189a312c5f70c49188e2fb862283a300dc0e841d9806e07620eac03703a9075e01b81d6876f00e41db43418e460d021a2c7230689182e2fa860a8c1f17d430747398e3a1ce239bc71d0e6d1cce38e87328e631c7439847f98e421fe200cc037003120ee390883a8d2701243494f8180723e02246c0cf07ae1232043c0b1010a021c3364faf879a17e41d086e49f5b33a40ad8db69f571b9407b8f009f4f199412182410dca12d625a84b700513c063328663011207c2763cf010c263b1a7d1c08701653e86025850c9f3f17ec33281d504dd2146010841110a13e6e25584e09c17382c0b5816f19c9382e70a81671a6d006602f801903a935167078d45089e382a7b5ce23031e35923eac5f30d3e1c140ee86168a27144c3ea4f4b9f820a0a3d5c8470f5533d66e4815b19e9371e1188f4a99e733cc0ad8dc69003211c4004f5f82a6056c67c4f4797b22e5c0b38c1285a30b4437248298e3608c41b9833c8f8320a442387c09e831fb43ed4f3f8402314276ecedd00b13c5e02c8edd012920e642388288ed7213c3b58058891b123441c80589de304e403b478b90a61e2a424c85b10921b1a3c0c8550f012c5e58b81aa93c30d3c4f04ee987be147a76eced90ed12cbe3cb81aa8eeb3e6c3ba4851879a11f23e2c8510f89204e42788128efb214c3be4b179026213c3cb4803962e200c5974b178b02162c58b4ed990aa1dd2769c14501be01da767c0e100ed3ac61a789c29d3f3d343e14d978a3e219602c8f9f1029218602c848f107320e43b54841902620e64278804901b051c03b48038b0a2c32272ccc10e76325226ec4dd0d9a13923c9c3a1073a136a3c8c71f1ed5068e3c9845b0b96174427981a3101a21443c847938ffe20044288847101a1e4c27985cf03451f2e38f87090d4e1d0a3b0c70710711ace39086b28c431c7431041118222295c0a58964867f0cfc3a144a390a22032088c4a31492072453781110b2e296c3e5876114d91f2e2518a490687196432a83630685190625686408eb31a64241864f0f96115a337c8251005128e32a86510cde1d64430886514da299c3a78a5b0cde195c32a855b094519be4328a6d0d1a2764117868514c617c43458a4f14ce1c6c337856d029e295c4208a6f0d2e1d3c52d85930b2a2954528837d0dfe0ffc7a3873c9083053c52b856d10ca29b434689d9045e1a1453185f10d16293c533871b0cde195474f85970b42168c52d8a5514a212041ff864f10822094401857508b229940538d969d3f195434a869b14ca365e50687091ed531a61558296915b0aac14d48a78f8e20c6423883090cb3ec45378a670ea2296c3a3859710c3053c52b47478caa19443a3485986e20e5242bcf6310ad211642b87fb90c21fea360c5f30d8120fe06a80b29077198c36f85389073042c182482f87761852415c54d0d06023c7af41eb8e4607aa40ec4050875205e1fa80768ff31024256855d0a710c1e39187d1068a3d0416682cf060d1f5e7cf80588fa31c8c335824104863cfa3e5c83b10b61ff23b2c8170ebf208c3e841118222299a289c7650f5104463918111147e144c7d38a6e8a271d7c6cb411182221d7c536872306fe28343e586af1f4104463af8a6d0a261c8c533874b14de1d1c3a281110d5e1a9c3868ecf141a29940ee8a3e867f1b5c19f47cb8e8e3e823afc75f0f6f1594203c363080d1ece41f864e880f1c8c39b87350cb2101a142c7230dc60b3416782850a751d763ae88588f5f1c8c11e83428f5b08f4336479b876a10ea3b1c6cf0dc6137a3afc9650ebe052c52b475f8ec60d8c3b1855f0ebd1db6037807303611d7e3b685130ebe3c5a3b6c76314b61c8c4b2854d0a86293c52b84ad081219023b1ca6d14b61d863a88a668ebf1c8c3af8a0d06fe0e1451f8a6f058e187479d475f8e4608f419f86d7058e28fc1c18a6f0d5e1d223adc723058e0cfa3acc74714dd1d0639182c7068112be25784b100510d1e39183468e03072453745138a260724537856d0dfb1c8c3a345138a2629540e48a6f0d5a16345284513839229bc2b687230e161d12286c5130daa143230dc5f30c351b0e2fb86a9078e1c3c31546bf8e161d0235ec21b042a1822349c5f70bf607da30cc7651072193a229c64f050620ec42d87ae8897193c42b8861107111263918342884b1c8c39984078d9e0cfa0e4c1c914cd0c9642d881c860f1054142c413005107ce2058407005107c62fc85fb005107be42f81ed908e1fe20f3c67709060ffc047842483931c8c3a5874f14da296c1b181c9067e1b3c2b2873483931c8c32c85650e6d071e2fa86ef0d0a1822088c11114de079c0dacfb114d904460f38a6d0222085410d8219042e07fc03a806d0d26198432881db115a1ab435786a714a2299c5068a650ce606d451f81fd003e009c0de80b507960dfc0e48a4914ce19cc3538a650d5e28343568a510e2a)) (q (ReplayFast.packedGroup 6 0x168c29e88ab152a1fdc11581ef034e26544d08f5d02161c1c3e59095129227141af83bb12c6415442f885d1002128c279855d0b9a15d44c247f796d226e458d8b331eba1c1c3e5909513e22d841af868107761a7452c8ffb10be20c430d81dd20be28aa0f7d0450b42168c0f7822b964a2cec4e58f5d0f9627f45bc855d15f6120441585750ff61fda0f7d0450b42168c29e87150f9642542ae81ef108a1b5c1a38af916462ddc115867f09020ffc2f9869d1e8a1ff42ba484591562a54085849d212a1f2c29e87910e86194433083470d9e0b0416782cd023a27ac1bf89551442287c5058a2f0cfe12047fd88450ae927ae70e8e4f206e0e242e58f5d03a238fc7288e2d0996131c0a28dc10c1e392c0d882d914c217f403786431cad07be4d08add1eba0d7c33f89eb14a607bc7fd49eb934227ac584882b15b940f681e8790a12f1ab484850958682112436b86610e851de63bc8784a12708f41a34aa9845a0a1a550caa909022a82848c70d0e85423e3468732a11b1be4372508b8d1a42261b68732a10f0fec324508583821bb43005083865e420615f8f82a0ff0d3c412507da09e2dfa80cc361203141ee3798732a0f31a3483bc6f10e6540d61b19033206a1cca83ac70d0f2141ce379836b0e6541c616481f6a0df08cc14d506d846619b2455c2c70e1a22ac3a14fa785823e9c7ca506b8eba1caa834c4030d4a1172404c1dd0ec11b1e3e486c68f7f1efc404461d8e8a3d0c36b861ca0cf1bdc30350558dd61a0482a50658e8a3d0c36b88aaa0c701fc0144ffb8dd63fea830c6a11ecd417e3c8823d207941761af8340903719fc40d505b826a045282cc1cf0c11415e38281dd0faa229e4538300a0ab0d6439550538e9a2e02828c3751599413e5c0904d8e9a2d9a825c2430891404611e9010850f029c3528286a09305ec0bf8e50a08f100c05386a508b141168188b54a08704ec08d504186fe0dd450b503f81b210fa81ec6d7068d40ee20285a8a07308640fd503780da01c40d850358ca2196419f50338d921b3c30e8742a063052c4e4502f8d5e08f419f502da05a0d6c1ab89fca05b29a41ae89d6a05707747625029828606c40368336a04f0b041a0502587f6191a811c6f5076d408603584a6a03f0b04177501d826e045280dc1cf0d12183a80cc2370689405e11b9010a02b090c257501381023dd27d8c4091f6140461af8f948c83190432b86b2a01f1c243538748a01b12b426d500b8d56188a804c1bb03a1401e1ce83c8a00b1a9c38483ed07f6188a801c6a70e1218ac311821b0c91400625584da815708fc055829a9fff0edc26d4ffd843607d27fdc35b0e551fae1d487eb00b13fe634286ef0e613fde04384769feb1a1c1d886069fe7157c39a4fdf8d0a3f7a7f8c5570a6f12b429b4fef8e161d127f6c13902293fae11386429fd3089c3234811880612a4419866f102211740c784f49fcf0a6c14e823b03f13f9609f81069fc708f41a24f979f2e041a40dc81b0e553f8637a86069fbf1bbc303479b8d0e1e6a7eec491080a11ca7edc2af055a01da7ecc55d1ec13f5e3578f429fab1a1c37a83b50c0d3f4e34585610e613f4638587909f9f1a143104fcd8d5a3d0a7e5c6f10e693f2606b80b69f8f200440f4fc58d161cca7e1c6ad0d7d3ef627c852c9f6f1bc47db4f4d9e9a20927ddc4a701c2038c1cb4fb7893a3ed634585690e613ece25485450a6310042984fb18ab214d27cfc6ad0b3a1d227c4c5570a693dde10e81d89e7b08943214f178ca21d0a6e3c4030a6121a615982b100ed0aa63b487bf0551216e069807690ab164c259853490a7089432347ff8d5a1d22278c7ff094613c2428c0d5016d11d632f8474909f0e741e6484d8d5a1d0a0d1c57b03451236021848c909700ac78b475987fe1d62043c045010d211e2fa8f9e90870054428483d8e423cf241bc0331eed20be381882e867f1c7c19f482787c63e222bac69d0ae9209638d8dc690471a6c7db4487808e121a2ffc5f10bfd03ee01680fa8c2b17cc30a41c5805e07120e1c02f03850ea601883a8812300ac04840938056024a04ac02b0129043601f810c81ff00b407f40a9807a02a20f0c04103c1078e02081e283bf01040ef4101805a04021d5c0310755079602081e481fb00b407e43bf80860efa1e0c04307810ef602183bc8c2f17cc30b482190b6209a3cec8430f391de64218778900f210c41b47bd90861ef23f8c843100d1f9e42187f08fc3213c3f347a5909e1e923c1c84f0f051f263f087c89023209440847b3908e1eca3efc7df10411fae3ef87ea90331f7c40c480b8fbe202a3fac7df0fe91efe41187be8f4f208c3d3479f90461e7a3f2c82310d1002e42a800a8f4321543f2477190a61e82363c84d0d8d1dbe42586c68c9f20f432740598ee201623b4c76f00b11d9e3b480588eaf1d9c02c400b8eae002a19ec71b06791cae38a872a8e7b1c5c39e45318e3214c2300c5f10c013e8e0228fa29f53011c7d4483f808a20fa37ec6af0df91afe38f86be9f27011c7c9409b81b6026a35ec5f50d793e760258f9c9f331c847cc4f958e463e527c2c2151f0907d602481f483ef01240fb41f9809207e20fec04903f90f3602583cc87a3012c1e843cb80960f2a1e4c04b07910f3e02583ce8e8b1c7c3a247438e3e1d0a3a4c71f0e913cee38f8f3a83f7) (ReplayFast.packedGroup 6 0x2c9676c8b24873f0e7c1db47eb80860e6c3f5519385ca3f923fac1290fe945d604080830cd943ae01681ab0f2a1e5c3c0876b000203f23b2c51f0eca0cb22aac7290aa93ac610a90ea92ef00b48ba495f92ee3ac44af43bf8736184c1df51918aca3f2a8c7c0d11ee911a601980d900ed117e22f84690cd91e861ea839b077a0ea43d087eea2e311d42028473209e1ac48b84fc38b4a3f0a146c28d052219b28c6c0eb05b203ea8adc20522b5462e2eb81b0a31304ec27e8116a30f01041ed86130ed21e9e3d381e281eb141407a8116a30b11ac7d14f6581c63d928c1c15302ae336a844c68d0d964222410c4ed18091806300882110593dfe7bf9181862e07e2853c0c5214d26de4db89b49443011c0248a2098d7457c6148c6b05b62f528bfc0bf177d45f636f86cb074a13828bdc2d7025603ea8adc2f906452bde3178af694c717d45315159a2b2328c1ee8cb69e7f456c79f8c3ca2f30b6c0e15177826204a45f051758fae1e1407e517381a245c603f80b0a2df44f45f4516d806e00cc139516b8fae1f3c1965169818a459e03e8090943f17d42fd8a1ea2cb033c0608bbea2c715a41db516185f60bf46214e2d8bea17dc59c8e2d166944fe89f8a64a2bf457c5eb82d5179d457e16b82d918554576219809ca2b708341038c24a2b30f941f08c9aa2af055c0a98bd6a2ab03140668b9c964b1e04592514da29a2e540b38bd6a29b05a48a65153802a016c04e42e785ce43f28a8ccb70b9a32f28a7c041007a2ec28a6c16d170d30fe61f8c670406314261fc211040e30fa891c3ed224516ee8a68caf0b7632d28a6c5cd0b7a32ea8a5cbe10b9a2f7a8a4c1531829451e0a98c18a28b09ec5e451438d7231828a0c12302522ff489e8be09807178c3984b018cb6198c23f84730dbe14d46018bf9089a13a4580852f17fd44fe3178a66a27b04d40768106a1fb17d42fd90fca277118c1e551398bfa305289bc043007e2fe289ac09d2267007408351318da61b7c2fb85f90a22143c23083caa25f44bc2e685c7197144be65885c3195d44968909124a25b17d42fd822103a944a68948c14a257119c5174f819f6a3e02894c5d11935449e2e88cb6a24b30642e58c1aa24717dc2fc84f9079944862e785d1195d447e216911d87e20eda88dc68d0e61446617e8beaa22f1b4c3708316a22b30f45f482d918f1444e2fa85f7222327044e4862f138d25862fa85f712c62584317895ea21f17d42fb806100be190a886ccc302b2308a885d10b1742059c5f1510b82d605bc5c35109985217f46375105a20a3074883c155174144160b18159171526de4db862f1371440e0ac8cc2a20307e414b50ff996e1aec63350fd843e075287dcc0d180e0b645e650f9995632ec2768c02a1ef085c0fb448d889e123287ac07300e2190a879c6cb0e6143c607184a4a0b31bdc82c486590ca1462877c6510cb20a6a3f3c7e7102943b634486069f2708640fc430f9f260c3c08a50eb836e07427dac6f11f6943a606d8f74a1cf075417a82210c49439609e81069ffb18ac7fe8622a1c7183c1108606a1c31a3c139503f81c240fa41ec0d908810a163718284848319ac12082431079437e2048534a1bb138421b84dea0f70d9483d508d8956423240dcfb30a8a206a417c5f3105d436e09b81168a671b8c29987d1068d436635a8456a1af04e408d42858a7610541424b2f8ed62cba86ac5690e6d3d3e37a8f4e9f33164c7cc50d383ee0c52868c5931f61433e2ce900ea19b165c3a4473586d61cd2865c71f0e1a432615f86e4a18f08bc19e50c58d1641ca49cc22f1271430e38886e4a18306dc0fa50158dc642c480a8344903b124440e50bf8dae0bb285ec27504e2072c11c8028a1770ed427150598d1241627d3c7231f4d1f263ea81dd106a1f2418244b5893a129c06b847c821f008c00e810f096942e614081dea16f03d407986e4a16b01fc0688f75013a28bc05884050d623fd2222c6510cbe10fa21ec4450cae10f2859c439085619b2858c2cd04820d123f4c0fb06461d7c3c3479f8f3e1fa20f0c61303c142be06688050916111c51750ad8272086418583368ee31dc40ef90ab84ee02c2854c0c5005600fc07487670f022c5a853c16701292c5e0b380fc8feb03ac0a980fc80af015c02a8051162e14623c7c7f50f1d11ee1cd83a888eb11d423d50a58c8e428e038852ca143038c253509f80d614b284ec0dd0949426e1f783ce9fb310247ec50998d921b5426f504f8ca2197c2204ff58d1e41b2725c1450a5938b63178b369abf01d403684a4886b0f6c3b544278e1a1d1218dc427086a19b2189c31b0dae0c4a5bcc227210d2dde09680e909da0432194c04f00a21d7c1944b3b897a13343724b3381d203f20ddc1bb03a92c9607d800301212c6e0368642861b0c3418486e4861f0c3c3724afb81ae1282530c4610a0e0f2252cc70b0e85294e03d80a8945f01fc06880b294431b843698318943f08740ea49fd843e074a4f8c5450a92260a40bc039102d27ae1f18cb6938b329c6258613197912d625a850e909f0fa442741c38366070a4d0c25d03a526165f482db1879216e3038ff5109d07be822855f208a155c0f78b7e908b08f40f5482b90b60a6a3fdc0d901411fde09b811a8aeb034c05b41ef83de413a115c18f1abd07be81a81ef0b2e41120f7d0450b42))) (q (q (ReplayFast.packedGroup 6 0x25224b1c34b06a2258a939c23304d93fce3788ff2a4e33e7428846a18d42162c39e526fa4d20e62936c34d141d49ae8d08298a4d301b4035833695530a945545267826a046290ac357045a0a94127451384620d4404782a5067a144c90a506d8d6241b2908d2110e6137ae2d1840f1bd6492242bc33d10ae1caa456c6af1159499603582b4a4c70b3c1a0524b828606c2908c6cd0a6941ee85b811c9f2b4844407449f87f2127a1b2c3651f2a196483d50858e26492a3e0c36b1ed10b7e0e090850f820b7a863c37d218d4986335829aa4bf3e14189525d857e0cbc18a525b8e1a48663a187450d5a16a23d9c66104e1104e15b84128ce319c43d9521783a2485c90c525981a602ca92bc2170569495636585f51f0a0bb27e0c2c91f810dbe379868d06de1cca929c70b0dc9112e2f9869d0895494601b803505e5461e09a9186a49f0f1c38786a91ff9114e2f9869f03ba114a5a4c21503ed2c465a485910b122c425a4cb490b0e2c723d6c71f0d5e1eb2926c70b249716843a252498b461ffa923c6cb0e654916202843ea4871a9c311506d8d1a42248365241807200dc30744b7822612dc07b523f8cc61b9290dc14f029226ca209c10903b60c72166c23d068e0b34167921d0cbe1054209921b009200a291ecedd23a148ee3668538a473056c68046038c061a4291bc3df10c936c60c78db0a46b0124025862aa46719ac1375231836e07da168c40f0b2a3d82013c025004e0b427e0c2cb0051185e1418fc10c2d08d61618234a15f1a9c38486249e971dac8574811877620444174235846a3d2a917c037006609aa916c49124571014220424f811e1a0c12752299bfa347c0b38e7ea44f05cc0ba8e7ea44b3594711819d1d2933a66db8dd7033a34f2663cd03198e06746744e77831635326f5c6d50a7534466f5815b1a21345e73b81551a2d488e8ba809ca443036c0504e718ca2197c21d4dc99ce2057c0ac8dc89ce339c40a98dea9beb37d40ad8d169fef1984332866b1fed487e09d8116a0df09c48d0906ea43b1b8c29c521b852e20fc14f4f8d9f1a3ea428a52198c8e1822303d0e30c8e181a90bd21300ea0fd40e88608a42b19dc1274f498d3a0eec408861a8d7b1af4142c6091e92183a120c241050a0d1a909c60f21c60742908c8310c35483e3f687c6a17f1b2485f520d847a3e52905c0b9010a0d128c3c0ed022d3d2e0e581be8cf707747a591868c3319ec2f881c1045a0d5c30c87a904a148261f783c8a1a312cc86852078ca2480e36487429a13023c1ab8d088103027c0408448884b1a3411b84248c0319c43178601230d229e38281dd114e461e31787d4a18f0aec1a590c6a1d704a4875476582661d923f5c3d50fd53ebe10391868fd304ac3f448118b0e20423acc04b1f5d19d633a87589cdb011473651f787ce47da8e4c2072391430e34990c2821f019408750a9824642a2812c227204942961fd90a48f931c143e4485b8d0e216a423c653108d47ce1f391f29d3f011c74f518d825646321dfc3e1077d12e620984b8a2f308048bc51418262450258bc129162d078610381e083df15b40f749f18a8227c2829c75120a541363a5904c904f033c413519d828a46720e1c201038545a60aa9168905f1a744174a6187d62982529c0bd14a5268610e89a0a0c31644830518f81a2480a860c07f231d406e10a90c08def1bdc80d50d58d164352803c3e9200d3e761f48f9c9f0b00dc7c250478b0e411a19fc23706c20cfa902c7110c552036111880c8c4f1aac3134ee9843a0742403c3f923cd1e7e06e80a087571bd430641c587c217f404e8f75082e09141d5879f038918ee1ef86b50b9618ec77488071029480e03f8a2f24031ac405847e78fce14628ffc03f024e1daa833c1d120ce074a0e2c2070bfa06cc0e251fd8ff2158c2d651fb8cae11e28fcc6b108ed47de10991f582661daa8f9c1330a3d1dd63ba81aaa3e305140d851efa00618fa13ac275020147b600d83b69ecb08947b251eb81c6089415a51e981c2129a8cfc0dd233d479e1128648a3cb038c2504ecf88ce035c24f44238cfe10042a284229d3f04dc767464b857a0c1474f833c8c2b193432588011062115c35a8614a3c70a3484fc0d5010d2cc62fc85f70dbe1b4c2858b1987d60f2a587cb19161e161c5984b198b1a160c58c429d80de427a14ac29d0cc20a528efc2c7203112ee09b91df022e12ec29a51e1858e3f8a8efc13723bb03d429c51db865e3e4225cc4b90a7147661528d7aa3af08e40444b3382422cca8eac24503ad474603d91d0a3a718fc7a7c6871e9d472614091c8a3a302f4049400f802e003c0a083f700ed473e1f68076a39b17740d8515d81ba45728e5c46701ae02ca8e4c61303c9471e1f6814509f2176c29651c58bc206c213ac7870ebe0cb2135c26b0cb209d28e1c04312ed1e3e086878f078147061628f82a187008c0fa81f70596430a592c1ab164a1e528dfc147066d46f637a81d4a377074487681d4a3731ad424751b7886e02728dac0d9013946ce273811aa3631e043fa51af81b23dd28d6d0750d5e1f2c7c98296a35701f404951a9895a14e284bc5a9212e16aa8d3c65708f946960a38f7ca3471e540d551a180fe034404e519f885e02728cec3f70bca14b28cdc04308694666007801700ed465e006801500ed46561eb844d0915) (ReplayFast.packedGroup 6 0xebc573485582ba054c6458389184512ee25d83270a2e411439286df0bea17dc2fd85f90d9618fc55f904b09be40c42b1885503a940c688a8a6e89770c9c28b87250dbe1b842fa85fb0bf21b2c55f911709760bc417784df06d2158c0e9885580ea0eda25dc5f70bea18fc822832709aa330c3928abf0cc6273c881854918462d6c42a84ba864f40c419782d3208a1c9417b8b81194631e455f83df02660c9c2d987d31032147a818c5f520622dca825d13d222d40c68228725209640c455f504b8a2e1b4c36f86e10bea1b2c87e82f5063244f427050459f8e103a818c5170dbe17d42fb86cb0c7e30f453789cf0382136c500855723be409e5ad814d15a1406606880769ffb450c6614ffb84361a4a58dc5f50bee01bc58d4fc78bee3f1c3178b7c9f8f17d45b94fa78da61b8414783149f1b17d42fd825b1eaf08740e94f41986e17f464f4f318dbe1b2c749c3f309bd3a1e0018b169b8f085c1cb482b8cb61994415869298d3034c14d4b818bea17dc31f4b6d87f6190a5b5d14518a12d9e1fb84a496c70fe430d4b39967217442e78f3096ab103c3a88b45a52a2dea59cce930b963a32591c6f924a23e9a57cc74b081d069e0d38abf957e08f20d3c23d0e9e069a575c74f081d2afe8298b82951719448fd4a679f823d5a52dc651234d28b62488474896712cc86f49fb8d4e1c2491a49f387da0fdc23949218b3a3f5a48fc0470096145247fc6d71f190b2638982c90dc923f6146808691f303b482d457d8096473a2bbc0d324dd14ce160905c881f15f447c8acb03de069e48f903116aa248447c8acb034e2be42998f54834f23e4565903116aa248448f824111f22b2c8188b551242247c29989c9084a23e4565903116aa07bc0d38577081e14e22bbc57713f6272404784250a9a105c2d98b23093a120469787fb1d1915f647c8acb20622d54490891f048115de20b88f9159610942bb90170afa2a544e4854d06c2406482592630d9e069c47e88ff03de3a1c77e91b521ca34ac0b98e0891ff23e456589c9202e299c77d835b16fe1a3439c48fd91f22b2c80c86d707060dfc9508b8091f73bec69481731c0d15f647c91df159515de8188b55084a15f42bb857b17022ce4591870b24910a2e3b0920f0515109611e842520890a0e34f828290c70dac8c8468184460ad2212c557084a2dfc4e48149080e2b2a212c42511f22b2a212c4ad10ba2e0429b85951646272421288fb10c61d7480b929914ce19fc57c44259242247c21286eb14ce0d7c183442590ba2e0429b8595123e10941c282cd1465109642e8b8113f61a0429b85951646164c59c89c906ba1094431875d0e5615443fc8af891f741848ef8a9491f305244e4485d90ba197c2cb8f4290bb165c7c448238b361d123f2c4031b8e3f1c22e4769a4d20e5a3a9d04b01611cf61f583cc8dff1a3435946c18dfe163c39e46718e061b0229dc721247e14ea2f8c5f10ce1186e2fb85f50c890c063e581f6847b26ec11e8149157d0a8e07081b085070dcc41481dd1e820a0a121c23318d108f615190270486296c15187af145a1d045458b6303ba42c40fe823d1eba27cc1808ec4873b089c19b43218442074a121c24316ba0a8c858823d1eba27cc1a084490dae0b0433090e714b60704754830186ae26ea121c2a30e821ebc7ae88ff11f60d0416090b10682112436786d7059e1964330824324263ff41ce802885470d8c5b582a320be2d9a151caeb10ba1f1442f88310fda0d7c52d823d1eba27cc47e88f9145a08b47fd8b6d11561f2c5458b630572077434f87d50e0a208c14183010c3608441ed875305460c843f2876895d70d7c52d836316d626ec7ae89f30cfe415457585490ff22d128f0d175013540f606f82b49ff70d8c95546c18d3a1b0211ec23d1ff62db211ec23d03d62a2c1bf903d145908f6330823d145a0dfc8488a8a9ff74aac81a8b6d1ff60e145164ffba06a2db41b191e107062a2a33fc5510cfe3fea634c6af18d12d9e5b6874b16cd4aae8268b6aa1b30db47e5464f8d3a0eec2f9864f1e8a3efc3fe90d9105d4aa637c8037006a0bc294dcf850c564a6c3124f3b8df23cec32d90caa54f0d7c1a252a58fda3ee2951ca1506ee28627cacf9509e94a863c88a32a53f1b243c848118e06204294ec5831f651ed634d80a7155212143da529b87de088432452998ab23d5294bc38314ed4a563178b709cbb35647e488511cba1aec71c52938d5a11ca948c473251f0fb41e6528d8e261442945c599230d3e262568f88a5130fe47f5528790021172939c3f30072011406a880ca4d7007403581069b8f12a42bf8dc6a4ab49ac138481b8afe206a913c0e912ed484637092548d43059c913410f80ba043a212c6ff0d410d9e1b384249c170aac9394dd780da1922681ce0b1d2a375c0ba8d02a19b165c2ad92870e624844364865f21994a1e2cb86510cae433436a8534a50b1c243c847dd8cde1f72941c7451e861b243288732927308c449c52438e12490a940c5971f611cd603992808de71bcc39a52418d0a4902940c06b09411ed622d866f0f6907a60f4828aa4ff42dc08a527d866a3e1a414c2bd105149ee118833ca4f30e741db50ed8dea43b2082c6f909b6137c1d78104a4ef137c2718529076d49d632f8442a0db1c7483649d787e6138a082c10500ed258e4b189d7069a)) (q (ReplayFast.packedGroup 6 0x1a4c0cf80cf018631641478bb8854f0f4c153419f833e473c1858bf7024208643498277256a00b43b587bb2576078462c419f84321a4c8e78c8d06162fdc0cf8c59051e4ae20cfc5f50bee084431f8ca2801303e432d86df0cca1b2c3c68009239e086418592bb05ee1a4c5fb8c8d0eb20a6c0cf818519423054069918b09c50a9e2fa85f7054d0026646800903222fda004c00919190a9e7f59158801300240f28385064d079636981e38cb61d0a004cc450f72079462c82030012326c0f0c0cf0d760a9a004cc450cb604e40f186d30bea17dc3a183270e7632840049289194500268fd87a30fde17e45308c990c26078400491b307810796369865b03ca0dde3a1832683cb31143d187950cca1b842fb85f90e7632841c68387182a31f41a2812902d24acc1bb914514c2079465143779936033489441e59932184c0f283771591078e62286d30cb62ddc64681e3248d2d8e6508c8d0da6196c90841e3991a0bdc3d185f50bee078c02a8129025a305464e91c72312326400e8b6319460fec7f54b63a392184c5dc81e501a642aa0f1cc8d05ee1e8c01685f50bf64abc9598b63194647ec95b81e3036630bc87e821f03a60b8c80b8c7d21722ee406080bd257942e62fb85f906762b243098c9908de141c1e841e3a172078c0ef8bb90c2609dc05b846f19312d8e9578c8d0272011c17b80410f46089c5b18c2f036642e40ef8bb904ee09e40588c59001a01fc8cb8b9907a64aac3b34b63844e17d42fd803700ee2d8c1e98c9b0ece032406792bd9732268462c52b38bea17ec02882010406081c6178c5919463e344d0914525662e62957c5f50bee01bc95e8207255d4af605d806f008217d42fb876723f64aba5bbc6d30dc20c723acc12101d2043427386d30dc21b642fb86cb00e6051c3ac8c9d16ee326295dc2230bee17ec0fc869306160a3c6468bf72573066c5dc52b78082081c3b352b5808200fc622830b17ed4ace63e81730f2a44a4958c38d18294abe7f58ca2a253069489481aaa5334a6418f81db0da61b845c08315194617d42fb8a93255b2b9c54852ab819202f464d8bb9008a3d928fdc3d323f60f6c950cb3f19314a6617c8c8c85df1b843658f8d05de287a94ac267218149be03f90e8a4c701fc04d5247994248463a4873b064d450e32d866505363fea822c0bf01962eca5aec40f0e9e2d725b8caf916e12b9e317840e958f491c50ec17b02fa2eaa193cb810bea450c9379263158e411457383270bee0dd41bf8a1d149a2b2490892990c5e2b32563c375158d498e33286e1068d484632d86650bee3dc450f8296a08b2e0457391430bee17ec193921103fa49bc8229294a4232b9c193865b0cca1b842fb86cb24220a5c7b882f1064e196c8a18665052e3f8c9378ae7208a31e417d9262a4232b9c193865b0cca4954155829f24220e2c86090451702308c4e7815517494a6663c911505f644f46024bf385fe2fca908c65b0cca1b84365921105da439414b529598f20be4628526f864e2a628a1c5f50bee41148a1526391f2301292ac5f70bf6085c0fc4b7d96fa3032923cbeb031e2eb28a1c63f192d44660b38b8c9fc717dc2fd821b03f127464e8835b069a2b4a4e8c9d1069e25f2621cbef180a184c5fc4bf598da310c17e8bf496fb44646044ae7864e473c5c085f7208a3144573924716f92b9e5c086cb208a0c9c8e78c510ca617dc3998abf15ce2df65be8a9903ba28ea573cb8119160c9c8e78fe322862b9c2b18a010cb6199432982ab24a92b9e5c08c8b19861ca45738a02a48f196c33292469fc7196c33286e11fc6491e1c38296a427484c652520fa41e305a91fc4471f3927ae4f583e707ca32ba4f5c9eb197948d61ed83d91979447e2fa85f9223d484e65b86131891483e6048613184547ee1f083e71939473e2fb85fb1f2546d664c85fd1861469e3ad8c22a2df194c31051458bea17dc9445143a2862b4c1ae897ca2870d4c1a889d0a273465c7ba510d87f6439a588c1551621439e112861aa1cb17d42fd8f56a1bf2e6420e8c9aa0c343741db505d972a31f420d8c80a0b72e2c6058249180d41560e982e304e1414e6038c0d05aa303a588c15b179916de2db8b10986f318461b82491741412e105820f184d3f1e620861318e1309621783b696eb32a42e38ca4967f17dc2fc85010799284661285fd188921562b183b68eb744e46034327881e3f1c59f8b81064e0b4c36986e10bea0c5c18a82f5227a4452193cb81167e1b4c370875b064e0dac4b388550716308c18b815322dd21562fd8327211217d43ad836b03ae30f44ee840f0cb6199463382a5049228445d290c105350c9e1938b828eb72dd419386650eb62b4c42a8c8aa06303b403f81f096eb194c9234b3f865e29bc2078fc70bee17d431f8b3f192e0e240bf8c22967f17dc2fa863f081e3f1c19790fd187a0c9c33286530d961d6c573873316ea07045014ae79916422456988558676325a25dc2d90fd10c9e1938725081e198c36f85f50bee18fc7e38abf197a273c25d8c230bc2176c66185350a922d6a25dcfc70bee17e42948521079a32b432d866316fa2cfc88183bb0ba6177c2398b28864f1c942fa85f7208a0c9c25d8331065e0ccc31f8abf139e17d42fc885500de06bc1db85632219215633186df10aa2fa426a8fe5198614e48cc85510a92) (ReplayFast.packedGroup 6 0x322440a8be7005a057c65f84c7086e27c465d80a1198a04b4844826704c215ac61d8c650b66082435c848c902b2c0c65a86d30dbe133c26a850b1976063c8c38b008b7f05740b28be709aa32fa212cb030bee111c7ce8009160603642fa85f90b7e1f5c1db80a107ea1094640815d02ca2f7c26a8cb0884b32dc039826115ca31742d986b708491f5e5818437196205940af8c8117be04f43eb8b81196d1f5e57285b3084a1adc1c58c5c8b7f17dc2238f9d007a030c2278a61086e32a40b2815f18fe2f742678ca70b7e0ebc65383e3027a03642fa85f7146a32b45828c710266147c40a864303fe08843eb802f18612c1611391992325298606c85f50bf20edc050809d00e60fcc00e8a6109aa041c654816506d231fa530c0d90dbe1b2c5304b038bea17e41f88c2495472be440148398bca2d8a004c009196a113c65545ff8a7a2c0c8b785fe89d713ac87c45ff8cca1b8458685ff06aa0d241a28aa289d720e427484eb17f120e665384ef17f917fe2fa85f7160a2c1c58686790dd21cac42f88390bfe18bc2124b778bea17e41f8911f076e3074217817517152d8e07091f095db175c2ed84de95cb03640d84a61a316137a4f8c6df0bea17e436583f520c11eee6118c19224a28d23d1ccc317fe13b4716478d827a0a8a3bfc0e1094900262288455194900060008bb90f461e745b185db0f7500063d1879d00022fdc0048ca10bb605ec60a40098efe0024329866313e210ec64f81630f191dfe0048c9f0a5e194c33189f108761b7c29c91a121be2602000c9f1193601140008bdb0f46002464f879d0b6600d4076877f03e2328403c807f1732437c0b180c901261dec4059195193227f61f68b3e93e31e8c3ce86d30cb617644f847a3833e00263ce80090f463052004c0090f3a2d8c2ea85d3193632741f180cd13fa1e742d9851e946b1ad421249fd8f3a16cc0008bdb006a204c3cb81ab02aa2e640bd817d17ee2ee4023903093e332843a483270e763232004c00100122f6a4d8c6d30dbe011c025851090d7011483147e982820fdc29647bb82fa30523cec1e5047a2bac193478581da07c229fc9f10f0a14fa3c5c5c702de260a3c2c5430a8e2bb229fc9f1137a14fc4c4477f81da46223acc13d03611cf6219879e8a9726c42a58980855315342a78ae4854f194c879419f8dbe1b2c26d410d8bee17e439e401981b2492a004c13109963272000c019021a002400087a302be327a086c10d1732036407c86df0d9606c40a284e0821b00240ad800081f7196c33285f70bf607e43498c690da61b840d88137062d00660049149000100260048c6f01f2083c1058c5905de30ba000c01919360024637812b00022fdc074819f17320a9c07d8785021a1e74067875918b2311488b9254854f002463785f50bf60b4c16c82d7185e31f413381d6833f00045fb80e9007e006464d800918de04ac07c802d0bea17ec064810d01f60b4c16c8c2f05de44b40eb8c591946456412286b905510436074803f19360024637812b005a17dc2fc877f0f0a1e2c3eb83d322b20f5c64c83cd09ce043417b82fd1fc63112000c01919361eec0008785033e0024637812b005a17d42fd87e918b221ac61780eb01f60b4c16b82f5225a075c63e8c451946091413392b717323b64153486b80021e14004918d18dd1fa60048c6f01f20bbc8c68c2e8f77002463780bb019e030c0648c5917722e6494c807f188a0a3c05840018032326c3ce8001019e030c3ac8c59177231143dcc217051e1a4a000c02d0032326c0cf800918de04ac00087d68f1b46845cc400180823114000800918de17d43c682f5185e0b64435478d81f21b842fb86cb05a60bc43f482f71ee1067e1e983e307ae4a8464e401981d60024637812b00320b4c07d87870ebe03e437086cb05e2067c2fb87e905ee3dc4622915b19190066075800918de04ac00c80fb0f0e1d7c0cf832c854f01f4063809080330024637819f025603e401686d30dbe1b8436c85f50bee17ec2fc86cb05b20b5c6178c7d006e0bbc0ea912d0032075c17a826718b201d46518245188a2e64063804122ce1ddc3b5919b23f6326489d8faa833f17d42fb81ff0426328c1fc864282e708448cd4009833e30540048ed902e62e640ad82a7071a3162153c0c70f72459a0cfc1731732002476c812922d21e343dc82a718f905ce0cf838d18b205cc4fe878d81d600243c0815d01f60b4c16d90fd185d05ce0a1817301ba00cc0048f73025a048464e8bf707ee3df474f8c45043e30bc1c48c7d048e45e2153c38718b1067e60a878d182a05cc8958181194105ce0048f73005a326c153819f188a1d640b98c59146a30540948c8d040601043b587bb04f2078251ac17318b2067c6228c8d04f2196c332829719361b8432986cb071231f41a287330d7628d450b835512a927f61c48c7c8f7317d42fd8245049227f4617417382e64ac23d1c5d716c505ce0b9878d97720624646417380123dcc0cf8c450eb21e040228173185e0e3460a81290f1a00cc03f81f101ce498c63e82db02d203ea3c6c19f188a00247b9875902e630bc5cc878d070e31f20b9c22300123b642fa85fb21fa074c4d082e3048a2e6463e817322cd1e3612691788eb3326c2fa85fb019e030c0648c5917722e6493189a124de31f4617824522f1067e1538c9b0432)))) (q (q (q (ReplayFast.packedGroup 6 0x111c33186530b72133c263881508822e0428d478da2262f222dccb810b72186e8898cb7197a16fe2e5823c8b7317dc2238f9d0da6198c329916f0b7201bc1fa9113179232dc656844d198a175c6618a2f016e11045d28791083a0c9c57c89888b73111c33185f50ca617dc2fc83b70ac6110431f851ba22628bc5e441df97922efc07dc6b5081d01ee00080fb00f6077c000851b0bee111c7ce85f50c7e444c65b844f1959146e000851b0dbe447c36584df0b4f0fc407084470b7d146e0008b03014600e428d804701da3c0228dc001099e17dc2238f9d0dbe1b4c28883f10cb6194c365851b09d6169c6018749064e2be44d245a781c2111c252451b8bba1e320efc5f7088e3e742fa85f9182e113c22a8c1918420fc488f8b03076e2e2c20b91d10eee1e0c40985a7099e306c1ec81df17d613b4093851a83bf1e945c580bd005600f40518a6111f2308c17b90e72286302c604827b0406077c05481b3181a0b9c60345a78da6196c33186df0d962f3426f8b330bb22fac27e85390b4d01ee07d800100f6186c60b85b9182e17dc7ce846118420684609461b800217d432985f70bf2186c1f8911f01c22c0c1db883d154a48b45c08990907b17d42fc83f1076e17dc7ce8491160119168898ba48c37028c000865b0cc617d42fb883d07ea186c7ce884f08f2166481b86448c37198c32d80a308ee000441e88af00020fd430d48af8146196c33282250436316c623829904f6253a41ec0a30cb6198c2fa85f7115e20f423b89918f7632b2457c0a30cb6198c4578477195a17d42fb87ba915f00e4369865b0cc61b7c37086d90bea17dc2fc86cb00963e741f4884f08f20edc891850721ba3eaa41ec65b0cc617dc7ce8479109e17d42fc83e9076e166432984d5107a2a9203dc0fb0146000432d86630bea17dc1dc8a3500f62e044578477196e1eee4c987bb132122be36f86cb223e03845868b050bea17e41f883b7082e47443b9877d14a61b4c32d88af070a0dda457cb07115e31b41c68c56915f133c58285f50bf20fc41db841723a21ddc05e802b077200e45b18e9f115d2d8e01e81ff01523242583cb050bea17e41f883b7082e47443b9877d14a609dc3bb87831db202f4015803d014617dc2fd827d04f62c1c5b581f7043208540ff8c79187a02a48c68cbd099e2fa2583c0e1223e0ee436f86cb07b608443b38b0701f22c3626f85e515492c1e5818039160e011c78080ed17b12c1e58384cf115f0fc489885f50bf20edc58180e1223e194c552922d0bba22ba583c5f70bf62f445e581f7043204945ea41218242489a582cb03032a2e5a580d11f01c22a9621281b081530f648fa407b8bea17dc2fc8c1907e2447c58183b71716105c015807b017a024c3bb87730efa02a413b8aa51ff6302413d8f3d18152a963c1803d18460f6c5308c1b099e2f345998beb154a303409582130ed52a965528aeb8616473a552cc090502304a530c3db0f4a00f436f86cb0a2e47dc26f8c0d05ce301c10691ff17d623e417b830b182647246044a358cc60ee432d80a308fe11dc07d899693e32be44cc48bd8b3606c2457c4eb1315205636f85f50bf21b2c74983b68f7718bc4ca45ff8e52303a096c5451319043e57c832681f7028c000865b0cc61b7c07d810f160630640968c1d0a7205940af8c0f179a16e423b8c17089e05240a58ac7154a0d7c89e45b98146196c33185f71f3a213c23c8507158d04b658184c709aa27c43dd410f97162c440b184d5183903ee000812d021e135407d448d95d608f207dc0010146043c27488150cc6447c32d847700721b4c36f86e10db217d42fc86cb0b7212342eb80fb1f5601841db87f90b4d1236000911f098e17fc0ad8b9f173a12345d145ff8002447c2638bdf17ce2f84246c44f091903ee05185ff021e20541c581370da61b8481b811b071203ec18a48158cc6447c32d84e908ee131c36986df0bea17e428585d70eda0edc0f291fc8bff17fc0ae815b172917fe5c3816117ad16e65cd815b17b913a688f80390cb6198c36f86e10bee012c7ce884f1e0211e426a850701ed123627485b90bfd043e05180390bee043c7ce848d00c20fd41f98f311e0203b440a87a38dbe1b4c2888ca90f4632e2246c10f0cc617d432985f9076e1104070848d0b7f1794252448d8dbe028c01c86cb09be123402f8f0101da16fc40ac163031e2e222dfc18f17fd123636f86cb09be194c33185f50bf20edc22080e1084a17dc0878f9d0a7200e474f848d00ee44c440a8ca919722ffc27685bf11be053445e4815809205940b18b9517122e6c5cf8b8f05ca13b45c98a2105fa22ba212c0390dbe17d42fc807300e201740358145102a0eda087c0a30cb6198c2fa85f9021e11dc1f880e1076e10940a28a34884b198c32d80a3021e11dc23e85dd0545043e33180390da617d432985f70bf2012c1f4884f1e020edc2208491092611840d88145021d04b605180010cb6198c2fa85f70bf20364581812d1f3a0fa44278479076e16648918437146a06c2096c12d000217d42fc84250bae10dc3b683b68b4f1d0c2d34a3580721b7c038805d102b0414246c6df0d960ebc26f813d2332041a212c4250cc62c0c32d80a308ee12322dfc6650dc24a9a246c6df0cc614e40a58b14825b00040cb86e10d961b4c36f853b160603646558cb50b7e) (ReplayFast.packedGroup 6 0x26da3bec5f50bee00f443b887b179218bc44045ef87ce17bc5e44773805617d43b5884b0eee091412491d11f0a2eba349c2110412083c61e82e718f117be000807b0bee253c1f38f9d08c2062c662429980f6032c1508b8100fa04c42fa85f900020fd41f883b7082e1bb461f914f043200ac14c8c5117620f9c91e429980f61bb41fa85f50bf200041f883b700fa2e0410c802b229e0a8461f80cb0262105c14c8bc9178a0f9c2e18b2e853300ac2fb91d104f61ddc3b9876b0efa253c91f8a528433199432d82a1053217d42fb8ba5170a2e3c13d895112a618bc4aa407d97021b7c365800107ea0fc426f85f50bf20edc20b86ed173e01ec06291ab1db217bc0158cbd00fa253c4e28c4b256e2e7c33286530bee45043c182e505ce09cc6418c35049a251a03ec3f50dda2e7c2f7894f197a329c021807b018a00ac2fa85f900020fc41db84170dbe1b2c26f803900921a4c5e180d70f72317c03e8211012620843bb913d04320412349c189192108660ff82190f06466a2f7c00100f617dc7ce878d08c22f0c0c58cba87eb1bb403d81a50cc6194c2208a6107ea32e45cf841d0bde1e2a1fac07b14c200042fa85f90ca61bb43318441076e0f4c897813107ea146440987970d2605648834693819a06aa1fac07b14c200042fa85f90ca61bb43318441076e0fa41fa83d300ea20542738693230e077a349c6530cc611043498213041a298c5528c7702de10744c34aa58bee17ec1738f3f186207e4276830b17d9298e5c682e717251a4e552912f0bea17ec531802b0d260b9c0ea8b9305a61d92552c04319522e6c0b7888494c704c4066912f1b2d298600085f50bf2194c376866308820edc1f483f507a6205403d912f195e2e7465b8ca5026200ac062804314c629844324a638426083463982e71865298627384ed230e2fea51ad113196d1bb636f86cb0dda137a4f8c15902a62f8a4c9ccb102d62f7a3d1c15902ae32123c2c0470f091bb60008b8100f600e42fd85f90f461bb4889804701da00a403f884182fa2f223d1c07b00022c0c5c081590f451bb6889832100f50b7e37682de8c370f8c24588410a3102ae03d80bf0bee00041f89131109e253c42a913716061a4c0558ba5173e2e845c48b9b171a170c276820d10c902ae0008b030d2601ec05f85f50bf20fc41db84170072196c2fd91d10eee1dac0ff8f3f0c360124014807701c602aa401c5f700020fc4898884f129e44dc2fa85f9076e105c36f86cb09be2c0c03d80390bf60b9c3498803008a035c0148f8700f207fc11188211323032c0628b9090432154410494fa46a329c1f38cac90ab04c40918bfc90431d9c76c809302f62e22401c693226e2f245e18bc5175e2e145d58bbb07ce04c42e1820d018a13b443247d780860104623478382621dee0978c748d2700bc0158b8c8c3707fc3498f3e8aab03348bf4425805a00bc5e7432182f63012114c6d30dc217dc2fd918083bf32f44108cac821f31045f98c6c815307f41144095808a00e433185f50ca617e41f984c7028e0edc80c844080f701ec000810f175a077c04a8c2316062e2c88f8c1d02c6444a04acb03171600ac2fa85f907e20edc20b911f183a035c02286df0bee1b2c8738c0b018e0c8404a8c1b09be17040b191670eee1dec3ef85550aa6303c2978c2108ce3e7460b8043084a301c10480a9181a15761138f86884b0ba4896409596060fc487383211716302c06385f50bf20edc20b84cf228a2f346068b77025602543bb878302020b4c89690fa864317d42fd82450642416a0efcb81183203ec611410f8002043c212880317021f5c30d86d30cb61b7c2fa85f903be034c42a89930eda06c423783b7026e157428887430b55215630d81df0da6196c33186df129e142c239876d1321200e000810f084a1f5c30d865b0002215436985d70e920c9c8b786630dbe17d42fc8f890ac60edc1f4850b100521562fa85f907ea2152401c4730b711f5e3eb8b8103bd1f5e069880323422e0403f90c101620aac3eb840f10731ad487f48038ca6198c2fa85f908820edc1fa87a302c62e7407d8ba48f4732c407d8cc2884b000430d86d30cb6198c2fa85f907e2447c07083b71f0210940d884910bba2e047c48802821f0004087861b9072186a3c6c4631f39186e1f98f81098e133c40a865b0cc6194c2fb84410a36176c2908f89109e11cc51786d30cb61d241938aa3178d146e06c91f0821f2e04000851b0f1a1e8c30d916f132e27342ce810e934b17dc89f8a629327034c36985f50bf202dc3b683b70ff21e442d647a383be196c28d86d30cc61d2419387a3129e11cc57c8b270ca61b2c399838b132a444c87f49918da6196c3a483270bea17e41db8f811fb216e24a7c0d30da61b7c2fb884f0a1e22be09b81b08f471b4c32d8749064e198c2fa85f90bce1e8c239883d87d221523d1d16f0a3627c23c6c0010da6196c36f85f50ca617e41f8911f16060edc7c0878d245a17747d888028f1b00041f880e10da61b7c252878d08ce118c28585f70002213c1f886df0d96447c26f8f810bea17e41db8fd9230e1e8c2758b2d047a150459e45a7881e1d2c59e451b8bea17e4223851b07e203841db8f810b4e2e043fc84a5088e1b4c32d85dd10072cc43a487a5864e16e62fa85f716e22be44018cc515ce2dea2d3c5a70a37)) (q (ReplayFast.packedGroup 6 0x415487e405580fa016402a805103fe01e40008005223e01ec2fa85fb22a22fa405590fd03a60b4c1718245191605a402b8b251749015e03e8be900f6001403c80590002447c8a880ab21fa0b8c64581690bea17ec2fc843713420edc61f83e9239e015c18581de815701ec79f91cf06160c82048ccbd041a30d202cc001000a135402c8be100f645dc03c809105320004002911f195e03344f5808a8123024403d8001000a447c02c8caf019a01e418f89eb0bea17dc2fc8f9d07d2111c1db84d50ac6105c21b917717c2122c5cf83f502ce201443a876a81230004002911f224201ea02cc001000a447c03d81a5224a01e40008005223e27ac055807b00b2105c0488219053204c418f83f51b2d08660028001223e27ac03c80ab00b2105c26a8091053201ec09891a10116044e0be8ba68123000488f807b0aaa46848aa40598002001488f807b02260014000911f13d601e404880ab04320a6403d8131063e146428f83f500b21d9c76c849a80b30a6403d8131063e0fd402c880b09d1147e000911f09aa10dc5ef8bdd089e46845d34519800a000488f89eb00f202ac14c807b026200b46cb44e98002447c8dc8b9c893705548d543f5805a00bc0158a63170d0a663eb8aeb226d086603d813104320a6424588051026147a14cc07b0262000488f8ca50086022c26a8bde8433000488f807b022702ec2aa915500fe46da055c001000a447c03d85f50bee17e47ce83e9109e111c1db84e709aa105c21b85630156455408940ab800a00042fa85f907d20edc21b84d5223e01ec2dd85cd229602ac5ce41138262146430d8819173a2f7c015816710ea0162048c07b02620004002911f0bea17dc2fc8cb722a203340488f9d07d2213c22383b709ce105c30d4091995a010c03d8001000a447c65b80cd026227ac26a8be9011700b414c40798002001488f89eb00f617d42fc87830122022c03c8cb7174a033426a843717d20edc01683e9022632b203cc001000a0244045807b0f06447c4f585f50bf2135403c8c7317262f540668437005a0edc1f48c710227010c14c40798002001488f80790122022c03d878313d60864002800109aa447c03d8113195e2f840668299a3621d9a089c0050002135488f807b034a044c2e6914b173a10dc8d091470aaa03ac4bb4113800a000426a911f00f6044c11e80cd0aaa158c8d08b9c80f317d42fb8078843317d42fb890f15ce2462089c07b0ece01643c0881923e61fd45f0409182260844109820d18a60244614411398f2083c1058c67187a024626a82ee8117022c03d80c50002001488f89eb0122044c26a90eb17d1044e03d800102ce13545f44091811601ec3c18001000a447c4f58091022613545f0411380f6031401580010bea17e411e883d09aa365c0218bdc812301ec0b39112811701ec3c18001000a447c4f585f70b76454403e914b011631d41098091194e213c28390a917f90246109807b02ce031401585f50bf6010c8cd87670eee1e0458b8101231a000c1698c3523aa0242045c07b0002001488f915100fa452c3c189eb0b9a31cc109808a815701ec00085f7109e141c8548bfa811701ec0b38001000a447c2dd80c5011617dc0558ca51f3a11bc27440ab81d6470a03ec00109aa0016002807b02aa0014376807b02b22e8203cc91515ce242a002cb81000a01f42fa85f900020fd41f883b70dda01ec2fb85fb022601b407180d7015607e403c82188227001403d807d026217d42fc800107ea0fc41db84170dda17dc2fd811313220a640fc81ff0c8a126c898884f129e44dc410449b8d96001414c85f70bf607e403886df09be03b408a429982261bb43228079987e01ec3768991000a01f409885f50bf200041fa83f1076e105c36f86cb09be17dc01580788227001403e86ed0bea17dc92a8299008e012c4d8887d10f221c462181df09da18c40898b9a8533001492a800107ea0fc42fa85f9076e1bb401c884b0c8a044e002925500f601f409885f50bf200041fa83f1076e105c36f86cb09be17dc01580c500f323e4898884f129e1f5c3b9400580fa1b7c365800107ea0fc426f85f50bf20edc376807b00721b4c3708b81053201e40558645018a001408982171f0e01dc09a83168227444c63340ab8bea17dc071849b18ce31842e189b6800b000401c83f507e217d42fc83b7170221ec03c807b00fa04c437685f70c8a00ac055878d0efa00142f78edc815701ec37683f50bea17e400083f1076e01f45c0803900f21914015887b0262253c3eb88770ed61ddc002407997021b7c36583f509be011c00b805d1442200c17380aa800b2e0417b807b00fa04c42fa85f900020fd41f883b7082e1bb401c85f70c8a0014049884f00f244c408981f090f71b7c36584df0bea17ec0ff8f3f187e0b9c0ea9117008e038c08240058056024c8e8800517922ec47d78bba90971b7c2fa85fb109521de5c0807b00fa04c42fa85f900020fd41f883b7082e1b7c37680390bf6011406b8645018a2084425c1ff1e7e04140ea4299970217dc00083f505321e344a786df0d960fc426f869300f6032c03e81310bea17e41db84170dda1914442882180561dce3b5877723550a6636f86cb00020fd41f884df17021a4c03d80cb00fa04c42fa85f9076e105c37682990efa19142f787728f1717d432985f7245a) (ReplayFast.packedGroup 6 0xe6c276920f0fce0f02080c001074a1b7c36580fd8bc6136a062c08b0192000c60c8bfb01ce175c06240e780020e940cf40cb811602f406485f70bf204341e88bfb177e11bc062c193196902fe1f68521079902ce2eb84da81570fac8984095a2fa0002049c13d2315022e0458b88812304f48e6408b83222e5a001c003018a05fc5cb4003819a000c0bf8c8e80f7014405d82ff0ee1000e05f800302fe2eda03cc04924aa203488b405788c6002a02ac6df09c5013600083a5236a184c508400b8bee17e458c400380fe002c41f8002801717ec00185f51342001403f8045006607c4073844708ce118c0c086e10d961b4c36f853b00061ee40268001006219942fa85f7189e30ec6558cc503660e6c2fe8613077e2d2c3f7800b068e0544562400587f2439a001c0cb132241140668c5d22560604632400180f2000400284c700f6133c40a841700ae02ac0008b03000601ec00284c700aa01e6048800280ab1744658400380f6015c094802d0006000400284c7099e205420b805516062644885809300f202543ca879701162e440b98b9a812b01ec0008005099e131c02a8b032216000c4c88057025206aa049c07b0002001426784c700aa2c0c88580031322015c09480950126468c03d8001000a133c263910b0006264402b8129102a105c3c0808b02022e4c16982d9225a2e32049c07b0002001426784c700aa2c0c88580031322015c0948815082e024a04ac07b0002001426784c700aa2c0c88580031322015c0948815082e4514049cba52346022e76c87811d0e024a02ac00301fa2e0404a8055196e319c045820f18f1015604a800301660154109821118a502ce1f283db00f2329202ac05501fa015c875807a812b000c5c080fd0002001426384cf102a01ec02b8129005a105c2fb8113012a022c1f2823d222614840b5884f1ffa0a64430408b8166010c1eb808a812b000c00280010cb619942fb85fb03fe30fc04a829b03ed022e03d80570252022a059c001000a0fcc03d8cad22462cfc0594113800a2e0400084c7099e01ec4c98a3481fb000c03d80cd0196317203cc001000a17dc42780598a4208f202bc001000a133c03d817f17b1000e0008005098e133c40a83f30072198c32980570882038c873800317d201e45ee80590426081c5ea91a517a1016603d80030002001426780fd17aa04bc02b8b87018a00ac1f990e717d2016402a804307b62cba07ec07b00ae000400284cf00062e1c062802b07e6194c26388150cc611048738be901c6015420b803924e620345d380470076012c8e88bcb17ba1ddc09184348007000400283f3099e015c873807b0dc21b2c00180c5017e2e945c2927305de0bc45c98b8d05b22692001c055000601ec09480590ee901e602c8001000a194c26384cf102a198c02b84410bee3e74248823c800701640008005098e133c40a805700aa17dc07e800300f22e6c3c58f9c80f301ec0008005098e133c40a841700f103f6000800507e6131c267881500ae439c20b807b00f22e92059ccc5030e3012001c04300f604a401686530002001426384cf102a198c02b844101c6015420b83f300720f6c05981210ece25dc3c080030202024c1698b89143e011c5c6880d231a2e4a059c6530002001426384cf102a198c02b844101c60fcc01c8213041a081c0598b93234a2e3a059c001000a0fcc26384cf102a439c02a841700f64744853824521ca3cfc3dc8bae80b3015c0008005098e133c40a841700f6016404880ab80f22e82048c5c900f501e606287f50ef2126a02cc001000a131c267807b0b922f8a02bc001000a131c267807b160601e402b8be30b8e2f7a02bc07900020014263807b00ae01642e3807d82fa2f1202cc07b00022c0c03c80590009015e03d812900f2036c0008b0300aa001426383f3099e00e436f86e1008a01fc3dc81f101ce03dc09d8b3f00ee1f5c5ba81ff044a015c4bb83d707b632da02bc07b025201540008005008a00e403f81f101ce03f43c3875f24e617ec2fa89a11606033402b8c3305b231ca03cc5fb0bea26840008b0300aa001426384cf102a105c03d80390dbe1b8403c80cd0aaa32c45ef8c33008a01fc93987f503e231cc3c3878901ee0b643ef813b0aa614bc65a84fd06520bdc08d407980020014267807b00f2044c2fd85f51342000400284cf00f22f3c5818bdf084a131c40a841707e601ec01c86df0dc2011403f87b924e607c45e88bd501ee0104100812f167e2f741eb8f4a80f3036c0008b03000a0fcc26780390cb6198c36f86e100f2011403f927303e203dc09d8b3f016602c42398fa709fa046a03cc0db0bf617d44d08001160600141f9807b007201e4406807d02fa01ec0948001000a0fcc5da8bbf175e2eac1058b3f1776010c1eb808a80fb01ec0848a1c80f301ec0238a1c80b3131c2e48cb080af0004581807b00a203342aa8c730f720c8c62482f9191d01560008005098e133c4f8807a800b2e0403d85f50bf6016403e8005197a0244108820d18be2684055400580b207fc03c8001000a01ec32d86650bea194c2fb85fb00aa083402b8437034a07dc575818521fa074c4d082e320dd0616616818517d906962fa85fb187e268479f405780f601f402c8055041a01e40ff821100ae02ae889914d1f1a44645e740578cca17d432985fb184e))) (q (q (ReplayFast.packedGroup 6 0x13c21980bb013a007437086cb0dbe01440078001074a17d42fd84e1027a041c17689a107210146027800f017601442f1924a80a3014402a800e80af179426d405580020e9436f86650ca61b2c1c4838d04da0b9c2714051801e050c0278007017600041d286df0d963dd43cf8015003a10cc27184db020e0fdc93e404f809e0144029c05500010146027800f017600041d286df0d9613840a291c4809f003c003804f0ca6198c00083a50176014400e809d0876158c3ce4051827a1b842fa85fb0d960134083805113420e2c176404f801e001c027804d071a01468b28bb301863172027c2e7001e001c05d8665003a0e241c68836801f001c00180bb00020e9436986630dbe199437085f50ca617ec00780511832030c0678bad1816011403f87b9009a468486089a124c6302407b843b048a301c6078345009e132c60d805304463e1c0e28c2307de304c18e8c170a220cec17f84ed14e5014e607911720a62df451e835512b50146001800f000e02ec36f86e100f2005c00e80f71eea023404583f90aba000c003800f00f21b7c37080f7017600747ba872500f6302c0608bad011a301c00b808b012230240d9800100ae305c1cd809d082e014c0288b7d0ee21f8c1d4408b800600041d291a7011502461fc821b1f0e08a2046c01d22ba307413385fe8117000400180070e4a1b7c37080f700f6302c0608bad0cc600748ae8539183a02ec04e83a50bea194c045854f0a922d0440e8a2e8117307400083a50dbe17d436589ab09b614bc2a08c210bb226d203dc01d22ba307400083a50cca1b842fa85fb1342001404d91a7181e0d140b2810312bd01e603c800680ab0e943658054801f001c0078079809a2b1a005c4610015003e36f8663000e01e400e86e101ee457429c8003183a02ec7ba9089002e00041d286d30bea1b2c26d8103001e022c03d826705ce0bd4607831916fa05944b7407b8176001c04e84171eea000c029805100020e94603807b04c2302c0608bad00ae305c1cd83a90fc6469c8a2821b16fa30240d98770811717d44e18b510a8614bc5af85d9184101ee1fb80bb0066000c3328837181e001440681651846414c4b040798006001c36986650dc2306406180cf175a302c3dc90c124c630248448c0f068a304c18e82ff067629e2027c003180e1ee460481b305a6070c3cc807b1825013601985fb0bf221aa003c08b016601e400380c70006302c05d87590129001e001804d000e0bdc92a838d17d6302417f8c12800f013404580bd0006001c3dc838d1759001e026808d000a01e4055810d0006013c0298051000202441c68c1b1812483c60b839b09da0f043c787f3000e1e9a048c04d00060e345f5404d811a001403c80ab021a02cc00180bb222e495406280c9222e495400280ab021a02442fa85f715222a4c541804d03bd03262fb920f15250246177911701560434541809109d5031688b9255000a02ac08680cb018a439411e9161211217d42fb8b55180903162fa85f7018a3014621811316dd031606480c48197445c92a810e819300041d285f505fa311c6288a1109da2cd2055c6d30dbe02ac28840c598ea0bf4625408d8166022c06380bd0192000c60c8bfb177e31743dc8c49071a31cc88b82fd0ca61b2c1c581e50e660c9c8268a9680f3022c06380c9000601e460c8c5d071a03141f6808b019201e40638c5d017a2efc3dc8c4917f617d4639911705fa439c65b92ad0119031604580c900f2000c60c80c718ba0e34886808b018e032462e80bd177e1ee4909808d811603240638c5d017a2efc3dc8c4917f600041d286630ca610fc2fb8c73222e0bf453e808d12d501e605980bb07ee129400080790116031c05e8bb300ae316c1cd8bf100a6111c2338c6509de0ef43d087ef083e02343c08c611666132c5e94079818a0514059808b017a02ec00085f50ca617dc365800500f2015c5d58bc9071a445c5da925517620bf4065857d043a2ebc2fe8a8907161ccc5aa40cb800217d401b80cb116101e61c68079000a445c92a8c4301fa04045e48bbb0c262ec207ed2550dc217d401b8035255203f40268fc711420e2c8af40fd8dc24aa401a803718a2445463c82fd113d01e600283f70dc217d42fb8079071a445c07e8101006e00d448292a91166228c88a811380020e942fe8a1122120bf45f64101808a0fdc36986df1da6392c28a84671abd03f688b80010bea17dc5d58bc917622ed417e88b5151e22cc2fe8ed3043a2eba03cc0010bea17dc3dc8079179200dc48280cb8bfa2eba062c3f70116031c05e8003017600041d285f50bee2eb4605804500ae00143dc8c09241e03144068037234e2412062cbeb0bee303488b82fd152502ce04580c7017a000c00083a50cc6194c2fb80b30a4203142f2810d0bbe17645f58bad1816305c60e8c21000a1ee4277841f241e110c56d40c58192000c369865b1832176c65a8749064e1cec64740b3811603240018001074a1b4c36f86cb018a14442878599001602cc60c40c58116031c05e800300020e9436f86cb019603140898121020203f45f54121800217dc60d8bc318be17742f180050f7213ac65c89c5083e2b6a089c001074a1b4c32d86630ca6110c24885670bc617542ac8c0b0e9200143d241018b66031c05e8003009e014c0008101175a302c60b80050f72) (ReplayFast.packedGroup 6 0x1e7c04e826522e902ce037806d0c8d024e1899071062d01a61ee83e51e3d019e1ff869908ad0196067886480c709f413d8ecc807335fc6bb82791b3d00de11f80af011100d62448483154d00ce346826b04e206e40ea4011801a011c778400f930e1524571400d801e004400682bd118900360068093116d003e019800f063e0034049803901660404498889b116e0dcc20788a70f96245a019c0111189003e00888c5001a00dc01a82eb06d20d2400780390dd219e412880330202226c006809306e622da019c03310ad00e60ef800d0df200dc01c806700d22434009860c806714f4089401184320032007c00d0432003c0cf806511aa040444e88c90462018c45c803310521f6c3d58011112602f41278888817b067c00780111126040444e82a512450046008800c8067067c464800f006600dc1a4826b11260d44444406381260032007c19f001a00e4007810100c6019c15a400f8dee003a032c19f001a1be4100800f9246067c080889d001a003c15082a5112600461b4922e801f067c488806700d219240cf8101113a1a6c0598935001a00440338219012623240fa88b904620dcc857867b123500360ef810100ca003c05e800d1135003e01b80390c1a481c305400d80ca003403381df0f96103c4548069001e08a4448822b01822432007c00f11a100360b9806903be1f2c033800d0c8602f416e80a711b502f60ef87cb056e103a006c1df0f96103c007800d00c604040b980b500ce01a406080bd119622ec15a888d014e0de48ec42dd801a018c0808173016a368c00880670202077c3e581f7001a018c0b980b5115200d401b8d791ae2351c13c82db05b2360c6ca83871b150ade486862f122d09263858822817b00dc01c806700d21a2405e400f801e05cc46d400f801e040444d406583be019c03480138f96191a007c06511220adc031810100ce019415a806902e6105c25081df001a02d40098039045a403c1e5800f0616092416e82e31dc6115476f4249806600dc6658d6f049235f2185c68307fe22a40cf84830832248c48987150dd60d64225872a856f019415b81df1152067c24184811246223c47a86eb06b2166c2cb88e1103623b215bc56d014e0ada171c03704fa092475742dd8066343c13e8d24856f018c080806700ca0ad435283ff00d205cc20b84a1001a02d4454819f006a00cc01b80391b4e332c6b78d41056e35f422c842104920b6c16e87fd20d6224a032c6a507fe018c0348173082e12840068101016a22a40cf8035006600dc01c82e3014e2f046d38ccb1ade35045de82b708420b6c16c82dd1b1e3624032856d08b21ff43ae8f450e5608c41b088c880cb077c213806500ce0cda177c75104790b8e241848111ea067c49186a503be029c3e582e3122615b42cd859711c223b41dd85450fc90b8e031806902e6105c25081df001a040405a8033002600e480783cb001e106c667844d19910ade01980391b4e107c6654173816624c435681730b3a3d0a0b9c17310990a663a8840e85073c5c39942458bfa18ea0e2c2310505067e0ef9035033e07141224251820208c4117888a848b077c0cf903510e6053c436422b8202018c01b8067048a0a940e082b51d41077e059893083870774338400f801e369c6d4844d1b4902ce0e1822b01663d6c44740b3816609440ef890884a33ed446741df90fe067c14c81df11da053445282191185077e7da819f045a1a8c38b81c10c320d5c12884010f52077c7b1837b10490a6608088968457040444d81c3053208ac1b786f906d6024c10c90c51122494445b88c511a20adc1c0851311050a663a7810100c6019c15a836d0d1a436411e916d0ab608dc44181c5838a23ba115c2990456224214cc2a50166243445481c105323ed44684299806e00cc683808f110508ae1b6922e845300cc01b823706c2438210cc035006e1be41af8f58840300dc01c86870c1d077e0198037119a22fc1b18d08836712b42ab8538820306cc080819f232223bc1b18883038b053446241018202070e57c892a83671234080c1011261067e256803500721bc40cf41ab83823422080c1010f2205ce0328035007201a43648172833f157c27141859ba6056c67f4101806a00e43c88fd70d921b5408085d309c105ce36a870b0a5a13820a8c197031e38920a1cd6703263522090c5d30e91044e01a80390df24aa4087c6e309c5040601a803901fb1b2436a84e2819708ac70e40c9a4723752062ccdb02aa3732061c29f0f9607e2060c03700721a1c05ec6470c1502ce377924081270afc19792a8812316242c888d6811b035492b408b87d249e203dc06d00e244cc7ba4079842e0c4a028c4bf09a21b92027c2572025003e0078f23089e3c72007c45508a23c6a003cb81009e003c003805117f6030c5d590c12112301402bc5f50bee01565aa823c80a3013c001800f17d6001c05d8001074a1b4c36f86e10d96014421987fb211215ac29d91f101261382028c00f009e000c5f580bb00a9013e001800f17d600041d286df0d96015c0078b81180a03ec5fd400f80020e9436f86cb001e013c02880578bc6015a028c007009e01443cf84330176003c02ac001074a1b7c36591f109b5014600780bb23e2039c027800f000e02ec00083a50dbe1b2c219809d003a47c42708051027a0da40834051800e)) (q (ReplayFast.packedGroup 6 0x21ce17d82ff1cd1043e367810e8c6b18fc43986351cf12206386809283e303dc0f840278bf2009a43fc67d0f0a14b243ac03f10e90f36356847908ea10341e6487b830238e243ccdd109963a3243bc20b04263a8213ac20b05b209d243ac041007a352a439c20b0426399a438c049042e01da436c86b1c520b6c71e486b85ae0b647154869832a063c71a486585de28e23fac2130fe921867e187a685bb1d3c16e48578f221d143a18651040118e669281951995180e12f86028c6b18e431a8b6e8ebf01143af484d809201da425ccdf0d6a339a423ccfd0d6a341241ec83d02fa05ec69d483d9b6e063c69e483989c617bc8f68076906f1ad471d482b831e38da414c21d04460baa412cd130d6a343a0c4cd6103123a02411c183030e3602410cdd10d6a376240dc04501a201da40ace6f0d6a39d2409cded0d6a37a2408c21d044608fa406cd5d1c360674739480b87f614b2404c92f15f224ca072cdd11b86060c6a040ad815a039213ac12b04e9200e02583e900ed0f2631789f88743401c1e483a109c51ff60c581831cc91fd61f3916a819b1e0406647f38d7634ca3f7c23d05322a5a3d3c7a704791fae35d8e108fcf1c3415f83148a030fb4280813b0a591f961c682ed1342097400f91ae8aef0cd42bb47e38e42199c32a871d0ad6131c81f47df8e3e1c842d547d18ca6198c21f47b582c233fa101c7b50fa208441018ec28fa31ed475a82071dad1ed61028213041e3ae23d4c2d705b63a8a3d3c5b30e9e2afa3d2c74f04791e7676a8ef30d723bd23ccc2cf07951e5e062816d23051e562078489090a2b5a288c70f0a211e3e0ae816119a103167af80c48197032c0ca817f03223522065c0cb02fa05ec6a84151828605440bd81811ab1050e0a881428ec30b044bd46a5875a00a2092c1dd0b1a0eec09242838dae1b3c1b582828c9b0afc32686a506fa0dd44b846a5857e193434086d70f211a061bc83751299193615f82c10dae25a41bf838312ae1e444be45af81b61a02148c59d1f990a2e2fa86890cd9049605386a50ec20a2c3e3864d250d03fe42885af05221d0a074c12501d20b5c07f478d87e242823c5c6cf0dc6136a3c4c6630cb611da2aec01d01610fbe02583ef0ab9170e8c385c311f11e1e85b90da82a305f40a8478580e249923c1c7ed1551114622889428c2b1854327477d9d0a054c7034779837a07e23bbc10902f63daa3bac2bb057a29023b9c075094d1ace2af86b30cae46a23b8c023020d1dae15281c48ecf056c0aa8dce8ebf035403b475d8eba25d40a58ab28ebb05240a789a88e571cac69b815f19c91cae0ad81631c291c9602380490625125e24b849500ed1c5e32b8651008a012c23e46f78b0216144c546ed891212044ca46cd9372260c241898e8ceb0df433a4683849a17f44fb467d80de01d415a467b806a2a8455e4035806a2a7c2428a9a8cf31adc7714675951a0dd4561467187060e1450246459d62076415682968c870eec784409181222c3a2e8c6430b9e174478746439d06172c740463b94f60ae45264631870a281a30dcea91dd60b646fb46198586074a306c0b9016e007c03681f486cf1b9426d8365874a00020e0d03506ca29bc1b18f6906ce40d45b9860d05a640d41b181c121aa2bfc4e790b10102075c684460da06a2802305c073204117fe3a88a6a8bdf275c26f44bb81d612ea2e6c57d05da0b0c0fa45c382e644f20cfc53d0a7e2b7c20b819f0aa2147a2ddc5f3077619d21fcc35f07f115f615f82ec8aef0e4410e82ec8747085491841d1909e11da017c10700460742016c45d074500ae015802f006200b46f08cd3086e37722adcec71e09155606e84a08aa70fc4250454181b60ad2297c3bb0b1a36aa278c58f1ecd115e38183bb0d3a15fc20184a909e2115a28fc53f05522d1a006c00d1055146600687848a2b00345334241801a0902082c00d0209144e0068fc0859b003416644e9801a203225bc00d1ec912be00690bc8937003480a448d801a3f6a23fc00d108d11c6006886888c700347694461801a1f42183c00d060d07ce00681f288bb003425741f1801a07c222cc00d1ef500a6006802880ef003403b44519282251c1de894487034a8c1c0837b14ed113e38f9252889b1b7c36a86db0d9a41ea225c6af0d4e07da180d075060110d606a8576884b15ec3da442186fe2022097c145025d0fe61608b2287eb15fc3f243db8b263fc21e5c6e311fd0b7e33e82de863f19a418f40678906019a1dfc47f10710aa62a182a8859317ec16443bd8d3a2042127c0eb049d00de2088036811b0a3c04643a98e1a476a165c2cb096d0ca637c901e86471be486542ed8df20bb2179c6f905e50c7e32c8ff686331a5433d430d80621faa119c23311590c2e00683fb044a3b4a178c35d06b2259a171c4a909ea41a4400880e85bb1d2c48042b782fa355a143c751126d09f6328865708ed06260c4819b1c3d09ee36486cd0a210946238846b0cd9093e0ae917a847f1be4178422b82a64632114c4fd2085086609c80f5061a045408d8509216d08064288471213d05ce15f817283bf029c34d845d08b6193435d8286833f14fc8d489a882e71c4c846412f8eda14b2089c00f139a2d642a38afc801f003c2a88545135d040647888870a9224ba066c3dd0062033409787668183467c8ae84dc817b) (ReplayFast.packedGroup 6 0x23844128ff9107a44443bb8812907b236c74481911c4d1dde3ae81490eed20e60aa81591a712096065846b04c61a441b882e90755208644780ca9027204c0aa81591a5d204e7468163108d191601a892b0c8a176c40983fb122d204e8c388908c8b00d449588bf122619123f9c8250d6e1fca322c4d1117e050438f88b7025e1c341cb82e5066d147e154851e86471adc72f40ffa0ea220201ac71f01fe174c14e8323006a1acc39785a90d5a191423586d324311e5e3c780ca8d1b211c0ad8820806b03fc2e9829d0c8a0c8c1c5853d125624642b585a3016e417c83a828f20860e1c01a86cd110a1fba01ac03510f1191607f85d306460e2c45f838701964624821802301e61c3418083148977018402e852c8743174c3b6892e864703fc2e984c9117e0a74495812f122222443e590a481ff0e84029838b01fe167419186f11ff218843c78651019620fc01087430daa49da191c0ff0a5214ac2ce805307420c8c48d84ba8647011c82180f508e222ac191837089770e841c580ca81ff0e841c58053125622fc48c80ff0d661bc47fc85a90f1e1cc484386ad0cb21a3443f8791070e1bcc38480fd0c8a213c13e808d0c0a444425d4605819223bc35a86bc818741d435780c281ff0a741d0838b0c0a168c4478909074220f4821870d01fd18161d0860512320a741c580530e3e16a43cb86ad0a3e11ac15b925b208511ae23588fc8c0b098c43f869120be1e441c383710dae03f4302823e8f2f0aa406443a190261bc47fc87310ca224d41d0829d117e24dc36a893110710e86029892b0b3a14a41d0878f200647bc480854b02b244440bd87970d7638ea49bc8130de23c5c3984935925e0fcc499c0fd0e85204e029892b10261b2436a85ef125e1e3c48b88919122152a498c147072d24be2ed8e4a92570fdc2ec89238c1614b248bc7cb1fd20e5a487c7432432241632f91a8902724142ce85db0bb214a43c8890e8fd7204c35b87ea921f1f2c1cb8fe90a9605fc0be8891090e242c48b489191221adc46d4905853a245448291a9025e105404e88f112130bbc4e64905853a24543a187cb0cbe42940cf89008ebf088c3af49019212241247fc8f5120223fa477c90f11dd246e3af82ad10a124661309220922f152c0be890c92131aec484491587ee129a489c5f70bea2db41df4911a31204ec3c7919907f60efa07fc0ff0b521d0c065865f02764772487c15911d924366be86b71b5d242e35d8d7a92131ad477349059dc21adc79b490182fa05ec35d8d5291ff1aec0c448f591ea05f40bd8d4c91eb35740c78e1a91e3372447a86bb11e123d635d887891e30564477c15f1ba120f615b815f10791e5e0bd8e5e8d73204c35c87ea81931e5c06448ed9c1a054c74647778296122454e42b78eee0adc7b548738a9621cc0a986b71c210a060c88d9a80c71b3401ac149006900e6031803905023b6a1dfd0ff077e1adc62e48739bd2054c73748159c1a056c697454b9d2220520cfc2a9033d14fe0bd8e608977236c43984ba833f14fc2a5819e91c3424c18f8346896b1ab438f83cd010e02c432b802113e64a3c25a48db82fe05ec72b48d59d02064470f479b880a1e6a468cf07032e3652467c15702b2055468f47799ee21de411f48cd82a6055466b48cba00e0ed480148c99c02056c691418d831a18da43cc879118b054c0aa8cde90f333f40ad88789187194c331843a8d4b194c33184428c3318647c141f3898e413a016c1f30d4a00b230cc61905d5147e29f854b13510a061408eb685530aa428f85510a922b7a0f8c6e10dbe07c243dce2703263a62076c0ed24cd112e0db844a8f6705ec43d479782a60554671478f82761eca062c7970f1e031245fc075214522ee0a9815519cd22e65888b8b02aa054c5c348b7916e0142344c6890c0d22de17088a0916b213c07e48b382c23402458ccf102ce37121a7c95d137a0d3c4ba48ad939a25ec1a78964896b1ab425a92929153388c0c88e848c6b30740b28c0e80c7018c01c42738ca6199413944bb9bb218d473384bb1cf1095e12b82650cd9229e329866504e1046689e80ed1e7604623d9c71f022e410c38690b68d43054c6fc41778ca21eca0b4c169114e05dc66881791ba905a6350816d02d205c467146a1a45205ac0b78cda82ef05dc3508d00914f33e43508dcc90e73a244398e268d9b1b34376848512fd1af635e88a59bb2056c68243ed87da0f3a451c15b19f922860a08f9688831a3c22046bd82a6385c0b5816f19cd187e35e861f037a1b92042c01f010a440244fc6af1fcd20ae4158d7c912f08c418c44bd9c7a3bac17f8eba876f195c9194027897a009c1db479d8f3a065c6c447958f2a08f2016c02d00510cee5a288971e220cec781489ba37a46ea449c89b112637e416c8eaa913b04ac4bb489b91260b5c16a8dde912f2b245588aad08ae2ae2449cea51be60b6c77646338086010401e8d7480d318cc0348f2d07aa3c92448c17f1f49223e2d4918523511ff61fd864923de01c4444418d8ffa36d40c681871cad22360bd81811cc90f3623a83ed0799222e8d3905b13ed09ae000826b172231546338683184d18de6b486371c4d22261f68fbc8c6f066c744406987ae01a2319c6370c662dba442c8851dde393c17e8ec8910b221472082f91c65221617d82ff1d7d220e17d82ff1d81))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403c01a8747028500d60078fd70aea02f48c38034828f0fec85280b3028d050e1fd86070c7d03f61fb8afa81cb11c487440bd801e060c072800f201e067405e80fd08663f5c8b98221028503f605e80e5001e403c07e86bd02d60f32096c3fb10a503f6072819d01fa02f443d80db22a60284295852908e102f607280fd01b6003c80780bd025a10bc3ff412d801e03f40ce884b02a102f607280fd01b60674007871f03421ffc356812d0da602f20d0c00f201e212c43985eb214a050a05ec0bd0bd504b63ff86d3201e20347eb812c81fb067407280fd07e6003c47f816b9f9a28ba07ec0e5001e11a425087ff01fa128400787ff0da61ab423483f701ca06740b5900f0e3e42d40d044a188d20fdc00780e5033a05ac8078a2f094208840c34469801e03940ce900f0e3e17ac8528053216a061a217c46901fb10bc07e4469916a45c21f9c4330d790686421809c833b06841c6838b001e1d1436b8f83201e3d0c32f86511fae109c7b7919d0c3a4a0c0729173028a04bc2f084b5044210ec1f985ef08d208740ce8893110a28fa0cec6b511a222b435a88d102ca06722f7c88709df052446344b5828a14a411c41a1801e403c0d08221233a3f5c25a80e48343003c7eb919d01ca45cc06c809d025e1fec04185e121b23d840d08168896b45cc01a428b95820d3452e419d8d6a23440ae8e1682d70a7406e85ea81cb003c38f80e502d6410c90f870d01e61d2432d878f0cb62cec2648280831b0d8430e416b81ca05ac0078fd7201e088438f8fb51faa158c14e812f0c1202dc05887ff0d5a101401086d3010e4a3c218847282d7003c7eb900f01ca08847da8fd5031a05ac0ce82ef168a208a0cec5eb09223f220b5c18d01ca003c80782211faa05ac277418d81ca003c8ce904f1e85039600780e50307109c82140e5801e3f34072412d853a12d2072c12d051617bc43d8873001e212c80784c70a52214c0c686b5033a03940c18167110521ee007884b1fae403c852887f098e132484590ed0c130bbc5a2818c8bdf0a2c0968873001e212c7eb85eb10fe43642f5816b12110a2e096814501be4714007812d1e86197c3a286d50a6a0e341c586d71f0619448078fd7084e3dbc36492830c3a21cc42585ef10a60a2c4438463043a182488888ad11a10a2e14586b5110a205443d8a7e828f12842f5412d825a0cec09681470d7a2242441d00f1e8619447f084efa22206320c3c1870d6e06320a3c12d001e3f5c3a283970d921b540a385ef0a5a17ac7e480ca825b003c80783ed1fae46742ba812f0bc214a40969025201e18fc7fc864704363f5c3a284271e861b5432f853509de255c089803889df06844428a7f10f600e47958f351cb613bc509487b8aa2151c54341a18d76044c6bf8ee503423b6a096cfd70aea1fac3f9890102ea1d147a186c90daa194432f87310a6a4194096816890e70fdc8f2484b9fae214241ec5eb0a5247921e4c3c913ed208e446887a901b0fdc4914035907a00d448646bd87ee177c491419d9ac23a3c0ce8e1e8317372435b86bc830f20344118e771c7105ae681816b244a061c458416b9096062c0c3816b1a75212e663817519d120f635a86bb051238ec0ce8d828287050c0c486b511191e5e35a88ba899b05540a98cd888a323144518dd0830733bc0c18cca874307e483a81f686470c8c71b433b8f960fec4298916824b0dfc092400f88a20cec2e985d90bb6167400783a1145e20f21d0d187019508861fd86470442474a19dc4510b3a0e842e985d90bb6003c0298a2f067613343cb46058f9641d444f43a188a2174c2ec85db0b3a003c21e83a50002401c1f984cd076a232c3c791ef0c0a0e82204c4092075211e4668cf48d73152c43981530d7120f6267843c9057056406441f1808a42d403f81f088831a3c22084c7087d204e0ad815f02ba347a228c00f0ff23ed43e5925b208642947ea90a5025e11423afc467019511461778b4510790cee7388932851723240ae816110950a06328927483e7197c32880e101b207cc81f4189831205f40bd8d5282d305a41408d5282d306540c78e4e806b20ac35b818f1cbd003e01a800f0ba605a4145833b1bd615ac92d8f6920861ff43e583a1a22220f219dc28b001e174c2d486b312110a2e0b4800f0ba60a742658035018a468404e801d243e032a0b4c3a1001f00d438f85171f9624ac0b485970b3a176c295852905160e543af80472312461c8218471004603cc029908311561c343e58ee916760e4c81283ab12f64444228833b001e0d4c782433b93122664241833a8ebf0e4c3af80ca825b04b44c48483133104b640584830259202e4b9814f13010a2e0b485290a56176c2cb80351f96211c11c8113104108e68a98471244105a649580351f961c7c14e8239235220ec09786570cbe488c4848169102605044054239806a3f2c48480351f9604bc28f88bf053a24ac38f8821234202740508021003e08e4041823324b616a40fa86ad08ee0a2c94787fd215d211e01a83949073396c0c78dac906f372435d882591de23b2410c8cf116639fa3bbc6bb106d191673188831e3100d63bb85290bb6167401a91870c8a050448d80ca9027204c35a8839108e058c74b4777806a0504296876d200a2224405829d230e132c267864512561c7c48c890f0dae1b4c39f88211bd6) (ReplayFast.packedGroup 6 0x1640a1412d8a561b347598ef304ea383a05dc4c70de212ac291812d0176479a10dcfa30519080e1e280288303101422040b5881602d20a1c1810cba121456c40bd80c602f43d3871f0e16215a05ec063071602f427e80ca817b3fbc3d3408b80c60fdc8508fb500c60fdc43090f080c7050c03180bd077e022c2b48059093a3f0c193414380c61b4c32d87430f4d03ae02c8326817b022c03184c70d96194c2fb814280c7022c26384ab099203ac03191f1206e02cc843870f0f9602f20c0c4890cb905ce692815b1c050516434865481d7022c26384ab0992018c19d83970f4e2de481280bb8e1e02ea05ec7a701771c74397836d06d61b9487190090c1d024e7b683c080c7018c29282a3012501663a78058812712ac04584c900c6024c48a849d01ae218438e80bb0a0613f428090b70dca0f2c1848396817723d435b814502f602f2049c08b0ad2024c28184fd0e8a1e9a049c063011615a406588610add01a63a789ce80c708e404584cb0fd6024c28084fd0a06131c29284ab0992086c3f9818123e240dc05d80d30de60e2423a90b70dca3ea418782c702e60b2410186290c6646ec1d5806900c603ac0ad889d0f39024e0498181031e06448f880d3121605a210dc21b0473146c0c0421b81161fcc26585690fd6056c484418b841a084c10182f51d39051641186670c6d02f60a2817d0d6e02f20a2c8f50cce1eca05ec8230cce356a049c7770645022e04585f70bea024c31f83be8127022c15383f710c200041d2909d0d4a1272045c09307f6022c0a280bd0f4e1f2c05981b0817b3fe481b86488117024c05e818b01161e9c484870b050220da045c4ab07f63fe47da86f10e62192431f865104361c3c31582810116138a0c5c6f71ff21e9c7e1900f01662d9a05ec093047213e427d84ab07f602f41408837031624247fc8dd70af10a06268828100a1062e1fd88f112123fe41b186f10e6215c4324863f0ca2086c90240bd831602f211cc4fd0cce032a0c5c4d1099e08e4368870f05ba1a1c31f40bd89ee12842c387fd0c0d024e049851b0a46060406e909d0af22182049c0930a0213f428185250956148c05e8289096a0a8c0c542898b861344140c5eb0e3e1e9a05ec9091f6a1bc42bd85eb0c820e7c2b9828881270a0405e838923e240dc069809312121e9c25a871f0e160142049c9010de21cc4328865721de024c14486410d7e11e42db40938de21cc43288fb506c61c74255852309f613e402885710c46024a140c0bd0a4a0a8a05ec181056e110c2598775017a133c28f82810d7e1e9a221c4ab1ff23ed4378857b011613fc2f584e2856f199c22182b68ccf119c2b744438e8e13ec3ba84cf00a2199c3908443033d1dd60c589088e8f148c7da8ecf0195161e3cd85868af73ed4378849d0af624522c3d0870b0e18fa37bc63f210e357c2c3c21b0d8515ee39880d714b506062a58891030213f414445138a260c5a2b9c573131e161c4d445738ae615ec4c642dd899e22dc387814280a3014436782dc834340e40d046f38bc21f8a163c2c70f3118ee3ba863a80f30cc403c46bd8e063d22344c20f10ed19e609e8ae488970854225465d963a120c57746559af606446a6462797ca054c60f46098ea22b4a303c4f71eaa16b22f7c65d0c4512ce2cf84b3093917ae38e82a7116d15e67da836d0141110e32a866708850e7e3788ff90e62138c1cf8651011611ca2b8c71d0de23fe4379802709c515be06b8b668a7f198c32d8478876f1a3c1db84428a5714ac29f899b0ae2263229fc56f0af226ca295c9bf131e16144d442dd8dba1b8445b428785ba0a1c4814289851219e479c44b5896a240225fc6b124c247e225ac7eb02ea1fca250c6f521750cd619a8f351a6e106c7944381870212845688373153112861c08a3a88d32d142a88034885f402c3138f85217d107620e86f7131a162c4ce441d934e26cc2bf899a87e728bc8b991a12182101483643cd8bf217dc331865b25210cd619a8d2d083234c219ac41d083e3c8a161c2c3066a05940ab8dd4866b0574161c2c31b9a05646fe42c382be054c73f4239918622dc32a8667087508867ae9013068d07360ab8159190d068680d81fd05860bb20cec21d028d061e3fc849c81930324415816302be33420c1c41123ad05ae7c78316828f18640ec41419a86056c66640fd9eba404c22440bd817a060429f40bd9c46064c74a40a98292052c55c403595ee2bca007c035001e3f3201ac00f017a02a407e8035023328bc0654035815202f426584cf006a003c0a0919d023214a40c182388233050457240fd884e03b2054c0a9017a132c25f84cf001e00d40a08119028e03f441e4147815202f426584d1099e003c8078035025a212c0a38fd710fd051e876911b0c1102a605e84cf0996467421e8035097e003c807812d02820464425812f07163d0c8c8865f1ec2044c05486b5107102a66d981951e3100d601a800f201e08840548147145e05ac05e40a9828e02f48c384cb09a2133c007900f028246745728fd70a52060c06c809d0ff6007c00e91970d12041c19a863f0752073405441839ce23d0a0a3c0bd0996133c007803501fb0a047a14035801e02f4265900f006a467407e814702d7461c0c34035801e3f5c05e91870996403c01a81470bd60a7405b8186806b003c05e84d1099e)) (q (ReplayFast.packedGroup 6 0xeb4014402b8e3e42d443a853d086e42cc01583e10e7e486427384e3028a05a42e580648fe70e4400c83948fd7240420745c1829605242e08ab88fc719e43f1879710b11f8e33c913d0f521f8c12c87eb1fca008c8d691730195078e38581e3089d1fae33c83968fc719e41ca47a98f521e6c1cf47a9872a1e3c1b890c10f2e0e5c3ba879f0f52372441287df8d76103a3d4c5ad0b561c7439687a901951e3e1ca863986da0e7a244d025076a18fa12bc26501b61f7c911840904ad045e08b811b004603cc869402988ba00a486e86cf01ed0f2611e80350792122404786388a8f1e3c2a347d1881615ba288c3c70a211ece05585150789014627d80508f53141c3c482188f3b119418d43b783aa0eda3cdcfb50de2422c3fd47759f6a0dc23b8c6f10e3a41dc3298515066e088c1ca40339ed200ca289c7130a2506ae11e81110e9e06ac0a68654897b1e5444942878eea12f472182fd1d89018e14380628d43449411e43b5876a1bd4270428185022da42a48b42830b1a840c2476783f607f4038877089a31c7426884cb054e1d9a3ccc8bb11491e5e7da809e8f271c74844877381b61dca291c4ab0a451e3e0b0815d19b11dde0ae816119cd1dd625e82fb05f238ba3b9c04f24451d9e27d88a082eb34640ba8df6873b36f46f182ff1be10e3e09f839c81cb03941c746498c9233ca346c68d1a3d1b466fa816302be3362259c821119e059425943e59d0a055469443e382be373a1ebc3e307ae3cba1f0c3e50ece3ccc1f08f208d43054c0aa8ce08c93054c0aa8cd48c0f1b4435043e587c60f92191c6070c920c8a392c7251cf91dae4498357069a12244ef443f82ba381205ad245016a10fa1f2c3dd07ca3c9a3b3c3df07ce3c923a3cd1d02b637ea350c6a11cf51c960aa8d1c8e1f346c0aa8e7a8def1ea46ed82d51be11bce6fc815b1a351b460ab815d1ba1148e89e84cb0a1d14761f1851c847308e429146cd9bf60b6475646bf9bfe056c690468989ae1a22027c0db009e42ca346c15b1bf910a626f842909c106f63868313062e06f41804689827a3e5a33ad175018118ce0ad8e1287db0fb4319465d959e27fc2078a39152e1dac5bd46298c5a18a2311c5850e9a188a0d5c9ef169e06ac571432386aa0c8a32ac5b3073e070456842c985920d6c1aa8a068c0f19243038a4a8c930d5c1a6835b13cd188e3a78a6885e3188c178835b13b917fe1d984e08b17350c0a98d648b0b17fc53845818b1616142c08b088b172c4c2c58b2a813f027c93580a08c6f345c0ac816319ed18ce3c983d08c533f54307461587761852311ca7106ae280a307cb4516fd181e1a6835113b517ae36a84e08b8b09bc1b845c186b60d54521457b889608fa1b3c6d306cd1336266857a80a3441402845b7a2ae303a0b3cc2117ce059c5d145878ece33ec0a98cdc8af7372c0ad8cf68a97152c0aa87f288fb196c086847c8ae70d8c1cf4571a0f20e7a2b7cdf702b634622b4d077073d151e68a815b1bdd062e344818b1d4e082476b452b8d660e7a292c7eb02b61fca291cb430a8e2ba2108c34706e100e65a18a2b16d2152401c418b8422062a281c001074a1f42280cef7032239121b3c6cb0dc21b7c1b344a580e601ac25244b5896a235227fc4f91b3e063c72944f9832a06446ab43658d1e3fd41b2843e89ef412474181911c41138e2718e51031e3672271c191032a3552264c4c9098e06446ac41b983723d5a1a7c34f1d060d3c0ca8d6289930654263cda1031e395225ac17f02f6393a1a7c17f02fa3672145c34f05160d3c1aa835b148912ce0b18cf883970cbc0e5857c89430cbc92f857c86b319d4561838314e90d2e250834b06b22782250ca5d148a0d4c4ea434b93ea0d2c560431b81ba1e7c809831a890b1b4436e831688f31b5426d447392f2272c1a989488817258c4f18357148d02ee05d840a88872744526835514e111060378dd68817414454a40bb87062a52045c0bb01150fee37c90c8879704cc3fa43c58c1649a43b98336878319f4850439f8f4e41f219dc37d070629e2191c35d13a50c861a9894a85bb0df41c28a1a859325649368a1a858f2ce42e285c90b823a2a15bce0902b634aa146d0c1013e1e7c0418478805b026401642899c0e056c69442818a9e150c5ab42758f9603fc6e383128473150c2a68ae081770df405d41898002107c20c8b9c81af035c25241439b623982096c8a902f605fc72940eb80020f841ea8cac817b01140238ac681770e1450b408b959a0de451b406391ee249c3a6892480b30c846114027804e1b4c32d874301d5009e05e86f10e3a018c04584fb1f1622dc02c8027021d022e05e812d011601647da86f10956148c398839f0ca2195c2f584ff08e5016605e80631f6a24640968fc30716022c29e84cb0176016443c87970d19016602c89ce825b04b40a184fb09fa02f4031838b0e3a215c0654143825a13ec27b80bd0e3a018c0a186f100a2138c013c6f10a4a148c27c84fb09fa13dc38e838706d60d8c7fc87311f6a009c8f386510e4a0b241898623091a43da0a1c12d017a157c2d6412d828602f4292808b00c60e1c1c5836d06d63ed43208ff91fde3ddc48c812d227a041c00e8795107e0622096c0c90259050e7f7808b017a15a4265855f00c60e1c05d836d06d6131c7ef8f77025a24641c5853d10f2) (ReplayFast.packedGroup 6 0x1b2c33640338b5616b4132839f0e6e422c3c9846d04f500be010800d072600bc019803706da00e402a818509fa425c1144055847a172c2288fb5093a0f0430585a520ea046a01cc393006600840178587099a09d42078039030a0146013800e807308f42e78fad05f629dc0a68a84806f00cc3e58021005e03241c9800d06e215ac12d8f4f0c7e01543cc4033804200bc0648393001a16ac1cf836d0e5a00cc27e8185047a172c2288fb50f1a3e6a019c58700660c4c04680ca805f0e4c00680db04c200e2010c00d004200a606f8758804300341c9802100520dc438e802f006e02b4028800f081d02b689e875d058e1d7c7db4037a27a00bc1c9802906e21c74006872d0e5e00dc3c88fd10d5e0abc36985a908d6032a01bc71d227a1e1408384c301de078c90c86d30402032a017c39300520dc489e85ad0b561344017875d0ebe0b1a017c5ab0b5a44f41c9802906e2134438e800d0e5e00bc15786b10196119c350846a805f16ac89e839300520dc4268800d0cfa1e140838fb5004a005c00e8fbb0a2600cc2e8823c805300341c98021227a0acc15582b106da098c12a839f0e3e1f2c4408029010e0f9406582a910a2119c128818106cd00a689e856b09aa032c428846701690086130879706e1004e39281570f6900360148013001a00bc1c485870192211c45c80370e3e1f2c0568331212e1c4c83a8fc30e86062c1b6872d04323edc32887cb0192161c22886bb019602dc05c806f0042007c90b83a122c6192422282790cf60534513418b8cc2194442380c906e215ac13784ab0896122432487991faa09e435b8b55145502b601b871f00520034009802f071222e442380c90b0e021c3968219015a11447da83c4815b49a42c386bb152a02b40c581850b960dd455e418b917e46fa056cfc31fa2022e05b80ca810f021c3f782ef06ea2b3a043ca9506ea2b2a01bc029001a004c0178389019216b41cf872d073e1c7445c82190ebe211c3ef8450806702ec1ac874f0caa0dd454c402f801a004c01480c5249603849349097010e016c06280d301c240dc2d6839f00663da42208525006e1f42006c013005244f47f280250046005c00e84b101de00341c4802f00da49a484b8713023e0c742d6839f0e3a3ed437884d121861ecc056402f802600341c48fe501de12c4011813f227a00bc08f833700ea022c7da86f1078a078c29684b503a213da045c013227a3f9401180ef001a00bc08f87cb1f260e2400e808b06e1047e19890970e2602ce180831c81333e4c045c2430162032a017c013001a0e247f284b1003a005c012913d005216ac1cf871d1f6a1bc426887b3005e0e3c1f7928c805f152c207400d80263f940778017027e44f41ca90370eda0cdc84b8713063a0034017871d0d123f2a017cfe5004604fc19b80ef227a0c74180839e802700a408f802f00260e5c07080878f9602cc0434013802600a408f802f07220dc438e805b0b5a16ac1cb80e101a6021c059844116361aa436183c70d0a1bbc75884bf08ee103420884ab0a2a187c92740378a4a026404580bb006e0a6c25f823b0596080a017c11f00d601b40378013227a041c01184b101de0e441b886f1005e3de41d0839701c2034c0f180ff1c96062c0e3c1450d7605a20c5ca95044e2212017c11f00d6004c1c883711f6a041c258801d00460094036802f227a016c01485ad0b56134428880b3038e0e5c07080d30a2607e414a840f079208f41c08f110b963c5208fc0290316047c1cb90370eda0eb425387cb06c90ed62d4870b095649c47cd43ad80261dd41c8411f831600a42d685ab072e40dc3b688af23e2047c25384ab0a220d963238086844f138c0e8c5cb0eb9047e7da839e810f14942074065983605545cf401380520304032856b0552004c04380c91a2203843ef8814810f004c01480c100ca0aa42b5913d072e034c27f40138052030403282a90ad6047c0c580c9206e1db425380130fd5019608f80290d1e0194043806f00da0e5c07080d306ca1f2c0598fd503a2089c72584fb0e85021e032868f023e00a41cb90370eda47c40f287cb0c8e021c1b2877f0b4a426490c4365a456413c52c85a8810f47c43b690370d1e1c7c7ea8309044e07448c28365010d0c26216877f0b4a486412cc6c90bd507463e582270e861b2436a870b085213840e885a8844f1a3c330873f088a09bc90c84d3098206ec0f141bf88ba0ed2032c11f0052062c036806b08fe041c0328023096203bc2d4844f09ae136437a83b683171d641cb411f80520e7c060c36d006640dc1cc40998d621194292808a80cb1a3c249922b09aa4912016c56b034d00a63d4871f005243043f98371005a0e2403292690e1a1d0c32d80cb0de20862032c7f3005200e62bc8370805b00a43f983710f360e5a014cf5b0fc61fcc0148389005a15ac15491a10efa06542c5402d8fe600a41c4825904ce1f8c3d4871f00ca014c85a823301960864901871f00a642d406590ad008e1f2c39f86ad243200e41658507061206fc0164039a072032c09c84fd066e089c6af86b9058e00e2032c38908663d3c3d487e30f9618fc015c6b9081d00a63f9825904ce1f8c3d4871f072e40dc06c81e523e222bc0d890b50f96181407f81fb005215ac15484fe8053047c02e87cb01323d3c06090f5031600ac3b184dd037e))) (q (q (ReplayFast.packedGroup 6 0x22ac02887cb0e7a01bc1cb80751fd21ae40f7406f801a1c8c014839f06c222ac82f90b50132026a035c06f00b601ac04b80d924d20392028c051001a42541cf4051801a0e7c1b080290e4642d482f88ab00a2026c1c580998f0a0074045c11501950146006872300520d841cf88ab216a014433c80d923e21d8c1104051872e49a47ba801d1fda032a01bc7fb014248843b4402f805e0bec17c8ceb02aa3862017c08b05fa342c0aa8e6a805300bc89e800d006e00a409e8759020e0a8c06982cf068205a40a2834706c619ac35d81ef23520a0427f4037805e44f400680370e821ebc06584350ea500de017913d001a00dc065905f115602e4356846708de1d0c36b8347063e49a43aa402f813240dc006802f0e821ebc8148f5d207a0e42017c099206e1db40068363071600dc3e58647005e07bc028852523d21dfc2d18308805f0034455905f0eda00bc330865f02e61ab41a3921d209e15d4167819f203a13e4144402f8eda00bc3a14099801a0314064836303de0e7c2c3905f115621941bf87ee811738740aa8cec80ab1b84332800d068a0d8c01cc65b0da61d0c1cf40378ae60032017c70b0d921b5472584de803f1f2c35685a5080a11dc3a1884f04b1006635b840e80270c3463f400d801a1acc00f8037001a00bc0088019005212cc2658323073e168c3fc8013093a16fc387402f801a006415982ab0dfe007c3ac913d001a00bc1cf4037801a044400c801f071644f400682ab056618e4017c5a3011500867da8054803f00343908019004240dc1c580df115e00bc0f8803724423dd480982b5003e030c7a9839e806f003439080210032037c457802f03e247c41c5838d206e0aac01c85a30f9603fc0fd86ff006d00e600686ff073d00be010801901be47c4457838b071a40dc3b6800d0a8e00bc15a852b0b461f2c07f87910efe02b4364840f1ed23d4c399823d03b202d2017c01900420e2c06f91f10eda003401780390b461dfc0d5855f013100e6017800d0abe0e7a017c01900420e2c06f88af071a40dc86c839f0f9603fc0e88087051605d2010c00d0042031401785a30ff200e204cc1d1051500e6161818b0c0e052433d402f801a07e4010c00d00320084088402b9f6a2452010c3870e42098415582b104c60db445c8587073e080404385a10b461c343e580cb022e04ec25281850b7e114200cc03901820064015800d0ff244f47f28023027e008419b80ef016600bc1cf402b80720304006802b24d202643fc80a081330304015800d0f1e168486b80390b46046203ac07300ea0cda015c0dd02ee00e400685a3145e1c34060833306620e543e5874304ce09a432f80f5013200ac31f86f5050903d629c80f5019505de3c780dd83ca003204cc72101ba10cc0c5891508ca025433a4039818200e40bb913d1fca04fc01180ef013240dc05983368133003401c80c102ee3f94077801d00461acc89e87cb072a0dc40599269013102ce198870d016505de00680390b4603040c390370eda492c1c4877f24d21f2c38686470e8614940bb840b0ade080c3794187908e161c0c384510d76080e3fc86b30cf6021c1bc9075146507e67f9839e823f110c08f82c883cb1acc42c417582ea3bea060c397018200340f291af0ff6020c1c883710ac248ec7e941e587220db420781d105de052456041d18532052456740c1801a07e400681e50072168c1cb876d0efe168472590370e42030423f87cb03a21abc39f822701fe1a241014227826e045a0e8c76d01821dfc72587430e1a1fdc10187590ff2034c0e84203810e05320fcc111072107960068905001a00e42d183970eda1dfc2d087430daa1c3429c87f7082a49647aa81d18f2a05a20d5c7470b7e1bca0c5c433093902e605c926b016d06061ea83df194d055e861830e829b055c0a6417388ca1dfa0b1cd8d031e390a0abc5bf02e50536693815b1c0904e60af816319b5047e1bd82dd06b618c2088c6b306e101563788ff91ffd00e6295800c805f1bfc008402180da01c489a40118ff2027a006c00d00420e341c38223002203142598fe5027e00cc2618025002e00742d58771073d0046006802104460e1c1c680db005e1f2c01980391eea028400f8ee900223f1494f85ae802343040084039801a00841c3838d044600bc01987cb01b60aac12e826522e641dc008c2c30ad63d3c21b84330c7e032c09c8011066e425c27e850707f900ce89e8fe5027e008c077811f066d00be00680db00420e1c1c685ad005e3dd4050801d1fca0b0c21c839f0e3a3f1436587730d6216ba017c00d00420e1c132856880430034010802f206e1db41c580df115e47c4019854700721f2c07f8055056a1e4436480ad1ed23f143998f7723d2103c11e80b58222224c3b585cb0d9902b619180870add0156017800d01be22bc81b80390f9603fc019838b00423d6c04385c10add00e6019802f001a0e2c01c839f1ed23ed47bb90770356103a01cc00d005e0e2c2b84033801a00bc06f903700661c7c3e581e5216a00e47ba9013056a007c35783a1053d00e6017800d01be22bc81b80330f9603fc0f2871f216a47c41c582ab1ede00e43cd803680731ab42d28256806f1db43bf87ef09c605a42e5828b050d00ce017800d01be47c4457838b206e16b40198f752026028415a80830d620e7c38e8fc50d16) (ReplayFast.packedGroup 6 0x1fc1b4913d02a1010600485df0129002600484cb00820024027804c81132be4307408195f22bf2027c65b221a1b4c09085d30bc20c9c027911300cb331439d8c96809b0104369865b001204842e985e1064e2be4026804f82ce1cec7a3404d8bee17d431f83bf0aca272a020c0090996002432986cb00821ccc369865b02420c9c37085f50bf603044d082f3009a31ac0da404d80121b4c32d81210082030488680db0ba6178433184e90a4e27cc36986df0dc21b2c29d804f2226107466240418012132c33286e100823e3448c8261070e08fc2b38210808300245c083bf0cb61b4c09083270ba6178436f86e10d9614ec2908563079a16048d08c2102fa2f1a01fc09b1f05007e000803100062cba004c5650012007c04a913d0a321b4c33186650dc2022447c832f01821ee418a401f807e175c0048095008219943708345003e0304872838d05da0134028c3231159013632d86d30e920144193401f8cca010437083450da6196c3a485f50bee229c13982e7222e0aac31f801f0702325c35a8c8e801300fc37085f5009a002404a913d0fca030202cc5f501662dc2028cc890e7631ea004c03f0bae1b7c369850f0012016409e805080b3158c3fd405180020e942fa85f70bf218fc060847105560ff48b9853f07a1013601f804187160302004c6df0da6143c32d8749064e1b842fb85f901ee013429f83d109d60024585403f807e016404a88f9008244f406090e5005901062f6803f00b202dc04a88a704e60b9c032403f816e140c02c85b300020254060803f21ca01045c09113011632dc5d28c3d049a106c49f404181824394020805117020004040808b02da2e745d28b8d041a0912045c50300020e942fa85f720ba02cc645803515e100fe02080070116000401886d30cca1b8432985f70bf609cc1738f7f007e03145c080af2226031e6cb8cbc818b00fc0208007011600040188051170202bc6cb40198bee17d431f816d00322e92061caf9139902de02c80950bea17ec05b913d11f203044d0802c816f03045c085f50bf6268400083a50da6196c2fb8743064e2be45b8860f11b6469a02cc0c30bda0254060838700ca3e342d9805880cb198c332851911f2022406a8fa7251602da02cc5f70bea18fc037808b000200c4003911724aa00fc79f8d9700b20194889407585ce0b9403a40c38ac6030a060c5f50bee0302061c5f50bee2464060c63f077e103a05ac6650bea194c1378c3713ed02ce0008c2b0bfa322a057c0af0426081c62040af98f2081462840ad8bea17ec13382e903ad025e04b87b90fad020613980010bea020204fc0031816031c5c5409b80020e9432985fb043e419a04cc181000101ae035904b041230a2020c855008101be037877b1835025e021803d1775022e00083dd07be32ba043c7a30c69021665f8cb10b7a3072040cc07181e2e2c3418c2280a3014460d4075868e1712037c13302623032035d04b18a5015661d873b185900260048591178d010660d812717d500fe020803f17dd01465cf816d1905013e2db915702ba2f32019c1cd183e0594608402f9f2215f41898711169100b6197857c803f2a542fb85fb03fa02045fa4011802200341b580388023004438e802e8023003401683890022007c37c80330e16014402782e12119014609b927e809f1f2c7e8800d06be168438587430b4a0dac37c83b523e2009c0f980d901020a042b58288803f1c4c1fd85051f2100460168389071600341af836b002200cc3e5801f01a61db481b812f115e1d641d480510c8e013c2ba92590d5e0212027c7cb001a1de486080450b461ab490c8525009e1b5c14080af052e08fc3f5823b0ad606fc0e9401f805a00cc3e58389071600341af836b002240dc097860500aa007c09e82a309c616fc0b44055844e1c343fb401f803e16a481b8605025e1db43e5800d0752191c3bf804f0ff21fea027c5250102053200fc12f001a1be42d192190daa137c270856b085a007a016c02d001a0dac017c71f073d00b600686f9009e0b8401784c30dca132c016806b0b8600cc227873f081219b42188086805f003402782e5072e0dac00885c3073e0ea403a86370fde032c046802e805b00341b580550e3e1c840164055801a013c1b580550b8601bc2b584cb073e168c24e808789ee16fc25a406f8b8601bc154812c80df170c0d385a32352105441f80ca80ab0034037804f80220154860800d00661c7c04b80871232036c04d804f003a1abc15a878510220afc045409780661c7c00880552182021c04d801d019646241a785bf104a0c6c3ce909d0d5e19f2043c0330e3e015400890c1001a1be41cb821901950156006835f06d60152040d041152901561cf858700aa021c19782bf0af61f9a03dc50901d901ae03586690cb219848f0800d0df201ec10c839680f700440358075a182032a035c66b0cc219a432c806b0b8601d48f180ca80eb0034035806f85ca0e5a035c00d06be0dac019866100ab161c3a1870d010d014623380d6806700341b5839e805318cc69a401186d2003602a802900220d8c0064011802200a6014800d0e823d7407e806b010100461cf8051005200341b0806f0cf2027c008807b085610e43d6854100660e5a037c00d005201441b0873d0e4642d403780d9071622bc0e381ee80df0034014839f06c2)) (q (ReplayFast.packedGroup 6 0x1b4c32d85db0e920a9c00c83268007001400083a50bea17dc2fd8003003e017c024804b221e001c60e920f184623cc483875b03a6422448e854f10f9001e00f8887003e01248878001074a001400186d906ce12ec2738027005608f401886a5034a105c02380070016012c0b881a90022004a018c05b0096012400a80010bee234c04e854d083e2e3c5cd861310f900ae00f8047000e443c0258049000a00041d28c05195a048c01584170d4a0694186402b803e000c36c800506ce12ec2738027001615b4887805b002a000404e8ba5007a107c4374027a21e012c0758047000e012401d8005000200c45ff8c4d1952330c09182070736184c0498756803f001401c8b811846007c0439112803f00e45c08c23222600041d280391702308c01a800500561a94056875b0012230c00187e9004e20ec01f801f0bea150c5a6403f800608f201cc003003e172411e4035800a014a015c0050006007c000802b007200d45c5841f220a261a01ac003003e00ac01c85c9006900f60b8816f172a00445d140358006001488289ba805700ac00f8009000600d40c4823d130e00f460c8b8b0b6a05e46108011181d00f62e3816f173900d600286530d9620ec28f90890e72028414e80270472444a015c01f000600ac01a8c23000a440c0008039174a107c2e48982807300143cf883b2112147a01ac009000a014c001802b0fd2007c58d849f054e167c28f402b803e000c0158b81184500ae00280011702440c65b84190b8e260a00fc0090006001400083a5183a014c00f841711861a943f4802b02f62ffa015c4e7000a000427e89fd0a3232fc654807f0f4211545e2401f800a002460e8003003e00e401a802a80730fdc850402b800a007c0048b811986000c015803900da245201cc00500a617d432985fb0bf207540e9810305d212ba01ac005234201f2015c00500020e947a080b4803f00240028cb11702330c60e8003000217d42fb823d010a448c00f848108362e848d0802b0f121eea00fc005003e330a015c00500221e8a001c005054e2e040158009000600d400083a5000a194c40e865b0da617643a483270bee148401c8af90c5100e632d86d30e920c9c33186df000a14d45518cc4806b196c36985d90e920c9c33183f700021484040841f006a15548d0847c806b17d42fb8089174900ae32d800900061b4c2ec8749064e001465f873b1925000e00485f70bf202fc5c08039000a00041d288c30006308c60c8419003f17dc2fa803515e22b9c57a400380062e0401c800500020e9446180090bea17dc01e8521007e00ac0c48419123232dc00f8c80805700041d29159000a230c28b85b30da617dc04083271f3e003c56a802b15c22bd422b8adc807f001441d403d9702196c00083a522b200e400288c30b661b4c2fa85f7077e00ac65b860f15f20dda015c0010bea17dc20c802b15e22bd44028ae70fc211ec65640398da6196c00c837680571064247401f8e52183a00cc5f70bea18fc002808919850026073800580320024002805d00b606c200cc56500320014369865b0e86018a00cc009000a1b4c32d85d70e922022005c04b008e1b4c36f891f097613ac4724009817a0016004800500021b4c32d85f50ca617ec01c90890e920c9c5c0907303ae015403285fd16b9002600486530d961ccc01c400980160e2c0058f8d000a00445c08001074a17d42fb8009099608f44e091a70b9e444465e400980120064005800501c600ac04a4019800a00445c0800b0002444c00c8c23196e2e9489385030836260a00cc00124c63e34889838717d2308c65b8c3d179231e4115803d04160332005c0390032001432986cb17021ccc36986530022444c0058c23027a325c1c4907318f244f4602816b05f625b2005d11318ce1a4c01f84cb001632f404c8cad0262173c021801e807f444c1df9127137100e600280388033001432986cb003200fc3998011211217d432985f70bf618fc889838920e6075c88a8964807f006432986cb0e66006400280950022422489185f50ca617dc2fd863f222603ac5f48c67184632b4094804320e6075c61e8209003e449c33388408033002404a8041000a17d42fb863f003200fc28d88a6807f1b842fa85fb007e075a020c0090729006633286e10ca60bcc136800d2226319c6458c3d130a091c49d4009800a004448489c8800b002402685e30726002432986cb009a1ccc0208019000a196c36985d50e920c9c2ef813f0446125c59885570b7101360208009003217542ef85e30b660d247c6838700de013489e856506d20d7c89e813501c6196c3698749064e17dc8c38b31092a21c4246925d15f21972026c005000200c42fb80070156445c0869255012e13ac79f8b37246e271200cc0090082196c36985d50e920c9c2ef85e30b66000401883a50cca17d432985f70d9618fc026809f009e1ccc138839905ce09ac445805915f21a4c00c860f197a2e941ef813104962254597404f8aca177c32d86d30baa1d242fb85f50c7e0c9c027855909222cc42dc404f8bee17d431f85df0bc61754026865b0da61d24027806f013e0c9c2d98001006201d4174806b15f22dc457e860f125a0e9c06340758cb61b4c3a48327227a148c08684eb0b4d013e33286e10ca601d2026c6650ca61cf4026826d05ce0e62026c73d22ba) (ReplayFast.packedGroup 6 0x297a070d04311f24262065c363068641da008c0110c8101ce8c39043023a046c22684df09ba0094039902281871df40ac83e2816f1b3c364831681570cbc92e83130e26461a03bc249015d00d601a829e802b005403b409d802a0fe204cc0150615024600a824080c30054082405f802a12da02ec0150935016e00a8816809700542464047802a11c2022c01508c5008600a846080370054183401788ba005602e805b002a06c40654015819600542eb85db0036018400b80450b2e164c25688e911c6008407540458096005402285b101562022022c887002e005402d805d117a052c46f4017808e005c273804b002a011c2d88045206a0402023c0150036176c03085d7008d011600a85d70089011e2cb84ad00422022022c045008e13fa025c0150bae011402384ff002a16542ee8045009609f43108100802b005402e805b008a011c0d88150802b017c00a87170c42202202fc291002b00540228047099100560258047002a1434472858d11b9005e443814b0292230200ac09d1fb2027402e805b00960054022804702a206c404c80c30096005404e805b00ba011c0228151036202642f085e5016e02440a18017110e012c022814b02be351446b401780c2221c02e805b00be0274023804502a206c42f285e101c244e400b8107202e13ba070c43d099e1caa04ec88700ba016c0258015008a027446980ed036217942f0847501ea038405b80910e56133c19a40e181ea011402580ed00ba016c0d885e508ea030e4fd8fd720ca030c290800f01c103d6076805d00b606c42f0853681db0114023815081c3238c44c80e111b103ae3a588e681cf3c2c72a84ed1e2503962f986150edd038e3c1886681c3029c02580450a5d037678486b51e1902de29080b68197011402380ca81b7164457c8b2681b31a8c36040d781ae29240a4896481af036c506896501ae003411e80d901ba109c0c6900f1f9a3fbc51f89d914ca103c5288a5506fe0eec21240dd8c4608f206dc0d912ca035c11e800d0dfa188a06bc0d914da259438080d701b6417c50640d78a92035c52b40db85222944053824914aa1f2c53283bb0d3a0fd452b859720c903660e481c08137175c04d40d7895a035c866928114da154452740d7847a00342a68fd9149d02d60cc81931c8502ae05a80ab0d661edc01f40ab815602d605a80d5810e033611e8069081d02d606686b3016a08f4207874f204d02d600682830169033620381c1047a1d3c0f740c79c7e063c6c3401180223fca062c6c908f101de0d781ad00ed02fe38280be818723ac060c14f159102fe34f81dd0c2d02f600680868117022c2f440ad842e02b205bc0471f4102d625586f103c502ce9058d8c815f0ea4386909124ba0afc19791870af5025608e80f30129021e3e589c7016602dc11780b50e36103c4b68427212215b43568997010e268c2dd80ae810f421404340b7816e02d40598f5b0e3624f4213909120ea15b43568939128202f44a185a1029e251205ec5bb1f6a24fa05ac0b5017a255c3c886c92116252a05ec0b501660af41b9840f12960db4845836f1ed21b9c4b2911113821f5482b8601105a0b547a640b79eb6252205ac0b3016a255c1b9822f081e0a940e2831906923da44e040b5815e3f44059822f029e268c059871b1fae3f4405a80b7082e1e4436480bd135a157c2d183ed132a127437683750c8502f638d8fd70ada16ec4cb85a3135d02de2b689b9133e26a42dd85a3131d02d67eb856d1fa24334490899d135a16ec4c640b3a06a25ea057cfb5130d01ee188807a80af0cbc017404d80ae0132056d01b0b9900fe0a5803e8157159437887310cae1edc4bd81b3010d028651c8af91475027e90d897d02962aea04dc5d30115026651692011fb9025e3678314812b23e486b8f8281270df494b40638e0e018a045c565007902264bd8087829e26ba042ca8116420774511403d810e00f404285630baa3f5c7e487350492109c08d8150810f00f42ea8fcd010b021403e855716b1021657c807d0aae2d6a03ec14b00250006000815680eb000442b406f80021e1a036c0010b8501ae000820080cf000422f4065800242d201ec5630079018e2f986c70841014e029812480b32dec1dd8b3c80af0d541ae89e4809f0e14027405586be0ca2029c1dd00071b14001404f9472211454b404d959e0d444ff403d807a103a024c149156900f601e89cd0aae26bc00985ed0ada16742cd8987132e268c2418fb3103e200403390470776255c94289c6807b155c01e804382962d6201ec5ed0aae052c01e859b00831d2c5ad403d8bda155c2b6874b15c62cb45ad859d162a00f401fc149156d00f61ff874b16b619cc38a87cb0a662d4c52b87030cfe185442f403b8e06185201cc039134e160c4d940398b12163c4ce40358002035410d4031821633b2015ca3b06f22b42013caff09062ca200fc74b067500660a48ad08027030c4e7400b86d2072a004c2530371001e1c587e4800b15fc17140038e063e52000c005054e000c0048007000203848ce8b671f860e7a000c005000e000c0058053001200041d286630dbe230c28f8535025e19e42d0818901020c9a005c0051702330c00382a700ad001e0038003000a00041d288c30bca0022003c0070006001433186df0012176c29a82a70225001e0048003000a)))) (q (q (q (ReplayFast.packedGroup 6 0xadc2218af90b1e2cf200fc11f03321afa00bc02d01e9002647c91c12039000637c800707160e348c880010012007c47c8017006a026c2ed85dd201a40043c584db018a0bb42bb83410db6005401780750e8613fc7388112805f27342d8802f22e601ac237843d0c060ff2017c02f0e5213fa01ac01f002e0e341c58001001223e48c881ad006a14a402280470aee1d8401980b4806b007c00b838d0716000400488f90df2001c01c900d0f1603142f3857706821d1400a802d07d600d201cc01f002e155c2998088806b143401c80e7134500b64ab868106fe25a200fc38d0716000400486f9000e06b406f802d0156087442683a3036e14a4388805700da461c36d90010786026c2854017802e155c0644017803e0e341c58001001223e400380ad0df24034800878b09b6031417685770db6017400a867d046a097c12e8253002e00d41c080490aea019c03585e6809303d40c185b0806b01d43a1865f23ad00be1c08162803f0e341c58001001223e48c881ad0a5201142ed80470aee0b0402680b480131be47c186e3021e17842704001871646441698007035a16cc06f838d00b60024023901707a614a400090811f060bac36b82c50ec6097480e809b0e8a004c2a380b507021ddc21f82130ec9000606f81ad00b60e3400480470a520fc41f483af202e4164158838b2322001c15084d5098a179c000801f00261f2c005c957081e27044bd896d138e1a0444b40018df2002c055802f03ee000403d85ee803f0e34003838b015a23e401a8287003e2a5c9218af9153100d62078035110a1ad40b28644806b2a5c1aa8a76803f0a1c54b8a9314fe15442ad400981be06b402d838b05a6001c2d9838d0012133c01a801510e207fc2bb80ab058223e400f8049050e285453b83791df23bac77f83e70ec901261c591910099007e1c580150aee0b0436b86dd05a6193400a81ff035a037c438838d071646442d98013003e0a4412480750e8a1f2c23983cf0bba037406384e307b21d9201ac0070cf900ce19089cc803f0a1c4b6400987160e341758829028e0ecc00a4007806600240038012801306b402585290066007c37c82ab055a0e2c06f838d0e3e0a4435787911fae01dc3e586d5217e026c03084db1ee20ecc34880090069001e019838b003e48340038557004f012404f874b0151001e019838b003e4834155804d0716001c03f8efa800f0e2c0d6804b0a5200cc00f82ab055a037c1c6805f0106103c0138499075e001a013c619241a1be4089872109723d44806806d10064474250842f08d23bfc7818093004d020e02d863f0f160314355929b05d9017e29486f90766017c806811280ff00a40ca8d9080bf126434383b1087610f404191ae80670e2c8c8401f871646441c5807f019e44f400f809b0169007e15581ad019e041c078838b0f5e01fc06f82ad0066116402f805b01320e3426d80c50dea18fc355862b011a007a067c07f01be06b4019805b01320aac1c580cf04b21e42067c4dd0026026c0678199032e15bc8608d8c819f3bf435f81952182364a05ac0b51c8e064477e407f85560e2c03f403385560e2c019807f80a240bc032c013205a0bc43a580d706ae27fa019c1ad009614a41c5840f055606b402580df00ca1fec03f80cf00661bcc35a88c8806700cc00990990f21033e24a85530bc6137203fc40f227a041c00e807f0d6a140424a85dd0bc620fc29b811309fd01fe77f81911c91007e89e80f901ae103c3c8816b02c605a400f86b516e6280431d82de80cb0aac0d6804b0932158c1d7843d09ba44cc8d7403381363f5c0094007887a1e2c00340298052468403f90c1082e00cc94a826100ca45cc517871f0e42325461c8c6304ee111c10480d301e603448e5846f0b56176c65985b3019e0f5c24587bf03c1034639187210e3e034404f40f38052019464a80ff0c4d034e014806507e61c8c39080a90e3e027c51780d30b321d343ae40d38052019439187210e3e139404f40d18e763302019c0290066019464a8191180100ce01490c123421a3c068806522e6463c517866900660aac7058137052e08540d8881b075e2072024c14b009100a601480f31a5205540698e8481e703cc01480ff825a05fc60f806c81e700a4069c0d301e600fa069c0d30eb20b447d181b281e7034c09e8533020e0074167909301610326299803e80530324069810307121b44144819101fe04dc0d8802905ee0be408a87f7020200740798f99049202c492c82930b320d1c395873b013d00a606480d302060e2c68883890da20a240c880ff026e06c42d9820f021a00a4099832b0f9e1f4c3f887bd1032044440a85dd0209044641381e10a3a111c13b84e7090d043606480d30512064407f81370362176c082c1990e55040e346881302c2338a080cd0d02b6379a07fcdc502b633c202dc22500b503d6263819703263542034c8fb032a0502001c069132e03d400189cd1212165c2cd809b135e003c4d1929d103e07b44008423208e0e944ab80c50f21000e0348909132e1a642138fd7201e255c12489c712da268c0ee8125021616341dd800280d3021c03489cf23221e92034c0fd0aca08f4043806881fb265c1ff8699010e0d8c1b6836b1ff203de4bd894b01ae273c4e0871b045e17c43ed90c681eb120c4cb40ed9b7a0b546dc40eb8b0a) (ReplayFast.packedGroup 6 0x4403e40458022004c3d380470b260112023c0110f4e00440098ff1008b052c5ad403f8122026c16640258292004a011c8330cde00b2003c11b023a01c4012802303ea001a00fc3db0b2e007a01dc2c106be02549058d5080730fb472640358f4e3f5c00689088067029c72e402f880612a43398715077600ec40784f4805b029c34d845b03be1ad43d88fbf105d00ae0148d64804f28043a589fe80233ed4008802701a900460138011019600fa013c7b7004e1acc01f4027a322103c7e7856510c61edc378908b010e261c07e89cf1ea21a5c4d7840101ed007e007808a803b165c0064017845a02fa00acb2715f22ca2005c08115fd00264bd83531399001e31592090c49000e15e82310d3e07743ea87c9106a063c0f440018002037c457838b0002000c003800b002a0e3400440158fde02f4941400b800600040058001000e0e2c1cf8f6901be0e340d88759026e02dc18987331f8a423c17a808d0c1603340068a8b097a035a003c0010716037c1c680070eb24202003c0030002001c3f7400b80162a52003c0df00020e341c58759000d002e3d28a98801301e40de40079052001a001c0df00021d6400140079ed20dbc30c400380060e2c1c6800b00aa112485882371dd200e2001c0df000206c409b800305560ab4005838b071a001c7b48009002a0134019897a80130bdc1c5838d01ae01440228017050d001e0ce86190071000e0008003003a002c17b838d000e00243e58f6f1d7a07743e5801f05322dea00fc00116ca0bbc5b0400980020e7a003c01d00160bdc000838b071a0a84003801500120af493d87db0fda009c00f81db20363ee402286a30d3629aa00fc0df003d009e17b80df0f963dbc00fc8af050d002617b839f0f963dbc8158ac8800f002400382d701ad0026005800705ee00041c5838d015a0024175801f1c62081416b812b065a1f343c0824e803f0b5c09582fd003e3b44109832d0f9a1e04074401f81323b2c2df8885100e073c8f5401d803a0004001d0370de2000a00ec001003d002e000800b003a0e0c1bf81c1003f2194519401d803e002e00582f707160e340138375005638f43fb87af003900ae084819b050e0a3c6c2401587160bdc1c68009002a0a1a013c2ab055a0bdc000838b071a009c7c183290c321b5c3e0879106ea0d6401680ba804f002c003838301ae0b6c15582f707160e341ba80271ed2070400e87f71eee21b417f819b1d360a3c6b54027855600041c5839f205e0d2c14c8ace8017001c000838b071a002c01382d7005601548178383038203aa015c38d0716002c003802705ae00ac3c886d71f06035a015c38d0716002c003802705ae0aac15682f700020d6405d802b0c321f041ba802d8e9e1822015c38306ea2932013c00b05ee0e2c01387f70f5e0dd400e40278716002c17d838d050e0a3c0ca8d4e80170bec00382f707160e3401382d7001621ac80d8286804f0bdc000838d003e015433881c106fe283c50487511415007e1ba837f143100760008fd106b202ec3a78ad0800f001c005c00101be22ba003c2f7071a001c00a8017003a0e2c00580d7032203b200ec38b071a005401c8017a0360aac7584015842e00041c5838d015a0bac3bc82ab1f0a1f2c3e0839e801737bc6fb82fb1b7d001e1ce80071bca0bf46e0400785f60be46dd4003a11640f2000c02b002a14a40008003071606b408380ef0682009c42e87cb01be002c02d8007003a02c4078913d003e18fc37a84db013600fc00b4027871646440008003035a041c0778341000e007c89e80df003a02c4016400b8002000c1c581ad020e03bc1a080df000e0074058801f0056008c89e80152322009c005802d8702058c0178012804f1bd41d991bb0755002e3e581ad0002000c083838b01de0d0442e8007003e0a8401f800a800700ac00a802d004e0ebc01a829110ba103c01f8003101500d60158015004e0fc401a802d0716464400f8001000e004c1c0802f1dee03ec77f4027805a00ac00a852909ba026c12c8745071646440134035805a00ac00a8529071646440d680df00b6137404d82590e8a009e0138012805b3d74003903d00570e2c8c8801f0002001c0d680df071a0ac410e8217006a00ac02e802c806b44f4083801d01de02c41a08051050e285453b837902c500b61c68217043a0ac41c59191003e0004003802b005a00d42ed85210fee019405a403587160e340038001003e4644158821d042e00ac01680350ec60d0201ac38d0716001c000801f23220ac410e82170056026c01a801305e202841c28038806b02d41a082cf203900b630e903315d900ae028802b04921fdc14380d7142a29dc1bc804480570e0401c401f8002001c1c5838d006a00b48c88047003e00ac01cc04501ad009e7f88026803f011c0008007071a087400f80150a52012401c83150dc617fc0dd404987460bd40db83b30c7a226a023c001000e06b41c6913d020e01e405b8485062603c486140458dee186a016c007035a0e3438f82490e1a00b410b8079007201ba016c70d005900e63648096805700ac050403587161d02015c385005500be2218af901ae0d34567402d84921f2c08b81bc803f0004003838b01be0e3436487130e221c341d1831321b61d04011855d1dd2423c12e801f0136004c03481650271007e009801f0ade)) (q (ReplayFast.packedGroup 5 0x56005801100122b3c00a8b270522005c51c90110069005e0088015164e002c0048acf1f9a168c5ac87190d5a0cfc4ff867721222a5c3e58b7b06fe0a941168453002e1004316860f1faa2bf200ac4e700220024567800b003200844e6801d0b1a005454b401d884e02bc00e40158022006451c837f002900860088a390f962dec5ac88ab0d7a077454b40198022002c004905f159d0056005801100122b3c3e584e700b22dec0098a390046070a009d05f001500260108011125224b4005833900320b4c0128b7b002a28e47eb8fd10f2241d42b68b3d0df62a5c15e80130216053c5ac85970b4608f459380590346028c052823313fe08bc013833d06a20022013c7db0fb220c43e284a3105e0c0c1e584f2802b004400a8b3d004a2dec0108019001602bc0098a9700070af400140258f96002a010c00b00221a5434d8b7b250a28e200cc00b0022006454b8021084d0066008800b003228e47eb8021829e2d642cb800d801a273200dc0e10071006600880d70016004c15d8015167a1c1c085800316f6403c38486a70032076c31583b90036053c5ac401ba492165c593823d014e068a00cc10b0e0e08c406b83390c960d3445640038842000c0ee80250f8d0056008800b029e49345ac401386ea0de454b90751471002e00c874b00221e9c0058b271ea200643a5801a8017004400980190e96002c3d3801500522cf200dc0110086004a00ac019002200543a5804d159e477c013802b070a038c06c40158022004c00580190e961a5c3d38a970706008459e84f110ce1fb40a5814916b22b3c2ac82d10036005401f836114722aa40134021803200443a580208053434402140258d6e4a92005c01100321d2c0058025159d002e00880190e961e9c005858901b63d445ac400b8022004c00c874b0f4e002c59e83db0085002e00880290026002c1b08027011e0d7c06b80190e961a5c3d384e700821b0443381ed0f5648540a58a3916b2011400a81e7108a14f454b8073006e00c2022c6b10b2a0a346954041803200443a58383009d00ae4228a388053004400c874b0f4e004c0a58b590052026c0a4801b159d00a600c80110e96004c0a58b5900223fc43d3402182962d641ed87a68033011400887a70056004c5c1804900820064048809b0b2600a427f802103d61fda022c01100262e0c2a4804b008100ae00880131706052c020804b00221e9c0238b83002601140a580410b2a00ac04d802902f605f40a98d57230e350a015c04d15a2004402287a7008e026c2d882cd0022004c3d38047013601142d88015170628ec053804b005501360088024809715443fc800a8093) (ReplayFast.packedGroup 4 0xbbc0058597201e0a44590400f80220034273800905de002c223858d001e004c17b810b002a165c00f900f0fee00cc51840158016003c00a40138026165c00ac7cb16a5004e213900f1525003e006858d088e004400584e7001e002417786110776004c00a8597084e022c50a80010aea029c6c08dab0d6e426c6da4015802600341dd858d00220024177800b14522a144558077156e035c1bc907f0fba00b2009c00d077618442c68699088e0044273800905de002c17b810b0026014c51440138b2e007c00087f71c72396435b909b1cc9004600684e700120bbc0058fd70f2241d4490859701361f2c364801300222c5455b8a8516a60eec1ba810b00350046009800b0f9600241778921018200440a78aaa8023004c00587910df63f5c2b69075001a0024017810b029e29da006c00905de002c0068fd71fa2165c596814b1345003600482ef001600341248a24801b0024177800b001a00441488b0a8023002c004824905dd0036006800905de002c1248aaf0292268a006c44700120bbc0058249001e029c4558a8306fe003480b835f0582268c4f6835d0165003606b82490f962cdc00882f703ba0dfc4d1800d0aea02e401e80c2801b35cc1d18767207235b469f82d91b0d0026005801100122b3c00a8b3d04921c2c7f7809d0019))) (q (q (ReplayFast.packedGroup 3 0x2b5a001c001029e0024177800b001e01dc06b86eb0f96003400088ab0e1a000c25485830ce61c545558ac908061c0c01786bd08260392007c003001a00042c1801109ce0024339871500162854540869b014e100c3e58a930e060eec01786bd077a193c1fa81090c5a1adc317827f0a8a39b45488d9914fe1bd442d400380120bbc148800a80030024177800b001e00041488b151502165c2134001801e004c008800d09ce0024177800b05ee042c00a8597003e00043fb829114460dfc0018aab031a38d415289e880070dfc34a8002802b003c00482ef00160a4458a401380120bbc005801316a6433c58a40138012) (ReplayFast.packedGroup 2 0x28c200ac0030572035c000800b001a003c009810b05ee0044273837f014e009401d80c080271f2c590400f8012003400085830006053c085870705ee00442738611005e288c555808506fe003c15c80d706be068404a8e30801f0dfc08584a90b061c5421080630f921f0c37487270c5a0c9458f85311faa)) (q (ReplayFast.packedGroup 1 0x4427382ef0016003c0098017014e0dfc00a80050772052c4e382f70e2a403c38486a70c56026c00381db0c1a0c145d48d570f861c9c42440178f96) (ReplayFast.packedGroup 0 0x103c00482ef00160a44004800d0002000c08587070952))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27372 : (runProg 6 (evenMask 217) (s27372,get4 s27372 0) p27372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h60 h64 h78 h79 h95 h96 h106 h120 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27372 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z5191 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z6220,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2582,Z7135,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4035 u78 78) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z5461 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2032,Z6546,Z2032,Z2032⟩,⟨(R u53 Z2762 53),(R Z7455 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z466 u42 42),Z4668,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1363,Z5717,Z1363,Z1363⟩,⟨Z2224,Z6789,Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z7750,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 (R u13 Z709 13) 15),(R Z4841 u78 78),(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨Z1571,(R (R (R Z5870 u60 60) u120 120) u124 124),Z1571,Z1571⟩,⟨Z2413,Z6979,Z2413,Z2413⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z5264 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1943,Z6338,Z1943,Z1943⟩,⟨Z2658,Z7197,Z2658,Z2658⟩⟩,⟨⟨(R Z280 u78 78),Z4290,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R Z5528 u120 120),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6618,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2820 53),Z7510,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1397,(R (R Z5744 u60 60) u124 124),Z1397,Z1397⟩,⟨(R u106 Z2269 106),Z6845,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7803,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4872 u78 78) u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1700 65),Z6014,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,(R Z7006 u95 95),Z2439,Z2439⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5326,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6406,Z1974,Z1974⟩,⟨(R (R Z2714 u120 120) u124 124),Z7242,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4392,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5570,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2167 106),Z6692,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2920 57),Z7584,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4757 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1496 u77 77) u95 95),Z5817,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2351,Z6895,Z2351,Z2351⟩,(R Z3258 u128 128)⟩,⟨⟨Z882,(R (R (R Z4891 u60 60) u78 78) u124 124),Z882,Z882⟩,⟨Z1789,Z6079,Z1789,Z1789⟩,⟨(R u64 Z2466 64),(R Z7044 u95 95),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z5404 u120 120),Z1116,Z1116⟩,⟨Z2008,Z6478,Z2008,Z2008⟩,⟨(R u117 Z2745 117),Z7287,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4606 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1320,(R Z5683 u120 120),Z1320,Z1320⟩,⟨(R u106 Z2186 106),Z6743,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2943 121),Z7674,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u13 Z660 13),(R Z4794 u78 78),(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R u96 Z1528 96),(R Z5843 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2382,Z6940,Z2382,Z2382⟩,Z3335⟩,⟨⟨Z940,Z5108,Z940,Z940⟩,⟨(R u4 Z1834 4),Z6150,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2493,Z7091,Z2493,Z2493⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z5201,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z6298,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2608,(R Z7142 u95 95),Z2608,Z2608⟩⟩,⟨⟨(R Z225 u77 77),(R Z4042 u78 78),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1154,Z5488,Z1154,Z1154⟩,⟨Z2044,Z6558,Z2044,Z2044⟩,⟨(R u117 Z2786 117),(R Z7459 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z493,(R Z4678 u120 120),Z493,Z493⟩,⟨Z1370,(R Z5721 u120 120),Z1370,Z1370⟩,⟨Z2234,Z6796,Z2234,Z2234⟩,⟨(R u121 Z3036 121),(R Z7776 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4847 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1644 96),Z5962,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2417 15),Z6986,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5289 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1955,Z6358,Z1955,Z1955⟩,⟨Z2663,Z7204,Z2663,Z2663⟩⟩,⟨⟨Z304,(R (R Z4302 u60 60) u124 124),Z304,Z304⟩,⟨(R Z1208 u32 32),(R Z5538 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z6638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2844 117),(R Z7522 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4721 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u60 60),(R (R Z5751 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u106 Z2279 106),(R Z6852 u95 95),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u64 Z3174 64),Z7812,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z771,(R Z4876 u78 78),Z771,Z771⟩,⟨(R Z1734 u42 42),Z6033,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2449 u79 79),Z7013,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5337 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1978,Z6426,Z1978,Z1978⟩,⟨(R (R Z2718 u120 120) u124 124),Z7255,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),(R (R Z5578 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2174 106),Z6724,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2930 121),(R Z7599 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 (R u13 Z602 13) 15),(R (R Z4764 u78 78) u120 120),(R u15 (R u13 Z602 13) 15),(R u15 (R u13 Z602 13) 15)⟩,⟨Z1500,Z5822,Z1500,Z1500⟩,⟨Z2358,Z6902,Z2358,Z2358⟩,(R Z3263 u95 95)⟩,⟨⟨Z890,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z890,Z890⟩,⟨Z1813,Z6094,Z1813,Z1813⟩,⟨(R u64 Z2470 64),Z7070,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3891,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1122,(R Z5413 u120 120),Z1122,Z1122⟩,⟨Z2013,Z6487,Z2013,Z2013⟩,⟨(R u117 Z2750 117),Z7412,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4620,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z5689 u120 120),Z1331,Z1331⟩,⟨Z2194,Z6749,Z2194,Z2194⟩,⟨(R u57 Z2951 57),Z7685,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z664,(R Z4799 u78 78),Z664,Z664⟩,⟨(R u96 Z1537 96),(R Z5848 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u106 Z2391 106),Z6944,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩,⟨⟨Z945,(R (R Z5145 u60 60) u124 124),Z945,Z945⟩,⟨(R u68 Z1848 68),Z6162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2503 u128 128),Z7112,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),Z5207,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z6312,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2613,Z7161,Z2613,Z2613⟩⟩,⟨⟨Z249,(R (R Z4178 u60 60) u124 124),Z249,Z249⟩,⟨Z1165,(R (R Z5496 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2058,(R Z6582 u95 95),Z2058,Z2058⟩,⟨(R Z2805 u120 120),Z7477,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z529,Z4686,Z529,Z529⟩,⟨Z1387,Z5725,Z1387,Z1387⟩,⟨Z2239,Z6825,Z2239,Z2239⟩,⟨(R u121 Z3040 121),(R Z7785 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 (R u13 Z717 13) 15),(R Z4853 u78 78),(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5982,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u15 Z2421 15),Z6997,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3463⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5304 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1964,Z6374,Z1964,Z1964⟩,⟨Z2670,(R Z7218 u95 95),Z2670,Z2670⟩⟩,⟨⟨(R Z328 u79 79),Z4346,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),Z5557,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6658,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2848 117),(R Z7537 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4726 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1425 96),Z5795,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2316,Z6871,Z2316,Z2316⟩,⟨(R Z3205 u128 128),Z7833,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4881 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1750,Z6050,Z1750,Z1750⟩,⟨(R Z2453 u79 79),Z7031,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R Z5370 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1986,Z6442,Z1986,Z1986⟩,⟨(R u117 Z2737 117),(R Z7260 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4502 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1282,(R (R Z5585 u60 60) u124 124),Z1282,Z1282⟩,⟨(R u106 Z2178 106),Z6733,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2935 121),(R Z7603 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 Z619 13),(R Z4778 u78 78),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨Z1508,Z5826,Z1508,Z1508⟩,⟨Z2368,(R Z6908 u95 95),Z2368,Z2368⟩,(R u64 Z3278 64)⟩,⟨⟨Z911,(R Z4903 u78 78),Z911,Z911⟩,⟨Z1817,Z6118,Z1817,Z1817⟩,⟨(R u64 Z2474 64),Z7076,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4016 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,Z5417,Z1126,Z1126⟩,⟨Z2023,Z6506,Z2023,Z2023⟩,⟨(R u53 Z2754 53),Z7430,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4640 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5694 u120 120),Z1338,Z1338⟩,⟨Z2210,Z6760,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7703 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z668,(R Z4812 u78 78),Z668,Z668⟩,⟨(R Z1551 u78 78),(R (R Z5860 u60 60) u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2404,Z6957,Z2404,Z2404⟩,Z3359⟩,⟨⟨Z952,(R Z5174 u120 120),Z952,Z952⟩,⟨(R u68 Z1857 68),Z6186,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7119 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R Z5232 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z6326,Z1935,Z1935⟩,⟨Z2636,Z7189,Z2636,Z2636⟩⟩,⟨⟨Z264,(R Z4240 u120 120),Z264,Z264⟩,⟨Z1178,(R (R Z5507 u60 60) u124 124),Z1178,Z1178⟩,⟨Z2067,Z6602,Z2067,Z2067⟩,⟨(R u53 Z2809 53),Z7486,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z543,(R (R Z4699 u60 60) u124 124),Z543,Z543⟩,⟨Z1391,Z5731,Z1391,Z1391⟩,⟨(R Z2264 u42 42),(R Z6839 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7792 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 (R u13 Z721 13) 15),(R Z4857 u78 78),(R u15 (R u13 Z721 13) 15),(R u15 (R u13 Z721 13) 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5998,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2432,(R Z7002 u95 95),Z2432,Z2432⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5310 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,Z6388,Z1970,Z1970⟩,⟨Z2679,Z7235,Z2679,Z2679⟩⟩,⟨⟨(R Z333 u79 79),Z4362,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1239 57),Z5564,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6674,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z7576,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),(R Z4751 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1447,Z1447⟩,⟨(R Z2346 u77 77),Z6879,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3209,Z7840,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4885 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨Z2459,Z7039,Z2459,Z2459⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z5399 u120 120),Z1110,Z1110⟩,⟨Z2001,Z6462,Z2001,Z2001⟩,⟨(R u117 Z2741 117),Z7275,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4540 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5662,Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z6737,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2939 121),(R Z7653 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z656 13),(R Z4782 u78 78),(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1518,(R (R Z5835 u60 60) u124 124),Z1518,Z1518⟩,⟨Z2376,Z6914,Z2376,Z2376⟩,Z3320⟩,⟨⟨Z916,(R (R Z5085 u60 60) u124 124),Z916,Z916⟩,⟨(R u4 Z1827 4),(R Z6134 u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2485,Z7080,Z2485,Z2485⟩,Z3593⟩⟩,⟨⟨⟨Z175,(R Z4028 u78 78),Z175,Z175⟩,⟨Z1134,Z5429,Z1134,Z1134⟩,⟨Z2027,Z6526,Z2027,Z2027⟩,⟨(R u53 Z2758 53),Z7442,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z440,(R (R Z4661 u60 60) u124 124),Z440,Z440⟩,⟨Z1346,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1346,Z1346⟩,⟨Z2220,Z6783,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7736 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z672,(R (R Z4822 u78 78) u120 120),Z672,Z672⟩,⟨(R u15 Z1567 15),(R Z5864 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2409,Z6969,Z2409,Z2409⟩,Z3376⟩,⟨⟨Z967,(R (R Z5184 u60 60) u124 124),Z967,Z967⟩,⟨(R u68 Z1863 68),Z6206,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7131,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5192,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z6222,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2599,(R Z7139 u95 95),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z5478 u60 60) u124 124),Z1151,Z1151⟩,⟨Z2033,Z6550,Z2033,Z2033⟩,⟨(R u53 Z2763 53),(R Z7456 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4672,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1364,Z5718,Z1364,Z1364⟩,⟨Z2225,Z6790,Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z7757,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4842 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1572 15),(R (R Z5872 u60 60) u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2414 15),Z6980,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R (R Z5265 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z6342,Z1945,Z1945⟩,⟨Z2660,Z7198,Z2660,Z2660⟩⟩,⟨⟨Z281,Z4294,Z281,Z281⟩,⟨Z1185,Z5533,Z1185,Z1185⟩,⟨(R Z2080 u120 120),Z6622,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2821 53),(R Z7513 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4714 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z5747 u60 60) u120 120) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2270 106),Z6846,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7805,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1706,Z6018,Z1706,Z1706⟩,⟨Z2441,(R Z7007 u95 95),Z2441,Z2441⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5332,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z6414 u95 95),Z1975,Z1975⟩,⟨(R Z2715 u120 120),(R Z7248 u95 95),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4406 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5571,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2169 106),Z6694,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2922 57),Z7586,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4759 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z5819 u120 120),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2352,Z6897,Z2352,Z2352⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z885,(R Z4892 u78 78),Z885,Z885⟩,⟨Z1799,Z6082,Z1799,Z1799⟩,⟨Z2467,Z7047,Z2467,Z2467⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R (R Z5405 u60 60) u124 124),Z1117,Z1117⟩,⟨Z2010,Z6480,Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z7288,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4608 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R (R Z5684 u60 60) u124 124),Z1325,Z1325⟩,⟨(R u106 Z2187 106),Z6744,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2944 121),Z7675,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u13 Z661 13),(R (R Z4795 u78 78) u120 120),(R u13 Z661 13),(R u13 Z661 13)⟩,⟨(R u96 Z1530 96),(R (R Z5844 u60 60) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2385 106),Z6941,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3339⟩,⟨⟨Z941,(R Z5111 u120 120),Z941,Z941⟩,⟨(R u4 Z1836 4),Z6154,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2495,Z7096,Z2495,Z2495⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z5204 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z6302,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2609,Z7155,Z2609,Z2609⟩⟩,⟨⟨Z228,Z4122,Z228,Z228⟩,⟨Z1155,(R (R Z5491 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2052,Z6562,Z2052,Z2052⟩,⟨(R u117 Z2787 117),Z7474,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4681 u60 60) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1375,(R (R Z5722 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2236,(R Z6809 u95 95),Z2236,Z2236⟩,⟨(R u121 Z3037 121),(R Z7779 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4850 u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1646 96),Z5970,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2418,Z6990,Z2418,Z2418⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5294 u120 120),Z1023,Z1023⟩,⟨Z1959,Z6362,Z1959,Z1959⟩,⟨Z2665,Z7205,Z2665,Z2665⟩⟩,⟨⟨Z310,(R (R Z4303 u60 60) u124 124),Z310,Z310⟩,⟨(R u96 Z1210 96),(R (R Z5539 u60 60) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6642,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2845 117),Z7525,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4722 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5792 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 Z2281 106),(R Z6853 u95 95),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3183,Z7819,Z3183,Z3183⟩⟩,⟨⟨(R Z784 u32 32),(R Z4877 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1738 u42 42),Z6034,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2450 u79 79),Z7019,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5338,Z1090,Z1090⟩,⟨Z1981,Z6430,Z1981,Z1981⟩,⟨(R u53 Z2729 53),(R Z7257 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4470,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2175 106),Z6725,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2932 121),(R Z7600 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 (R u13 Z603 13) 15),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u15 (R u13 Z603 13) 15),(R u15 (R u13 Z603 13) 15)⟩,⟨Z1505,Z5823,Z1505,Z1505⟩,⟨Z2362,Z6904,Z2362,Z2362⟩,(R u64 Z3266 64)⟩,⟨⟨Z895,(R (R Z4899 u78 78) u120 120),Z895,Z895⟩,⟨Z1814,Z6102,Z1814,Z1814⟩,⟨(R u64 Z2471 64),Z7071,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3987 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,(R Z5414 u120 120),Z1123,Z1123⟩,⟨Z2018,Z6494,Z2018,Z2018⟩,⟨(R u117 Z2751 117),(R Z7414 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4632,(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1335,(R (R Z5690 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2196,Z6751,Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z7688 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z665,(R Z4808 u78 78),Z665,Z665⟩,⟨(R u96 Z1539 96),(R (R Z5850 u60 60) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2398 u78 78),Z6948,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3353⟩,⟨⟨Z947,(R Z5161 u120 120),Z947,Z947⟩,⟨(R u68 Z1851 68),Z6174,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2504 u128 128),Z7114,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),Z5213,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R Z6314 u95 95),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,Z7163,Z2623,Z2623⟩⟩,⟨⟨Z250,Z4182,Z250,Z250⟩,⟨Z1167,(R (R Z5500 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2060,(R Z6586 u95 95),Z2060,Z2060⟩,⟨Z2806,Z7479,Z2806,Z2806⟩⟩,⟨⟨Z535,(R Z4694 u120 120),Z535,Z535⟩,⟨(R Z1388 u95 95),(R Z5728 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2240,Z6827,Z2240,Z2240⟩,⟨(R u121 Z3041 121),(R Z7788 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 (R u13 Z718 13) 15),(R Z4854 u78 78),(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5986,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2428,Z6998,Z2428,Z2428⟩,Z3464⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,Z6378,Z1965,Z1965⟩,⟨Z2672,Z7221,Z2672,Z2672⟩⟩,⟨⟨(R Z329 u79 79),Z4350,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1222 96),Z5559,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2121 121),Z6660,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2870 64),Z7554,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4728 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),(R Z5798 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2322,Z6872,Z2322,Z2322⟩,⟨(R Z3206 u128 128),Z7835,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4882 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),Z6054,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2454,Z7032,Z2454,Z2454⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5386 u120 120),Z1103,Z1103⟩,⟨Z1990,Z6450,Z1990,Z1990⟩,⟨(R u117 Z2738 117),(R Z7261 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4504 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5586,Z1288,Z1288⟩,⟨(R u106 Z2179 106),Z6734,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2936 121),(R Z7634 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 Z653 13),(R Z4779 u78 78),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨Z1509,(R (R Z5829 u60 60) u124 124),Z1509,Z1509⟩,⟨(R Z2370 u42 42),Z6911,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩,⟨⟨Z913,Z5074,Z913,Z913⟩,⟨Z1818,Z6122,Z1818,Z1818⟩,⟨Z2481,Z7077,Z2481,Z2481⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4018 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,Z5422,Z1127,Z1127⟩,⟨Z2024,Z6510,Z2024,Z2024⟩,⟨(R u53 Z2755 53),Z7431,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4656,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R Z5695 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2214,Z6780,Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7720,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,(R Z4814 u78 78),Z669,Z669⟩,⟨Z1564,(R (R Z5861 u60 60) u124 124),Z1564,Z1564⟩,⟨(R u15 Z2405 15),(R Z6962 u95 95),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3372⟩,⟨⟨Z958,(R (R Z5175 u60 60) u124 124),Z958,Z958⟩,⟨(R u68 Z1859 68),Z6190,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5233,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6330,Z1937,Z1937⟩,⟨Z2639,Z7190,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4242 u60 60) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1179 u95 95),Z5521,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2071,Z6606,Z2071,Z2071⟩,⟨(R u53 Z2810 53),Z7490,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4702,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1392 u95 95),(R Z5734 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6842,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7797,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4858 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,(R Z7003 u95 95),Z2433,Z2433⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R u117 Z1062 117),(R (R Z5311 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,Z6390,Z1971,Z1971⟩,⟨(R Z2692 u60 60),Z7236,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z334,Z4374,Z334,Z334⟩,⟨(R u57 Z1242 57),Z5565,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2879 64),Z7578,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4752 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u13 Z1450 13),(R Z5812 u120 120),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R Z2347 u77 77),Z6884,(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨Z2461,Z7040,Z2461,Z2461⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R (R Z5400 u60 60) u124 124),Z1113,Z1113⟩,⟨Z2002,Z6466,Z2002,Z2002⟩,⟨(R u117 Z2742 117),Z7279,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4542 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z5675,Z1305,Z1305⟩,⟨(R u106 Z2183 106),Z6738,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2940 121),(R Z7656 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u13 Z657 13),(R Z4784 u78 78),(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1519,(R (R Z5836 u60 60) u124 124),Z1519,Z1519⟩,⟨Z2377,Z6915,Z2377,Z2377⟩,Z3324⟩,⟨⟨Z917,Z5086,Z917,Z917⟩,⟨(R u4 Z1828 4),Z6138,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2487,(R Z7086 u95 95),Z2487,Z2487⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4031 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5430,Z1135,Z1135⟩,⟨Z2028,(R Z6534 u95 95),Z2028,Z2028⟩,⟨(R u53 Z2759 53),Z7447,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z461,(R (R Z4662 u60 60) u124 124),Z461,Z461⟩,⟨Z1347,(R Z5703 u120 120),Z1347,Z1347⟩,⟨Z2221,(R Z6784 u95 95),Z2221,Z2221⟩,⟨Z2999,(R Z7737 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨Z1568,(R (R Z5866 u60 60) u124 124),Z1568,Z1568⟩,⟨(R u15 Z2410 15),(R Z6973 u95 95),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3380⟩,⟨⟨Z968,(R (R (R Z5187 u60 60) u120 120) u124 124),Z968,Z968⟩,⟨(R u68 Z1864 68),Z6210,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7132,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z5193,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z6226,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2605,(R Z7140 u95 95),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1152,(R (R Z5485 u60 60) u124 124),Z1152,Z1152⟩,⟨Z2038,Z6554,Z2038,Z2038⟩,⟨(R u117 Z2784 117),(R Z7457 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4674,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1367,Z5719,Z1367,Z1367⟩,⟨Z2228,Z6791,Z2228,Z2228⟩,⟨(R u57 Z3014 57),Z7764,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4845 u78 78) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1573 15),Z5954,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2415,Z6982,Z2415,Z2415⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z5282 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6350,Z1948,Z1948⟩,⟨Z2661,Z7199,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z290 15),(R Z4298 u120 120),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1186,Z5534,Z1186,Z1186⟩,⟨(R Z2081 u120 120),Z6630,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2822 53),Z7516,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4716 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1416 u32 32) u60 60),(R Z5748 u120 120),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u106 Z2272 106),(R Z6850 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3158,Z7806,Z3158,Z3158⟩⟩,⟨⟨Z758,(R Z4874 u78 78),Z758,Z758⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨Z2444,Z7009,Z2444,Z2444⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5333,Z1076,Z1076⟩,⟨Z1976,Z6418,Z1976,Z1976⟩,⟨(R Z2716 u124 124),Z7251,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4410 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5572,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),Z6702,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2928 57),(R Z7588 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4760 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u77 77),(R (R Z5820 u60 60) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2356,Z6898,Z2356,Z2356⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z887,(R (R Z4894 u78 78) u120 120),Z887,Z887⟩,⟨Z1802,Z6086,Z1802,Z1802⟩,⟨(R u64 Z2468 64),Z7049,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z5409 u60 60) u124 124),Z1118,Z1118⟩,⟨Z2011,Z6482,Z2011,Z2011⟩,⟨(R u117 Z2748 117),Z7290,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z384,(R (R Z4612 u60 60) u124 124),Z384,Z384⟩,⟨Z1326,Z5685,Z1326,Z1326⟩,⟨(R u106 Z2188 106),Z6745,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2945 121),Z7682,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u13 Z662 13),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1533,Z5845,Z1533,Z1533⟩,⟨(R u106 Z2386 106),Z6942,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3341⟩,⟨⟨Z942,(R (R Z5112 u60 60) u124 124),Z942,Z942⟩,⟨(R u4 Z1837 4),Z6156,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2498,(R Z7098 u95 95),Z2498,Z2498⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R Z5205 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z6306,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2610,Z7159,Z2610,Z2610⟩⟩,⟨⟨Z243,Z4142,Z243,Z243⟩,⟨Z1158,Z5493,Z1158,Z1158⟩,⟨Z2055,(R Z6570 u95 95),Z2055,Z2055⟩,⟨(R u117 Z2788 117),Z7475,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z517,(R (R Z4682 u60 60) u124 124),Z517,Z517⟩,⟨Z1377,Z5723,Z1377,Z1377⟩,⟨Z2237,Z6814,Z2237,Z2237⟩,⟨(R u121 Z3038 121),(R Z7780 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4851 u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1649 96),Z5974,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2419 15),(R Z6992 u95 95),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5295 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,(R Z6366 u95 95),Z1961,Z1961⟩,⟨Z2666,(R Z7206 u95 95),Z2666,Z2666⟩⟩,⟨⟨Z317,(R (R Z4304 u60 60) u124 124),Z317,Z317⟩,⟨(R u96 Z1213 96),Z5540,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6646,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2846 117),Z7526,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4723 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5793 u60 60) u124 124),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2293 u124 124),Z6860,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3203,Z7821,Z3203,Z3203⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4879 u78 78) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u106 Z1743 106),Z6042,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2451 u79 79),Z7023,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3841,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,Z5339,Z1093,Z1093⟩,⟨Z1982,Z6434,Z1982,Z1982⟩,⟨(R u53 Z2735 53),(R Z7258 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4482,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z5583 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2176 106),Z6727,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2933 121),(R Z7601 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 Z609 13),(R Z4769 u78 78),(R u13 Z609 13),(R u13 Z609 13)⟩,⟨Z1506,(R Z5824 u120 120),Z1506,Z1506⟩,⟨Z2363,Z6905,Z2363,Z2363⟩,(R u64 Z3267 64)⟩,⟨⟨Z901,(R (R (R Z4901 u60 60) u78 78) u124 124),Z901,Z901⟩,⟨Z1815,Z6110,Z1815,Z1815⟩,⟨Z2472,Z7072,Z2472,Z2472⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3994 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R (R Z5415 u60 60) u124 124),Z1124,Z1124⟩,⟨Z2020,(R Z6498 u95 95),Z2020,Z2020⟩,⟨(R u117 Z2752 117),(R Z7425 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4634 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,Z5691,Z1336,Z1336⟩,⟨Z2198,(R Z6755 u95 95),Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z7691,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z666,(R (R (R Z4810 u60 60) u78 78) u124 124),Z666,Z666⟩,⟨(R u96 Z1541 96),(R (R Z5851 u60 60) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,(R Z6950 u95 95),Z2401,Z2401⟩,Z3355⟩,⟨⟨Z948,(R (R Z5162 u60 60) u124 124),Z948,Z948⟩,⟨(R u68 Z1853 68),Z6178,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2505 u128 128),Z7116,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z5219 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6318,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2634,Z7167,Z2634,Z2634⟩⟩,⟨⟨Z254,Z4183,Z254,Z254⟩,⟨(R Z1176 u95 95),(R (R (R Z5503 u60 60) u120 120) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2061,(R Z6588 u95 95),Z2061,Z2061⟩,⟨(R u53 Z2807 53),Z7483,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4697 u60 60) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1389 u95 95),(R (R Z5729 u60 60) u124 124),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,Z6829,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7789 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 (R u13 Z719 13) 15),(R (R Z4855 u78 78) u120 120),(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5990,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2429,Z6999,Z2429,Z2429⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3792,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5308 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,⟨Z2673,(R Z7229 u95 95),Z2673,Z2673⟩⟩,⟨⟨Z330,Z4352,Z330,Z330⟩,⟨(R Z1231 u120 120),(R Z5562 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2123 121),Z6662,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2876 64),Z7567,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1431 96),(R (R Z5804 u60 60) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,Z6874,Z2342,Z2342⟩,⟨(R Z3207 u128 128),Z7837,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4883 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1755 106),Z6058,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2456,Z7034,Z2456,Z2456⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R (R Z5387 u60 60) u124 124),Z1104,Z1104⟩,⟨Z1995,Z6454,Z1995,Z1995⟩,⟨(R u117 Z2739 117),(R Z7262 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4506,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R Z5659 u120 120),Z1299,Z1299⟩,⟨(R u106 Z2180 106),Z6735,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2937 121),Z7640,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 Z654 13),(R (R Z4780 u78 78) u120 120),(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1510,(R (R (R Z5832 u60 60) u120 120) u124 124),Z1510,Z1510⟩,⟨(R Z2374 u42 42),Z6912,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3318⟩,⟨⟨Z914,Z5081,Z914,Z914⟩,⟨(R u4 Z1822 4),Z6126,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2482,Z7078,Z2482,Z2482⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4023 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,Z5424,Z1128,Z1128⟩,⟨Z2025,Z6514,Z2025,Z2025⟩,⟨(R u53 Z2756 53),Z7432,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4658 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R Z5698 u120 120),Z1340,Z1340⟩,⟨Z2215,Z6781,Z2215,Z2215⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7730,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z670,(R Z4819 u78 78),Z670,Z670⟩,⟨(R u15 Z1565 15),Z5862,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2406,Z6964,Z2406,Z2406⟩,Z3373⟩,⟨⟨Z964,Z5176,Z964,Z964⟩,⟨(R u68 Z1860 68),(R Z6198 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7124,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5234,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z6334,Z1939,Z1939⟩,⟨Z2646,(R Z7193 u95 95),Z2646,Z2646⟩⟩,⟨⟨(R Z276 u78 78),Z4246,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1180 u95 95),Z5524,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2077 u120 120),Z6610,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2818 53),Z7501,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4704,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1393 u95 95),Z5737,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2267 u60 60),Z6843,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7800,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4868 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,(R Z7004 u95 95),Z2435,Z2435⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z5313,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z6394,Z1972,Z1972⟩,⟨Z2695,Z7238,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z335 4),Z4388,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z5568 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2164 106),Z6682,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2882,(R Z7579 u95 95),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z583 68),(R Z4753 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,(R (R Z5814 u60 60) u124 124),Z1469,Z1469⟩,⟨Z2348,Z6886,Z2348,Z2348⟩,Z3237⟩,⟨⟨(R u65 Z851 65),(R Z4887 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6077,Z1787,Z1787⟩,⟨Z2463,Z7042,Z2463,Z2463⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z2003,Z6470,Z2003,Z2003⟩,⟨(R u117 Z2743 117),Z7280,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4544 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1308,(R Z5676 u120 120),Z1308,Z1308⟩,⟨(R u106 Z2184 106),(R Z6739 u95 95),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2941 121),(R Z7658 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u13 Z658 13),(R Z4792 u78 78),(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1520,(R (R Z5840 u60 60) u124 124),Z1520,Z1520⟩,⟨(R u106 Z2379 106),Z6934,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3331⟩,⟨⟨Z935,Z5087,Z935,Z935⟩,⟨(R u4 Z1831 4),Z6142,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2489,Z7087,Z2489,Z2489⟩,Z3595⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),(R Z4032 u78 78),(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1137,Z5449,Z1137,Z1137⟩,⟨Z2029,Z6538,Z2029,Z2029⟩,⟨(R u53 Z2760 53),Z7448,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4663 u60 60) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1349,(R (R Z5705 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2222,Z6787,Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R Z7738 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 (R u13 Z707 13) 15),(R Z4825 u78 78),(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨(R u15 Z1569 15),(R (R Z5867 u60 60) u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2411 15),Z6976,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3382⟩,⟨⟨Z969,(R Z5188 u120 120),Z969,Z969⟩,⟨Z1865,Z6214,Z1865,Z1865⟩,⟨Z2576,Z7133,Z2576,Z2576⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5194,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z6294,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2607,(R Z7141 u95 95),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5486,Z1153,Z1153⟩,⟨Z2040,Z6556,Z2040,Z2040⟩,⟨(R u117 Z2785 117),(R Z7458 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4676,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1369,Z5720,Z1369,Z1369⟩,⟨Z2233,Z6794,Z2233,Z2233⟩,⟨(R u57 Z3015 57),Z7766,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2416 15),(R Z6983 u95 95),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z5288 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6354,Z1954,Z1954⟩,⟨Z2662,Z7200,Z2662,Z2662⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4301 u60 60) u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1207 u32 32),Z5535,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2082 u120 120),Z6634,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2843 117),Z7520,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4720 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1417 u32 32) u60 60),(R (R Z5750 u60 60) u124 124),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2273,(R Z6851 u95 95),Z2273,Z2273⟩,⟨(R u64 Z3170 64),Z7810,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4875 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1724,Z6030,Z1724,Z1724⟩,⟨Z2448,Z7010,Z2448,Z2448⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5336 u120 120),Z1087,Z1087⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R (R Z2717 u120 120) u124 124),Z7254,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4412 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5576,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2173 106),Z6716,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2929 57),Z7593,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4763 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1499 u77 77) u95 95),Z5821,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2357,Z6899,Z2357,Z2357⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z888,(R (R (R Z4895 u60 60) u78 78) u124 124),Z888,Z888⟩,⟨Z1808,Z6090,Z1808,Z1808⟩,⟨Z2469,Z7069,Z2469,Z2469⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1119,Z1119⟩,⟨Z2012,Z6486,Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z7409,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z4616,Z387,Z387⟩,⟨Z1328,Z5686,Z1328,Z1328⟩,⟨Z2189,Z6746,Z2189,Z2189⟩,⟨Z2946,Z7683,Z2946,Z2946⟩⟩,⟨⟨Z663,(R Z4798 u78 78),Z663,Z663⟩,⟨Z1535,(R (R (R Z5847 u60 60) u120 120) u124 124),Z1535,Z1535⟩,⟨Z2388,Z6943,Z2388,Z2388⟩,Z3351⟩,⟨⟨Z944,Z5113,Z944,Z944⟩,⟨(R u4 Z1838 4),Z6158,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2501 u128 128),Z7103,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z5206,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z6310,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2611,Z7160,Z2611,Z2611⟩⟩,⟨⟨Z248,(R Z4174 u120 120),Z248,Z248⟩,⟨Z1161,Z5494,Z1161,Z1161⟩,⟨Z2056,(R Z6578 u95 95),Z2056,Z2056⟩,⟨(R u117 Z2789 117),Z7476,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z523,(R (R Z4683 u60 60) u124 124),Z523,Z523⟩,⟨Z1381,Z5724,Z1381,Z1381⟩,⟨Z2238,Z6823,Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R Z7782 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R Z4852 u78 78),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5978,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u15 Z2420 15),Z6995,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5303 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨Z2667,Z7217,Z2667,Z2667⟩⟩,⟨⟨Z323,Z4336,Z323,Z323⟩,⟨(R u96 Z1216 96),(R (R Z5556 u60 60) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6654,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2847 117),(R Z7533 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4724 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1421 96),Z5794,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u13 Z2299 13),Z6870,(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨Z3204,Z7823,Z3204,Z3204⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1749 106),Z6046,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2452 u79 79),Z7025,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R (R Z5360 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1984,Z6438,Z1984,Z1984⟩,⟨(R u53 Z2736 53),(R Z7259 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4498 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z5584 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2177 106),Z6728,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2934 121),(R Z7602 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 (R u13 Z615 13) 15),(R Z4773 u78 78),(R u15 (R u13 Z615 13) 15),(R u15 (R u13 Z615 13) 15)⟩,⟨Z1507,(R (R Z5825 u60 60) u124 124),Z1507,Z1507⟩,⟨Z2364,Z6907,Z2364,Z2364⟩,(R u64 Z3272 64)⟩,⟨⟨Z908,(R (R (R Z4902 u60 60) u78 78) u124 124),Z908,Z908⟩,⟨Z1816,Z6114,Z1816,Z1816⟩,⟨(R u64 Z2473 64),(R Z7073 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4004 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R (R Z5416 u60 60) u124 124),Z1125,Z1125⟩,⟨Z2021,Z6502,Z2021,Z2021⟩,⟨Z2753,Z7428,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4638 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5692,Z1337,Z1337⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z7699 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z667,(R Z4811 u78 78),Z667,Z667⟩,⟨Z1544,(R (R Z5854 u60 60) u124 124),Z1544,Z1544⟩,⟨Z2403,Z6953,Z2403,Z2403⟩,Z3357⟩,⟨⟨Z950,(R (R Z5169 u60 60) u124 124),Z950,Z950⟩,⟨(R u68 Z1854 68),Z6182,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2506 u128 128),Z7118,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3730,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z5231 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨Z2635,Z7168,Z2635,Z2635⟩⟩,⟨⟨Z258,(R Z4238 u120 120),Z258,Z258⟩,⟨(R Z1177 u95 95),(R (R Z5506 u60 60) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2065,(R Z6594 u95 95),Z2065,Z2065⟩,⟨(R u53 Z2808 53),Z7484,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4698 u60 60) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1390 u95 95),Z5730,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2242,Z6835,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7791 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 (R u13 Z720 13) 15),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5994 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2430,(R Z7001 u95 95),Z2430,Z2430⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3797,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5309 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z6386,Z1968,Z1968⟩,⟨Z2678,Z7232,Z2678,Z2678⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4358 u60 60) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1235,(R (R Z5563 u60 60) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6666,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z7574,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4732,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u124 124),(R (R Z5808 u60 60) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2344 u77 77),Z6878,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3208 u128 128),Z7838,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4884 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R Z6066 u95 95),Z1761,Z1761⟩,⟨(R u64 Z2457 64),Z7038,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3873,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R (R Z5394 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1998,(R Z6458 u95 95),Z1998,Z1998⟩,⟨(R u117 Z2740 117),(R Z7263 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4524,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R (R Z5660 u60 60) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2181 106),Z6736,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2938 121),Z7641,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z655 13),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1517,(R Z5833 u120 120),Z1517,Z1517⟩,⟨(R u106 Z2375 106),Z6913,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3319⟩,⟨⟨Z915,(R Z5084 u120 120),Z915,Z915⟩,⟨(R u4 Z1825 4),Z6130,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2484,Z7079,Z2484,Z2484⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4027 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5428 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2026,Z6518,Z2026,Z2026⟩,⟨(R u53 Z2757 53),Z7440,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4660 u120 120),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1341,(R (R Z5699 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2216,Z6782,Z2216,Z2216⟩,⟨(R u121 Z2981 121),(R Z7735 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,(R Z4820 u78 78),Z671,Z671⟩,⟨Z1566,(R (R (R Z5863 u60 60) u120 120) u124 124),Z1566,Z1566⟩,⟨(R u15 Z2408 15),Z6967,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3375⟩,⟨⟨Z966,(R (R Z5180 u60 60) u124 124),Z966,Z966⟩,⟨(R u68 Z1862 68),Z6202,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7128 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z5254 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,Z6336,Z1942,Z1942⟩,⟨Z2648,Z7196,Z2648,Z2648⟩⟩,⟨⟨(R Z279 u78 78),Z4254,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1181 u95 95),Z5525,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2078,Z6614,Z2078,Z2078⟩,⟨(R u53 Z2819 53),(R Z7503 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z546,(R (R (R Z4710 u60 60) u120 120) u124 124),Z546,Z546⟩,⟨Z1394,(R (R Z5740 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R Z2268 u42 42) u60 60),Z6844,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7801,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4869 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,(R Z7005 u95 95),Z2438,Z2438⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5324 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7239 u95 95),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4390,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),(R (R Z5569 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2166 106),Z6690,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2919 57),Z7582,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4756 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u95 95),(R (R Z5815 u60 60) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2350,(R Z6892 u95 95),Z2350,Z2350⟩,Z3254⟩,⟨⟨Z859,(R Z4888 u78 78),Z859,Z859⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨Z2465,Z7043,Z2465,Z2465⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,Z5402,Z1115,Z1115⟩,⟨Z2007,Z6474,Z2007,Z2007⟩,⟨(R u117 Z2744 117),Z7281,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4592,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,Z5680,Z1313,Z1313⟩,⟨(R u106 Z2185 106),Z6742,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2942 121),Z7667,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z659 13),(R Z4793 u78 78),(R u13 Z659 13),(R u13 Z659 13)⟩,⟨(R u96 Z1527 96),Z5841,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2380 106),(R Z6937 u95 95),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3333⟩,⟨⟨Z938,Z5103,Z938,Z938⟩,⟨(R u4 Z1833 4),Z6146,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2491,Z7089,Z2491,Z2491⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4034 u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1140,(R (R Z5451 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2030,Z6542,Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z7449,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4664 u60 60) u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1358,(R (R Z5706 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2223,Z6788,Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7739 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 (R u13 Z708 13) 15),(R Z4838 u78 78),(R u15 (R u13 Z708 13) 15),(R u15 (R u13 Z708 13) 15)⟩,⟨(R u15 Z1570 15),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2412,Z6978,Z2412,Z2412⟩,Z3412⟩,⟨⟨Z970,(R (R Z5190 u60 60) u124 124),Z970,Z970⟩,⟨(R u53 Z1874 53),Z6218,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2581,Z7134,Z2581,Z2581⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27372 ok27372)
