import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s37929 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007707) (lf 1153025969352065062) (lf 90117)) (node (lf 8338730055520019054755) (lf 138546786828293) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 8855220876281263800364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 14967087321) (lf 1022401787874983958) (lf 14967087321) (lf 14967087321))) (node (node (lf 1253521) (lf 3178773) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 1135009369739460666) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 837768492777685044) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456911) (lf 3359055) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328720) (lf 1080989262411497479) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948559) (lf 8855365009061525962828) (lf 16174948559) (lf 16174948559)) (node (lf 8389500973) (lf 1044959922616074328) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341787) (lf 98962086723612) (lf 4228341787) (lf 4228341787)) (node (lf 8191327264458147414166) (lf 9298276031209849946212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1138823) (lf 14093884496544902529086) (lf 8560289146082511536176) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1035922479140667397) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 9150422824656682041388) (lf 118211393167559) (lf 118211393167559)) (node (lf 17248755921) (lf 140752723296278) (lf 17248755921) (lf 17248755921))) (node (node (lf 11476770955) (lf 3178785) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907620) (lf 1117004866834595916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301381) (lf 8855473082258443518004) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835916005) (lf 1022438073504071728) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013707411) (lf 3227993) (lf 12013707411) (lf 12013707411)) (node (lf 3825639461) (lf 1117019159478976519) (lf 3825639461) (lf 3825639461)) (node (lf 14430134419) (lf 9298194953222417596492) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 5903624713299868942348) (lf 8523735143) (lf 8523735143))) (node (node (lf 51129237069845) (lf 3539327) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389091357) (lf 1144016568389681180) (lf 8389091357) (lf 8389091357)) (node (lf 14564384969) (lf 1022405085738827788) (lf 14564384969) (lf 14564384969)) (node (lf 16980582645) (lf 1153029266679037972) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1220741) (lf 17249067257) (lf 1153040265822011472) (lf 1220741)) (node (lf 2751782949) (lf 1035923580867362862) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 9298185928430976794668) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 140752723329050) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835723) (lf 3326247) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 1135020364721520718) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 9371864826031473524794) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150634525732254580904) (lf 1022438074443595838) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 810731505810817156) (lf 3342687) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606359) (lf 1144052852273938437) (lf 12416606359) (lf 12416606359)) (node (lf 16443285653) (lf 9298185947122674466894) (lf 16443285653) (lf 16443285653)) (node (lf 62129454063665) (lf 8191345237617185357836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819112091) (lf 98965106622492) (lf 12819112091) (lf 12819112091)) (node (lf 12819325103) (lf 1135020364117164060) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 1022399588314824718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798679) (lf 7674593220167616217120) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335877) (lf 3211529) (lf 335877) (lf 335877)) (node (lf 15637749925) (lf 1080962875541815348) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 8855274920576303972398) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13892706443) (lf 3195205) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688749) (lf 1135024762163740677) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 1144016568389943354) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958059) (lf 1022438074980466758) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 3506539) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 810743593928343580) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215151174) (lf 9150666042126304673878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 8191147080333092323342) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966841495) (lf 9060433948) (lf 14966841495) (lf 14966841495)) (node (lf 466993) (lf 1080989262411497500) (lf 466993) (lf 466993)) (node (lf 69825364451415) (lf 1022399588717477908) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466033208) (lf 8560226086891635212320) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 90119) (lf 2056379) (lf 8560145030894435418160) (lf 90119)) (node (lf 88253503491431971867082756) (lf 139646432673797) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758963909) (lf 7896017206044386557996) (lf 13758963909) (lf 13758963909)) (node (lf 14967054545) (lf 1022407285433204758) (lf 14967054545) (lf 14967054545))) (node (node (lf 1646745) (lf 3293461) (lf 1646745) (lf 1646745)) (node (lf 3288703013) (lf 927853682484691020) (lf 3288703013) (lf 3288703013)) (node (lf 51132458639373) (lf 9297996781644673400884) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498665) (lf 1130522264866586662) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940557) (lf 3178833) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 1117018059967332359) (lf 3959840803) (lf 3959840803)) (node (lf 16174948557) (lf 8486466156383682871372) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 999920070199853148) (lf 16175177933) (lf 16175177933))) (node (node (lf 10404368996933625331722) (lf 3375485) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1126004372998078634) (lf 1116991671687872540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798001593970114710) (lf 9372026979807314968678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 7305631310497920057364) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335435) (lf 141304358953199) (lf 1153025970560024632) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1116987273641295877) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 9298077842039919706156) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153043565163249872) (lf 1022408385213284378) (lf 1153043565163249872) (lf 1153043565163249872))) (node (node (lf 13624270987) (lf 3326241) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693858444) (lf 1144026464464650316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 9150666023434607001652) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 1022421581366280248) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 3359067) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1144040758115811430) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787653) (lf 8486466157483194499150) (lf 14832787653) (lf 14832787653)) (node (lf 7449731119) (lf 7674566187574735667212) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143888187405) (lf 125353251864583) (lf 18143888187405) (lf 18143888187405)) (node (lf 368669) (lf 1026932871938015260) (lf 368669) (lf 368669)) (node (lf 136903762043033) (lf 1022418279878557708) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 8560289130689348747284) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 122887) (lf 17249050865) (lf 1153043564893814872) (lf 122887)) (node (lf 3288670245) (lf 1135002772535476270) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 9371981911925203976236) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1022418281220735008) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891447050372) (lf 3408175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458762415) (lf 1144027564110495822) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 9298086856935755857978) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893003) (lf 140752723623998) (lf 893003) (lf 893003))) (node (node (lf 1252047977019793414) (lf 3424613) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416508055) (lf 810742494416699420) (lf 12416508055) (lf 12416508055)) (node (lf 1098997070428668052) (lf 9298239990318203011150) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13577312605488510795824) (lf 1153049057351761932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14966595735) (lf 102263641554972) (lf 14966595735) (lf 14966595735)) (node (lf 140200551866543) (lf 1035945568885194780) (lf 140200551866543) (lf 140200551866543)) (node (lf 68725718605901) (lf 1022408384407977998) (lf 68725718605901) (lf 68725718605901)) (node (lf 2040055) (lf 8191183119025716002848) (lf 2040055) (lf 2040055)))) (node (node (node (lf 598033) (lf 3326217) (lf 598033) (lf 598033)) (node (lf 1400875) (lf 1135006071070359604) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 9298077843139431333934) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 1022425978070679588) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3342661) (lf 1140973581) (lf 1140973581)) (node (lf 7583703081) (lf 1144031962157006934) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 9150620990736868098106) (lf 1712209) (lf 1712209)) (node (lf 2056363) (lf 140754334302278) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 3441009) (lf 5973155865) (lf 5973155865)) (node (lf 8120639529) (lf 963865983540641820) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 9372081014206750490710) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 8191210130727875624974) (lf 974965) (lf 974965))) (node (node (lf 999903581619568790) (lf 125353386082332) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1441185969377509408) (lf 1080990361923141660) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1576329145188302934) (lf 1022408384810631188) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 141303956185305) (lf 8560289137286418513952) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 286731) (lf 1153060609606975724) (lf 1153029268558086192) (lf 286731)) (node (lf 99517413499043) (lf 810742499852582956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 14966988961) (lf 1022424877619511318) (lf 14966988961) (lf 14966988961))) (node (node (lf 1006739467) (lf 3227927) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 1026932871938015237) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827885064449117683724) (lf 8486466143189543338036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454227529) (lf 140752723427366) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7674638256168252850316) (lf 3293521) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 1144039658134208517) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 1080976068271882316) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 1044959923018727518) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627467) (lf 3473789) (lf 12550627467) (lf 12550627467)) (node (lf 483381) (lf 927843783054671900) (lf 483381) (lf 483381)) (node (lf 1549304248486510664) (lf 9298276037806919712880) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9224480056518695862450) (lf 8560009907512451268628) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597603) (lf 9445881521099734106334) (lf 1153035866567475262) (lf 1597603)) (node (lf 127005338443943) (lf 1135001673158066220) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 8486466138791496826924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153043564894748832) (lf 1022424877887946778) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 1155085) (lf 3260709) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 113258758094926) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 9372080995515052818484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388489) (lf 1022435875017654328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 1144046255204073477) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482329) (lf 1026933971449757774) (lf 16443482329) (lf 16443482329)) (node (lf 16175194287) (lf 7231916387398939181068) (lf 16175194287) (lf 16175194287))) (node (node (lf 51129505521677) (lf 139646903238663) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389042221) (lf 1135019264605519900) (lf 8389042221) (lf 8389042221)) (node (lf 16711885001) (lf 1022431474018287628) (lf 16711885001) (lf 16711885001)) (node (lf 16443547829) (lf 1153009475603660822) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1171591) (lf 3195139) (lf 1153049062854688862) (lf 1171591)) (node (lf 7046832169) (lf 837768495797583924) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 9298276000423524368428) (lf 14027399367) (lf 14027399367)) (node (lf 107598382910851810972958756) (lf 1022431475360464928) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9961448974183116652550) (lf 3309881) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 1026938371710943318) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 8855401027962940342330) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958125) (lf 1130522266879852612) (lf 1958125) (lf 1958125))) (node (node (lf 14429642899) (lf 3424615) (lf 14429642899) (lf 14429642899)) (node (lf 12013854871) (lf 963864884028997660) (lf 12013854871) (lf 12013854871)) (node (lf 48934106587207) (lf 1135024762163773526) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419347121) (lf 1153003977508569102) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403111055) (lf 113254932381701) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 1144031961552699420) (lf 2089151) (lf 2089151)) (node (lf 1567303803656044572) (lf 1022425976594284558) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 16577781975) (lf 1153025968949411872) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1187975) (lf 3260685) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 963872583764852794) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 9298122879135705120814) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 1022438072698765348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731789) (lf 3260743) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 136348368306266) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396576851988690042896) (lf 9372026955618059157562) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584194661) (lf 1022438075651555408) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877015) (lf 3359091) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 1080959575597105180) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 1135043453861691482) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 1153030365788028942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 131948911755269) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1117024657037197340) (lf 13624713411) (lf 13624713411)) (node (lf 1827031) (lf 1022424877485293588) (lf 1827031) (lf 1827031)) (node (lf 9445854497302812360920) (lf 8191210142822503530532) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 1153035865627951152) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 963864887183458348) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 837764094731173932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14832836769) (lf 1022435872735952918) (lf 14832836769) (lf 14832836769))) (node (node (lf 2885902347) (lf 3162395) (lf 2885902347) (lf 2885902347)) (node (lf 97318390243469) (lf 1035940073541779532) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 8855464075059188760628) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 1022425978875985968) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570207763) (lf 3473751) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 1080990361923141639) (lf 1466515) (lf 1466515)) (node (lf 1761491) (lf 9150611993433217990732) (lf 1761491) (lf 1761491)) (node (lf 7584211047) (lf 140754334580840) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214830107) (lf 3408255) (lf 2214830107) (lf 2214830107)) (node (lf 3959857197) (lf 1035930175722176540) (lf 3959857197) (lf 3959857197)) (node (lf 12691900403601495359512) (lf 1022395190134030348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131061) (lf 1153018271562596372) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 172037) (lf 9408965512754617893054) (lf 1153049061109858372) (lf 172037)) (node (lf 15503515811) (lf 927837185984806917) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 1135001672419590188) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1022438072027676698) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 1080977167783411717) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 8412634134196832010298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 140752723574840) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182836931263069331460) (lf 3162463) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002839869819446395028) (lf 1135043454465704056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449493) (lf 1135020364117262414) (lf 16443449493) (lf 16443449493)) (node (lf 17114718415) (lf 1153018271025725452) (lf 17114718415) (lf 17114718415))) (node (node (lf 6241361941) (lf 95666437472284) (lf 6241361941) (lf 6241361941)) (node (lf 4228341807) (lf 1026933971449659420) (lf 4228341807) (lf 4228341807)) (node (lf 52233044189211) (lf 1044959917515800588) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147495) (lf 8560009910810986151962) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 139271) (lf 3514795) (lf 139271) (lf 139271)) (node (lf 12416524455) (lf 98964972716084) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 7527109347266800336942) (lf 14564270277) (lf 14564270277)) (node (lf 128108474179749) (lf 1044959918857977888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593105863866925062) (lf 3440961) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 1080981567239487574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 1026922976333479994) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941675) (lf 140752723673156) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 3309929) (lf 2214797335) (lf 2214797335)) (node (lf 855785096216887446) (lf 1080958476085461020) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 9371972927815693402198) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 1153009475066789902) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966546575) (lf 117656804573212) (lf 14966546575) (lf 14966546575)) (node (lf 516129) (lf 136347495645212) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 1022439170734014478) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077785) (lf 7969885240535582031904) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1187973) (lf 3244303) (lf 1187973) (lf 1187973)) (node (lf 11611234443) (lf 1035930177937129530) (lf 11611234443) (lf 11611234443)) (node (lf 927853687049044106) (lf 9298239972726016966702) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394310) (lf 140754334023716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 3391821) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 139647037456474) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226405969936) (lf 7896134317226884448332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389501029) (lf 140752723771472) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 837768490630152220) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068487) (lf 9298194966416557129828) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007251) (lf 8560280120191559106574) (lf 2007251) (lf 2007251))) (node (node (lf 2617548835) (lf 136347495137285) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1144050653250650140) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 1022438071625023508) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445854497302006923448) (lf 8191147093527231856678) (lf 9445854497302006923448) (lf 9445854497302006923448)))))) (node (node (node (node (node (lf 155653) (lf 1007675) (lf 8191183127821809025072) (lf 155653)) (node (lf 1351717) (lf 138547391594524) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 9297942734051098345516) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 14967087313) (lf 1130488178931875862) (lf 14967087313) (lf 14967087313))) (node (node (lf 1384593) (lf 3195157) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 1144016568860000314) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 8412553066105004310580) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3440975) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 1080989263955099748) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448465) (lf 9150512914241415659596) (lf 14027448465) (lf 14027448465)) (node (lf 7315497005) (lf 1130531064315183192) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840795) (lf 1026919677798285340) (lf 3959840795) (lf 3959840795)) (node (lf 9076798002144061571222) (lf 9372063007504822370404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 7969669061156398088212) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204359) (lf 14093884496544902398014) (lf 1153043562209460272) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1035922481221517356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 9297996777246626889772) (lf 127007486189767) (lf 127007486189767)) (node (lf 14564335777) (lf 140754333909014) (lf 14564335777) (lf 14564335777))) (node (node (lf 13624254603) (lf 3211553) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 1135019264605519877) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9150620987438333214772) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608659625) (lf 1044959919931719728) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 3277145) (lf 14161191059) (lf 14161191059)) (node (lf 3825639445) (lf 1135033558256893957) (lf 3825639445) (lf 3825639445)) (node (lf 14832836819) (lf 9298276018015710412876) (lf 14832836819) (lf 14832836819)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759))) (node (node (lf 1946378253) (lf 98964972404743) (lf 1946378253) (lf 1946378253)) (node (lf 434221) (lf 927853678659469340) (lf 434221) (lf 434221)) (node (lf 16711885015) (lf 1022407284762116108) (lf 16711885015) (lf 16711885015)) (node (lf 16712114405) (lf 1153030366190682132) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1351813) (lf 17249067249) (lf 8560280156475442823248) (lf 1351813)) (node (lf 3288670247) (lf 1080959577006932014) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9371972904725949218860) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1022407286104293408) (lf 1859779) (lf 1859779))) (node (node (lf 112711552868493) (lf 3260715) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 1135020364855738446) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 7896134307331279798330) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579047833768) (lf 999903577525436478) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 1144052852743716988) (lf 12819308711) (lf 12819308711)) (node (lf 1098999269854691524) (lf 9371972923417646891086) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13577312605488510992464) (lf 8560280119092047478796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14966595739) (lf 102258473926661) (lf 14966595739) (lf 14966595739)) (node (lf 1564859) (lf 1144027563506122780) (lf 1564859) (lf 1564859)) (node (lf 104576584816600607743361050) (lf 1022401787338113038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114800375) (lf 8117360113933724549152) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 598021) (lf 3227913) (lf 598021) (lf 598021)) (node (lf 12416589993) (lf 1116991672560844852) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 9297996778346138517550) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074083391570215076) (lf 1022418281489170468) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13892968591) (lf 3227973) (lf 13892968591) (lf 13892968591)) (node (lf 7583703087) (lf 1135024762768031830) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 8486529196882861523002) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859787) (lf 1022439174492110918) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 3285391) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 837765192095219740) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215151126) (lf 9298239994716249522262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464107209818288) (lf 8560081961807954444302) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966841487) (lf 125351036682245) (lf 14966841487) (lf 14966841487)) (node (lf 466977) (lf 1117018059967332380) (lf 466977) (lf 466977)) (node (lf 69825364451407) (lf 1022401787740766228) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905775456441) (lf 1153035864554209312) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 155655) (lf 2072701) (lf 1153025970023153712) (lf 155655)) (node (lf 88255274378863047984037892) (lf 139646903238684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 8412526040109193527340) (lf 15369576645) (lf 15369576645)) (node (lf 17248805081) (lf 1022408384944848918) (lf 17248805081) (lf 17248805081))) (node (node (lf 1646761) (lf 3326229) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 963882476215304197) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625468941) (lf 7896125296833490157620) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528037642343) (lf 1022438072832983078) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3211601) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 1135032458745249797) (lf 3959840787) (lf 3959840787)) (node (lf 14027432081) (lf 8855401037858544992332) (lf 14027432081) (lf 14027432081)) (node (lf 16175177901) (lf 1022439175968505948) (lf 16175177901) (lf 16175177901))) (node (node (lf 10404369013426366930962) (lf 3391869) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004372998078618) (lf 1135006070465789980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 9298276032309361573990) (lf 1777753) (lf 1777753)) (node (lf 1859795) (lf 7674566191972782178324) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597579) (lf 141304358953183) (lf 8191345261806441168952) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1116987274514333740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 927836087278747692) (lf 127008023044291) (lf 127008023044291)) (node (lf 999920078052524192) (lf 1022413882771505178) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 11476885643) (lf 3178789) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 963883578881130574) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9298239976024551850036) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 1022424879901212728) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013756563) (lf 3391835) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 1144040758250029158) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832787605) (lf 8855401038958056620110) (lf 14832787605) (lf 14832787605)) (node (lf 16175194343) (lf 8117288045344570212364) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214830101) (lf 126452897726469) (lf 2214830101) (lf 2214830101)) (node (lf 1024045) (lf 1035940071326973980) (lf 1024045) (lf 1024045)) (node (lf 1777865) (lf 1022421578413490188) (lf 1777865) (lf 1777865)) (node (lf 2072821) (lf 1153043560330412052) (lf 2072821) (lf 2072821)))) (node (node (node (lf 188423) (lf 17249018097) (lf 8560289170271767347292) (lf 188423)) (node (lf 3825541157) (lf 1135002772669693998) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 9150666019036560490540) (lf 7047094345) (lf 7047094345)) (node (lf 64328208785445) (lf 1022421579755667488) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 918828891648401540) (lf 3457327) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105904783) (lf 117656670388310) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 9371873833230728282170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 1022425980218163268) (lf 909387) (lf 909387))) (node (node (lf 1253527) (lf 3457381) (lf 1253527) (lf 1253527)) (node (lf 16577405095) (lf 837764092583575580) (lf 16577405095) (lf 16577405095)) (node (lf 1098999269451923604) (lf 9372062995410194464846) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419363537) (lf 5903624714399380570126) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819112079) (lf 112155286536197) (lf 12819112079) (lf 12819112079)) (node (lf 17114325179) (lf 1080981565829988380) (lf 17114325179) (lf 17114325179)) (node (lf 51133398229021) (lf 1022413881966198798) (lf 51133398229021) (lf 51133398229021)) (node (lf 17114783975) (lf 1153022670414479392) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335897) (lf 3178765) (lf 335897) (lf 335897)) (node (lf 3154485291) (lf 1135006071204577332) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 7896134300734210031662) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798886) (lf 1022431475628900388) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3162439) (lf 2214731791) (lf 2214731791)) (node (lf 7583703057) (lf 125353251864666) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 9298194943326812946490) (lf 62127843434573) (lf 62127843434573)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 3457393) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 95663551791132) (lf 8120639513) (lf 8120639513)) (node (lf 122610110881991) (lf 1035953265466703962) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547))) (node (node (lf 999903581619568782) (lf 126450682527749) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1597507) (lf 1117019159478976540) (lf 1597507) (lf 1597507)) (node (lf 1576329145188302926) (lf 1022413882368851988) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 141303956185273) (lf 1153043561135718432) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 548875) (lf 1153060609606975708) (lf 8191246178216592326704) (lf 548875)) (node (lf 125905692565667) (lf 837764097751072812) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 7527109346167288709164) (lf 56630151028807) (lf 56630151028807)) (node (lf 17248805025) (lf 1022425977131155478) (lf 17248805025) (lf 17248805025))) (node (node (lf 1812045835) (lf 3277079) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 1026932874152804428) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 9298122882434240004148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227497) (lf 140754334040102) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1144039658604183652) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 1117004865827717196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980484301) (lf 140752723886174) (lf 16980484301) (lf 16980484301))) (node (node (lf 102264984453258) (lf 3506557) (lf 102264984453258) (lf 102264984453258)) (node (lf 483373) (lf 963872580610506780) (lf 483373) (lf 483373)) (node (lf 1549287205854838808) (lf 9372081028500401651824) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2007157) (lf 1153009475469443092) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106302) (lf 8191345265104976052286) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 1144008872278605868) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 9298122878036193493036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153042465383121056) (lf 1022425977399590938) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 42334217805837) (lf 3309861) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 1026933971449659397) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 7600977394952135344186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 1022438074040942648) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3195229) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 1144046255673950320) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832836757) (lf 1035941170838716494) (lf 14832836757) (lf 14832836757)) (node (lf 17114718439) (lf 7674638245168773726220) (lf 17114718439) (lf 17114718439))) (node (node (lf 6241394717) (lf 94560953008133) (lf 6241394717) (lf 6241394717)) (node (lf 8389042205) (lf 1144026463994478620) (lf 8389042205) (lf 8389042205)) (node (lf 16711884953) (lf 1022435872064864268) (lf 16711884953) (lf 16711884953)) (node (lf 2007221) (lf 1153018271696814102) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 7046897705) (lf 918833288956182580) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 9372080991117006307372) (lf 14564270279) (lf 14564270279)) (node (lf 107598678058756990325784612) (lf 1022435873407041568) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9961593089371192508422) (lf 3326265) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651750) (lf 1026938371845161046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 9150548933142830039098) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941731) (lf 1022438074846249028) (lf 1941731) (lf 1941731))) (node (node (lf 1761431) (lf 3457383) (lf 1761431) (lf 1761431)) (node (lf 12819161239) (lf 94564040146972) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721031) (lf 8486529212276024311894) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057660081) (lf 1153006176531857422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819062935) (lf 113258757996572) (lf 12819062935) (lf 12819062935)) (node (lf 17114325167) (lf 125351037190172) (lf 17114325167) (lf 17114325167)) (node (lf 1567320846287601692) (lf 1022431474152505358) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 2023655) (lf 8560172043696106668064) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1253511) (lf 3326221) (lf 1253511) (lf 1253511)) (node (lf 11745468587) (lf 1026922976333217797) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1135002771931217966) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 1022439172210409508) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 3293511) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 138546787336197) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 9298276008120105762874) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389533805) (lf 1022439175163199568) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780629) (lf 3391859) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 1116988373152940060) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 1144050653250650202) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 8117504219226196017166) (lf 2023669) (lf 2023669))) (node (node (lf 1297054836503805968) (lf 131950321729564) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624729795) (lf 1135039055815114780) (lf 13624729795) (lf 13624729795)) (node (lf 17114587343) (lf 1022425976996937748) (lf 17114587343) (lf 17114587343)) (node (lf 9445854497302812360888) (lf 1153029267752779812) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1138821) (lf 69826975096895) (lf 1153040263674527792) (lf 1138821)) (node (lf 125906229502117) (lf 94566926204972) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8412553061706957799468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248788689) (lf 1022438071759241238) (lf 17248788689) (lf 17248788689))) (node (node (lf 5033385995) (lf 3195163) (lf 5033385995) (lf 5033385995)) (node (lf 130304007577765) (lf 1080976069681348684) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849541) (lf 9150611980239078457396) (lf 121509793849541) (lf 121509793849541)) (node (lf 108807751456828358694338600) (lf 1022431476434206768) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1080990363466727526) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 9298185946023162839116) (lf 1728707) (lf 1728707)) (node (lf 8523751535) (lf 5903597691702104670220) (lf 8523751535) (lf 8523751535))) (node (node (lf 51129505521691) (lf 3441023) (lf 51129505521691) (lf 51129505521691)) (node (lf 3959857181) (lf 1080966172666970140) (lf 3959857181) (lf 3959857181)) (node (lf 1549304248486395928) (lf 1022398488668962828) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8389566565) (lf 8191210134026410508308) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 303109) (lf 141304359002361) (lf 8117504250012521594950) (lf 303109)) (node (lf 15503581351) (lf 963865986695086126) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 8486529189186280128556) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 1022439171539320858) (lf 811075) (lf 811075))) (node (node (lf 81000834017453136196747268) (lf 3227943) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34637770711055) (lf 1080977169192976462) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 8855355991966666555450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 140754334187576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268876947) (lf 3244383) (lf 10268876947) (lf 10268876947)) (node (lf 1098977826827436180) (lf 1135043453861691399) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443482309) (lf 8486529207877977800782) (lf 16443482309) (lf 16443482309)) (node (lf 17114718383) (lf 8191210129628363997196) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241361933) (lf 95666571690012) (lf 6241361933) (lf 6241361933)) (node (lf 8523341883) (lf 1035941170838618140) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 140752723214348) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147479) (lf 8117360110635189665818) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204807) (lf 3547567) (lf 204807) (lf 204807)) (node (lf 15637749927) (lf 1026919680013271092) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 7600896323561772761134) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 140752723378208) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745239183) (lf 3473729) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 1080981567373705302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 1080966172667232314) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958115) (lf 140754334285892) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 3359083) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270054) (lf 1116987273641295900) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65426915254295) (lf 8855473100950141190230) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419117745) (lf 1153011674090078222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14966841499) (lf 6040027141) (lf 14966841499) (lf 14966841499)) (node (lf 4228325425) (lf 138546787336220) (lf 4228325425) (lf 4228325425)) (node (lf 16980353229) (lf 1044959917650018318) (lf 16980353229) (lf 16980353229)) (node (lf 66527500640313) (lf 1153030366995988512) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253509) (lf 3260687) (lf 1253509) (lf 1253509)) (node (lf 11745452195) (lf 1080966174076698682) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 1022413883576811558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 3440973) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1035953267547095140) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448525) (lf 927853679464792140) (lf 14027448525) (lf 14027448525)) (node (lf 7315693645) (lf 140754334384208) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563942553) (lf 3375481) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 918833285130780700) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976533143) (lf 9371981942711529554020) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 1153042460416114702) (lf 2007219) (lf 2007219))) (node (node (lf 3422871587) (lf 136348368306204) (lf 3422871587) (lf 3422871587)) (node (lf 55530505150531) (lf 1144052852273938460) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967038159) (lf 1022439171136667668) (lf 14967038159) (lf 14967038159)) (node (lf 9445854496202495295672) (lf 8560081975002093977638) (lf 9445854496202495295672) (lf 9445854496202495295672)))))) (node (node (node (node (node (lf 286725) (lf 2072827) (lf 1153022671488221232) (lf 286725)) (node (lf 55528357437477) (lf 138546786828295) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758931139) (lf 9371729710346070769708) (lf 13758931139) (lf 13758931139)) (node (lf 17248805085) (lf 1022405086409916438) (lf 17248805085) (lf 17248805085))) (node (node (lf 1646737) (lf 3227925) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 927853678659469317) (lf 1417261) (lf 1417261)) (node (lf 59929625501773) (lf 8855274923874838855732) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129454243941) (lf 1022431475763118118) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 3457359) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 1117018059967332357) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 9298086866831360507980) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177957) (lf 140752723837016) (lf 16175177957) (lf 16175177957))) (node (node (lf 50031738707979) (lf 3187075) (lf 50031738707979) (lf 50031738707979)) (node (lf 3959775259) (lf 1035926877187244060) (lf 3959775259) (lf 3959775259)) (node (lf 9076770979996205891734) (lf 9372081021903331885156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056419) (lf 6493947549655459119124) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335431) (lf 14093884496544365527102) (lf 1153049059767681072) (lf 1335431)) (node (lf 1368103) (lf 1080958477495304236) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9371783753541599313964) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248755873) (lf 1022405086678351898) (lf 17248755873) (lf 17248755873))) (node (node (lf 10403045515) (lf 3244321) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280693907596) (lf 1135019265209892940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 9298194940028278063156) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 140752723509296) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403111059) (lf 3293529) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1135033558861054054) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 963883575995449422) (lf 14564352197) (lf 14564352197)) (node (lf 8523735119) (lf 8117234002149041668108) (lf 8523735119) (lf 8523735119))) (node (node (lf 51129237069837) (lf 113258757996549) (lf 51129237069837) (lf 51129237069837)) (node (lf 434205) (lf 963882476215304220) (lf 434205) (lf 434205)) (node (lf 14564384921) (lf 1022408384273760268) (lf 14564384921) (lf 14564384921)) (node (lf 2040053) (lf 8560226080294565445652) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1613957) (lf 141304224751857) (lf 1153043564356943952) (lf 1613957)) (node (lf 3825541159) (lf 1116988373152940039) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 8855473077860397006892) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1022408385615937568) (lf 1859747) (lf 1859747))) (node (node (lf 774698310208405636) (lf 3457325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 1144027563506122757) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 927843783860142138) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052578913616040) (lf 1130525565012131902) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1252013892092182534) (lf 3375461) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308695) (lf 1144052852877934716) (lf 12819308695) (lf 12819308695)) (node (lf 990910679371776148) (lf 9298194954321929224270) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13577312605488510992432) (lf 1153042460281896972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805764239) (lf 102263507337244) (lf 10805764239) (lf 10805764239)) (node (lf 17114325179) (lf 117653784674332) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825607806998102042) (lf 1022405085873045518) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 8191147090228696973344) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 204817) (lf 3260681) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 1116991671687872519) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9371783754641110941742) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1022421580024102948) (lf 1892455) (lf 1892455))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 1144031961552699397) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092566125265038) (lf 9298185936127558189114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859755) (lf 1044959921408114758) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 3375473) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 918829986595848220) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 9298276023513268551766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445818464106941382832) (lf 1153018271159943182) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 855771900466610318) (lf 125353251864604) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 401441) (lf 1135032458745249820) (lf 401441) (lf 401441)) (node (lf 69825364418639) (lf 1022405086275698708) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775325369) (lf 1153040262600785952) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 548871) (lf 14020088513050675347548) (lf 7674728336952530599984) (lf 548871)) (node (lf 88255274414891845003001860) (lf 139647037456412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 8855247897879028072492) (lf 15369609413) (lf 15369609413)) (node (lf 14967054497) (lf 1022413882503069718) (lf 14967054497) (lf 14967054497))) (node (node (lf 7379454317793767374980) (lf 3162391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288702989) (lf 963882479369502796) (lf 3288702989) (lf 3288702989)) (node (lf 100344827939109294114947140) (lf 9298077846437966217268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500754985) (lf 1022439172344627238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027071633) (lf 3244369) (lf 14027071633) (lf 14027071633)) (node (lf 1482931) (lf 1135032459349426276) (lf 1482931) (lf 1482931)) (node (lf 132505178579089) (lf 9298122895628379537484) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484325) (lf 1044959922884509788) (lf 16980484325) (lf 16980484325))) (node (node (lf 10404369013426366930954) (lf 3416479) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1126002723126591642) (lf 1144013269854748700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426882121) (lf 9372063008604333998182) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 7969714097152671875092) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 141304358953151) (lf 8191246185913173721150) (lf 1335443)) (node (lf 10847144907794660253702) (lf 1135001672419213317) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023109831) (lf 9298086849239174463532) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153043565163249824) (lf 1022418280818081818) (lf 1153043565163249824) (lf 1153043565163249824))) (node (node (lf 13624369291) (lf 3195173) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349415) (lf 963883579015348302) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 9372026952319524274228) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 1022425979412856888) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3440987) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 1135039055815114757) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 9150548944137946316878) (lf 14161584277) (lf 14161584277)) (node (lf 17114734831) (lf 8560009903114404757516) (lf 17114734831) (lf 17114734831))) (node (node (lf 51129505521685) (lf 131950455947269) (lf 51129505521685) (lf 51129505521685)) (node (lf 1024029) (lf 1080976068271767580) (lf 1024029) (lf 1024029)) (node (lf 2040025) (lf 1022424876948422668) (lf 2040025) (lf 2040025)) (node (lf 16980549813) (lf 1153049057888632852) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 319495) (lf 1157564759124410608) (lf 1153043565162250332) (lf 319495)) (node (lf 7046766629) (lf 1144009971790233646) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 9298239971626505338924) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 1022424878290599968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3309873) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 117656804606038) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 963872580879171642) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 614443) (lf 1022431477776384068) (lf 614443) (lf 614443))) (node (node (lf 1237139) (lf 3359079) (lf 1237139) (lf 1237139)) (node (lf 16577405079) (lf 918828887084204060) (lf 16577405079) (lf 16577405079)) (node (lf 1098999269854576788) (lf 9372081009808703979598) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303419363505) (lf 8559955861018387841038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14966595727) (lf 112159112134684) (lf 14966595727) (lf 14966595727)) (node (lf 1564847) (lf 1117010363385823260) (lf 1564847) (lf 1564847)) (node (lf 68725718605853) (lf 1022418280012775438) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114783959) (lf 7674701306558673305632) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598041) (lf 3195149) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 1144013270325116980) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 8486430111093989425198) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563297027211302) (lf 1022435873675477028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473615) (lf 3211591) (lf 3288473615) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 126452763508826) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418129) (lf 9150666026733141884986) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023323630321834) (lf 1130522267685158992) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780631) (lf 3482023) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 1026916379263352860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653084887) (lf 1135033558256894042) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 1153029266276384782) (lf 974931) (lf 974931))) (node (node (lf 999903581619536014) (lf 126450682527751) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4765294659) (lf 1135033558256893980) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 1022418280415428628) (lf 14967038159) (lf 14967038159)) (node (lf 141303956054201) (lf 1153049058693939232) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 286739) (lf 1153060609606910172) (lf 1153030368069730352) (lf 286739)) (node (lf 125906229436579) (lf 918828890909671468) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834057990211) (lf 7600896322462261133356) (lf 47834057990211) (lf 47834057990211)) (node (lf 14832836817) (lf 1022431474689376278) (lf 14832836817) (lf 14832836817))) (node (node (lf 1812062219) (lf 3293463) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 1026932874287022156) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1135006070466101300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738601) (lf 1022418282294476848) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 1144039658738401380) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 140754334498910) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143888236565) (lf 3359103) (lf 18143888236565) (lf 18143888236565)) (node (lf 483357) (lf 102260621656092) (lf 483357) (lf 483357)) (node (lf 1549304248486510616) (lf 9372081032898448162936) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389599349) (lf 8117360107336654782484) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 1153043563148984382) (lf 1089541)) (node (lf 11745419427) (lf 810743599364210734) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 1026915279752085548) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 1022431474957811738) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3326245) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 1026933973664432206) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 7896125300132025040954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 1022439173552586808) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182728842672787832836) (lf 3244381) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098979476296319140) (lf 1144046255808168048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443449541) (lf 1080977167783510094) (lf 16443449541) (lf 16443449541)) (node (lf 16040911055) (lf 8117360102938608271372) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946329101) (lf 94566925828124) (lf 1946329101) (lf 1946329101)) (node (lf 8388976669) (lf 963883575726948380) (lf 8388976669) (lf 8388976669)) (node (lf 16711885001) (lf 1022438071088152588) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 1153035863883120662) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3326211) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 927840488345157684) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 8855247898978539700270) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076771388835266596) (lf 1022438072430329888) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723237347941498886) (lf 3350935) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 1035945570965700694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945487) (lf 9298122885732774887482) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056429) (lf 1022439174357893188) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (node (lf 16577454231) (lf 1026915279751708700) (lf 16577454231) (lf 16577454231)) (node (lf 52232775720983) (lf 9150611998930776129622) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314385) (lf 7674566188674247294990) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14966546583) (lf 117653515763717) (lf 14966546583) (lf 14966546583)) (node (lf 516153) (lf 126450683035676) (lf 516153) (lf 516153)) (node (lf 1810637) (lf 1022435872199081998) (lf 1810637) (lf 1810637)) (node (lf 2023639) (lf 1153029267484344352) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1384583) (lf 3162383) (lf 1384583) (lf 1384583)) (node (lf 11611234467) (lf 1026922978548154426) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 8855473078959908634670) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 1044959919126413348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3342663) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 138547391594586) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226540220432) (lf 9372062984415078187066) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584194637) (lf 1130525566220091472) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393365) (lf 3424627) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 1135002771930857500) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 1144052852273938522) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 1153035863346249742) (lf 2056437) (lf 2056437))) (node (node (lf 1319065) (lf 131948911755271) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 1144046255204073500) (lf 14161600707) (lf 14161600707)) (node (lf 1827023) (lf 1022431474555158548) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812229816) (lf 1153043561404153892) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 8560280138883256778800) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1026915281966759980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 8486340038001930223660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832771233) (lf 1022439171270885398) (lf 14832771233) (lf 14832771233))) (node (node (lf 9597722763) (lf 3244315) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 1117004866700378188) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 9298185932829023305780) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487591464) (lf 1022435874480783408) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10134659219) (lf 3178841) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1117019159478976517) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 8855473095452583051340) (lf 1728659) (lf 1728659)) (node (lf 7584211023) (lf 7674485122781442850828) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944730714125) (lf 3473791) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389091381) (lf 1116994970222805020) (lf 8389091381) (lf 8389091381)) (node (lf 1777879) (lf 1022399588180606988) (lf 1777879) (lf 1777879)) (node (lf 8389566517) (lf 1153025968144105492) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 565253) (lf 141304359002353) (lf 1153035867104346182) (lf 565253)) (node (lf 8486285992611741450374) (lf 963865986829303854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 8855464070661142249516) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 1130525562596212762) (lf 811043) (lf 811043))) (node (node (lf 81000834017453136398098436) (lf 3260711) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169894) (lf 1117005966212005966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 9150503897146556252218) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 1022424880303865918) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12147925139) (lf 3277151) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296204436) (lf 1144050653720461432) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832672917) (lf 8855464089352839921742) (lf 14832672917) (lf 14832672917)) (node (lf 16040714415) (lf 1153029266142167052) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805797015) (lf 98959536390149) (lf 10805797015) (lf 10805797015)) (node (lf 8523341871) (lf 1080977167783411740) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 140754333827084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800679) (lf 1153018271965249562) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335879) (lf 3383707) (lf 335879) (lf 335879)) (node (lf 11879653541) (lf 1026919677798285319) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 7896044228741662457902) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 140754333990944) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13892722831) (lf 3522881) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 1117010364258517078) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1116994970223067194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056431) (lf 1022431477910601798) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 3391851) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270038) (lf 1135001672419213340) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445818464107210014928) (lf 7969741115451901263886) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12819030159) (lf 8926216220) (lf 12819030159) (lf 12819030159)) (node (lf 4228325409) (lf 139646433181724) (lf 4228325409) (lf 4228325409)) (node (lf 1826911) (lf 140752723230734) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 7969930276531855818784) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1384581) (lf 3293455) (lf 1384581) (lf 1384581)) (node (lf 12550791339) (lf 1116994971095728186) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 9298276001523035996206) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 1022418281623388198) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731956877) (lf 3457357) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 1035953267681312868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 8412643151291691417676) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315693613) (lf 1022438076188426328) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139161) (lf 3408249) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 927840484519739420) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804116066455) (lf 9298240002412830916708) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 1153043559927758862) (lf 2056439) (lf 2056439))) (node (node (lf 11208532131) (lf 136347495137287) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 783720899202629676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587351) (lf 1044959918052671508) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 1153018272770555942) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 548869) (lf 2089211) (lf 8191210149419573297200) (lf 548869)) (node (lf 55528894341157) (lf 138547525812252) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 6862999537914772619308) (lf 15369543875) (lf 15369543875)) (node (lf 14967087265) (lf 1130491477466808342) (lf 14967087265) (lf 14967087265))) (node (node (lf 1384601) (lf 3277077) (lf 1384601) (lf 1384601)) (node (lf 26941055131661) (lf 927853682350473292) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 9150422829054728552500) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755045) (lf 1022435873809694758) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3490127) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1117018060839911524) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 963882476483821644) (lf 14027432137) (lf 14027432137)) (node (lf 16980517101) (lf 140754334449752) (lf 16980517101) (lf 16980517101))) (node (node (lf 10404224881745549475850) (lf 3219847) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576115739) (lf 1080962874132037660) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 9298240003512342544486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056403) (lf 6493974571253223391252) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 8191210153817619808312) (lf 1204363)) (node (lf 10846892702916925472774) (lf 1080958476085460999) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 7896125292435443646508) (lf 118211393151171) (lf 118211393151171)) (node (lf 17248690337) (lf 1022407285701640218) (lf 17248690337) (lf 17248690337))) (node (node (lf 11476787339) (lf 3277089) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1144026463994478597) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 9371981916323250487348) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404873) (lf 140754334122032) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 3342681) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 1135033558995271782) (lf 3557072917) (lf 3557072917)) (node (lf 14564352149) (lf 8412679181188222074958) (lf 14564352149) (lf 14564352149)) (node (lf 8523735087) (lf 8559955859918876213260) (lf 8523735087) (lf 8523735087))) (node (node (lf 6241361947) (lf 125353386082309) (lf 6241361947) (lf 6241361947)) (node (lf 1024053) (lf 112156226453532) (lf 1024053) (lf 1024053)) (node (lf 136903762043081) (lf 1022413881831981068) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114357) (lf 1153035863748902932) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1105927) (lf 17249050873) (lf 1153049061915164752) (lf 1105927)) (node (lf 7046766631) (lf 1135002771930857477) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9298194935630231552044) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1022413883174158368) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3359023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1144027563976278094) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 8855364999165921312826) (lf 52232104501263) (lf 52232104501263)) (node (lf 909421) (lf 1044959920871243838) (lf 909421) (lf 909421))) (node (node (lf 10256777027746147745798) (lf 3391845) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 783720896249823260) (lf 16577454265) (lf 16577454265)) (node (lf 1098999269854691476) (lf 9371981930616901648462) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 111225344864161882050265136) (lf 1153043559793541132) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12819112087) (lf 102258473926663) (lf 12819112087) (lf 12819112087)) (node (lf 12819325103) (lf 1026938369496236060) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 1022407284896333838) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 1153018272367902752) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 335889) (lf 3293449) (lf 335889) (lf 335889)) (node (lf 15637881001) (lf 1135006070465789957) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 8855355985369596788782) (lf 5302231115) (lf 5302231115)) (node (lf 57731273252903) (lf 1022424878559035428) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3293509) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 1144031962022789206) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 9371972912422530613306) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056395) (lf 140752723689542) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 3408241) (lf 5972959257) (lf 5972959257)) (node (lf 8120639541) (lf 927837185984806940) (lf 8120639541) (lf 8120639541)) (node (lf 122610110882003) (lf 9372062999808240975958) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445818463007429755056) (lf 1153022669206519822) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 999887088542466190) (lf 125351036682247) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 3825606689) (lf 1144039658134208540) (lf 3825606689) (lf 3825606689)) (node (lf 1576312102422495310) (lf 1022407285298987028) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 136905641238713) (lf 8560280130087163756576) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 155659) (lf 9445872513900345131228) (lf 8117450194722365145136) (lf 155659)) (node (lf 88255274414894044227608580) (lf 783720902088310828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248805073) (lf 1022418280549646358) (lf 17248805073) (lf 17248805073))) (node (node (lf 1138699) (lf 3211543) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 112159112249420) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 9298086853637220974644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642341) (lf 1044959919260631078) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027202705) (lf 3260753) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1135032459483644004) (lf 12550840499) (lf 12550840499)) (node (lf 16174948553) (lf 1026932871938129996) (lf 16174948553) (lf 16174948553)) (node (lf 15906676941) (lf 140752723869788) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627475) (lf 3441021) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 918836583665713180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882073) (lf 9372081023002843512934) (lf 66526426882073) (lf 66526426882073)) (node (lf 1728691) (lf 8117288049742616723476) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 141304358887615) (lf 1153030369009254462) (lf 1597587)) (node (lf 11745435815) (lf 1135001673023848492) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 8412679162496524402732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153043565163184288) (lf 1022421579353014298) (lf 1153043565163184288) (lf 1153043565163184288))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 113258623877198) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306960629901) (lf 9298276004821570879540) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 1022431476971077688) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1135039056419192944) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836805) (lf 9298122896727891165262) (lf 14832836805) (lf 14832836805)) (node (lf 16175194319) (lf 8560027917512914272268) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214830093) (lf 138547525812229) (lf 2214830093) (lf 2214830093)) (node (lf 3557138461) (lf 1117004865827602460) (lf 3557138461) (lf 3557138461)) (node (lf 1777817) (lf 1022425976460066828) (lf 1777817) (lf 1777817)) (node (lf 2007269) (lf 7969714098252183502870) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3162371) (lf 1153049062720471132) (lf 581639)) (node (lf 3825606697) (lf 837768495663366196) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 9372026947921477763116) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 1022425977802244128) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863553039) (lf 3277113) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458745999) (lf 1026938369496236037) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609573945543) (lf 8412679170193105797178) (lf 122609573945543) (lf 122609573945543)) (node (lf 109412288176133264657432618) (lf 1022435875822960708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (node (lf 12819259543) (lf 927836086473162780) (lf 12819259543) (lf 12819259543)) (node (lf 1761367) (lf 1117010363385856086) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 1153002877996924942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966841505) (lf 112159246352412) (lf 14966841505) (lf 14966841505)) (node (lf 17114325167) (lf 1135024762163740700) (lf 17114325167) (lf 17114325167)) (node (lf 68725718491165) (lf 1022424877082640398) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089207) (lf 8191210140623480274976) (lf 2089207) (lf 2089207)))) (node (node (node (lf 79791760605869320014184452) (lf 3244301) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1144013270459334708) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 9298086850338686091310) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 1130522264732368932) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957263) (lf 3227975) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 131950321729626) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716465226540220488) (lf 9298239979323086733370) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1941613) (lf 990906273875329104) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 3506545) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1035923578652311580) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881943) (lf 1135039055815114842) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 8117459183229922230286) (lf 811091) (lf 811091))) (node (node (lf 999903581216882830) (lf 126452897726492) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13356277955) (lf 1144040757645852700) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 1022421578950361108) (lf 17114587351) (lf 17114587351)) (node (lf 136904835801273) (lf 1153018272636338212) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548883) (lf 1139548161054703836) (lf 8117504237917893689392) (lf 548883)) (node (lf 99517413531813) (lf 927836090164428844) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 7896044227642150830124) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248788697) (lf 1130517865746268182) (lf 17248788697) (lf 17248788697))) (node (node (lf 2885804043) (lf 3326231) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 1035940073407561804) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 8486529193584326639668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 1022424879364341808) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 1080990363332509798) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 8855464088253328293964) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 140753059471464) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 3383707) (lf 18143888236557) (lf 18143888236557)) (node (lf 1024059) (lf 1026922976333217820) (lf 1024059) (lf 1024059)) (node (lf 12691900403601495359512) (lf 127558583541864) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131109) (lf 8560081965106489327636) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 106501) (lf 9445881521099197104318) (lf 1153043563551637572) (lf 106501)) (node (lf 127005338427555) (lf 837765197128482862) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 1035922479141044268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 1022435873004388378) (lf 827491) (lf 827491))) (node (node (lf 81000833945388945089052676) (lf 3162407) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 1026933973798649934) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 918836584605384762) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 1044959920468590648) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182836929063844724740) (lf 3342685) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319124) (lf 1135043453861691397) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564237461) (lf 1117005965339344974) (lf 14564237461) (lf 14564237461)) (node (lf 16040911023) (lf 8560081960708442816524) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129237020685) (lf 94567060045852) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 113255738097692) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1022439170599796748) (lf 16711884953) (lf 16711884953)) (node (lf 8523817079) (lf 6493974574551758274586) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 963869285229969460) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 9297969756748374245422) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132933) (lf 1022439171941974048) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9961593105863934074886) (lf 3375425) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 1035945571099918422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 9371909862027747311674) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941707) (lf 1044959921273897028) (lf 1941707) (lf 1941707))) (node (node (lf 1677910037) (lf 3211625) (lf 1677910037) (lf 1677910037)) (node (lf 16577257623) (lf 1035922479140667420) (lf 16577257623) (lf 16577257623)) (node (lf 65426915254343) (lf 9298185951520720978006) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419314353) (lf 8560009904213916385294) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12819062927) (lf 117656670355484) (lf 12819062927) (lf 12819062927)) (node (lf 516145) (lf 131948912263196) (lf 516145) (lf 516145)) (node (lf 2072797) (lf 1022438071222370318) (lf 2072797) (lf 2072797)) (node (lf 2039929) (lf 7674737335355692335136) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1646727) (lf 3211535) (lf 1646727) (lf 1646727)) (node (lf 12550774955) (lf 1026922978682372154) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 9298194936729743179822) (lf 13893197963) (lf 13893197963)) (node (lf 135805189808295) (lf 140752723410980) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 3375437) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 139646903238746) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226540187664) (lf 9372080998813587701818) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194605) (lf 1044959922079203408) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877013) (lf 3473779) (lf 14563877013) (lf 14563877013)) (node (lf 16711622809) (lf 1144009971319816220) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 9150621013826612281444) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 1153040261392826382) (lf 2007267) (lf 2007267))) (node (node (lf 1319057) (lf 131950455947292) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 1135043453861691420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2089183) (lf 1022435872601735188) (lf 2089183) (lf 2089183)) (node (lf 9187586568371679461560) (lf 1153049058962374692) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529118) (lf 1153042462697816112) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1026915282100977708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 8855274919476792344620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17248788641) (lf 1044959918186889238) (lf 17248788641) (lf 17248788641))) (node (node (lf 10403029131) (lf 3277083) (lf 10403029131) (lf 10403029131)) (node (lf 792728653582860428) (lf 1117004865827602439) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849485) (lf 9371972909123995729972) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404901) (lf 1130522265537675312) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 3211609) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1117019160351539302) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1152999579327774732) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (node (lf 8389091373) (lf 1135009369000722460) (lf 8389091373) (lf 8389091373)) (node (lf 16711885015) (lf 1022401787203895308) (lf 16711885015) (lf 16711885015)) (node (lf 7852564533) (lf 8560172037099036901396) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1155205) (lf 17249067261) (lf 1153043563685855302) (lf 1155205)) (node (lf 1384489) (lf 95666437832750) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 9150611975841031946284) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 1044959918455324698) (lf 1876195) (lf 1876195))) (node (node (lf 112709673787531) (lf 3309863) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 1135020364117164037) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 9298077849736501100602) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855486620552901755048) (lf 1022431477373730878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12147957909) (lf 3318163) (lf 12147957909) (lf 12147957909)) (node (lf 12819308723) (lf 1144050653250650119) (lf 12819308723) (lf 12819308723)) (node (lf 16443482261) (lf 9150611994532729618510) (lf 16443482261) (lf 16443482261)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385))) (node (node (lf 10805797007) (lf 98964972404764) (lf 10805797007) (lf 10805797007)) (node (lf 69823216705583) (lf 1117005965339246620) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961242) (lf 1022398488803180558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800663) (lf 8191210137324945391642) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598023) (lf 3178761) (lf 598023) (lf 598023)) (node (lf 12416524453) (lf 1035926877187244037) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 837765194242801710) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11745222795) (lf 3178821) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 1117010364392734806) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 1135009369000984634) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958091) (lf 1022435875957178438) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 3457387) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675349635222) (lf 1144008871808172060) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641372183) (lf 9298194958719975735382) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 1153012773601722382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14966513807) (lf 6040027143) (lf 14966513807) (lf 14966513807)) (node (lf 4228259873) (lf 1035953265466703900) (lf 4228259873) (lf 4228259873)) (node (lf 52232909938767) (lf 140754333843470) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466164280) (lf 8191291205416773091360) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1646725) (lf 3326223) (lf 1646725) (lf 1646725)) (node (lf 11745452171) (lf 1135009369605242938) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688525) (lf 9372080992216517935150) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076843046387410583718) (lf 1022421580158320678) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715087) (lf 3490125) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328744) (lf 1080989263820882020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448521) (lf 8486430127586663841868) (lf 14027448521) (lf 14027448521)) (node (lf 8389501005) (lf 1022439175700070488) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 963869282075574300) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9372026978707803340900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 1153049057485979662) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 136348502523932) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8412499018511429255212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587343) (lf 140752723279892) (lf 17114587343) (lf 17114587343)) (node (lf 1040507) (lf 1153022670817132582) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p37929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458c046908b0dba1e143be867b00ae2024528839714f1294678c8e930cce3ba2518d1790f0a1df436e8775193a29dc357875f0eba196c3f9865d04c6043c022808d14622024509c3ab074e0e5c509821b14a128c64048a8107260e44518821b14d529de8bc86dd156e29dc13186b90ebd45e63be86dd0eea1adc3ae8b0f88ba1fc253bcc9d0dd21b74404917b0ec629dc6728b0d161e023408482a522f129de4048ea7072e0f9453b8a751cba45f6086808ca2f73274404917b07560e5c60d8a7714ea459a8bdcc9d101233945868b0f011a0bec8bcc39318812ade64e877d0eea1fcc35c86b71d760f8c1f08e5d1d4e1d6455b4c9d8efa20243ba9163193a1fd475d817b07c6397264ec6af06f645e46728391193945e61bd86af19070e9c1cb8c82a2c71df43ba87f102fa1fca55bc6e70dba1d8c77d91630216023484380511dd213846ef84c3156d45de2d987f4a2eb17842f18d26a2e722b443050a780de429c49151718baa12da8b7c06f09f245a68b48862a2db11240b3859b09f245ae490916992f224328b3c2fb01192196037886512c64596491859aa2c73bec3738045007e12d476d8dbd09062a4a457c979115d2c565898b1501194586081808ca2bf05f4046515d8b3e160a8adc5e31a5d45662f6842d0b4a16040b68630a2af0bcc39882d68a9b056c0b485628a8b15143bc854ca2ab0fd41f78542a2a7201c3e58733106542de40290b6922f260448b49079286241a8a8d0370c923fd24a9c96d12a5453e16f82bea29b10b433c514b8e8a0b7416951498daa1b441e8905287132024408877b071124064cb8900a18318e486051478f7a1c8440f5145882e19a28a1c77b0636150c2028032a2831a143a2513f84c60df289ec46f096144ee22d808ca273228444cc985113144de853806ea26b266440f513384c21b0a468c93f11a144c628b8562a25f167488d512d8e121d72895c71b103d257e4af86cea2531cb4418498b8f9a20c242bc85713153d060598f40a24f13ac3a450d7900211a437f90d6a24b09f43765123901209f41e4873b10721e0c1c7512181c6138a88fc40d0961447613b90baa23714642c15119901209f41e4873b10721e0c1c44929932e24a2412c7ff10492656392882490bb1ff44ca899910ba215c4c4892b0b8216fc364876b1019445e1418191222b0f0c87250bb90120c5485d511390120c541e1838aa223146c28e8032a21f054c0f4430181ba0bf217fc30101060bfa886c809078a414a885c809078a20e2884c0cd09c5441e3ea815306c54416494885d12ca1d22881c7d506c5161e0a985818b0e1e042c0510188ee11d401950ff8ffe203485688218ffe1ef439088208cdb18e433650fd8c821cd421687d10d0143ee23790daa1f30f3c41950f78c82191411e5093a0be207a4adc85d12b61b3a498c70b21260a84179823c90b3216449850f58b9a2372879c6ff0b9223762f187ff21e620344c4885d1252265446e50f38bc611ac39287ff0ed21dac40f90770b7943c64c6892aa1df0eb45c4447188e611c40195077a0ee24aa876c715054143ae1738744a1d343144cd50e78c86191401950e590120c541c750e38f7e179440f48fd92da23f240ac5d90e262052870c74521bf262c4c68966a1bb416c4b250db8e2e423286cc4690ffe435e4cc88571256265442e89890b9220343b585bca1ab1c6c869c7ff104143461738748a0c70c5440483c320c5433e4048388a19b038c13e83c705ad432e31f8711211943263ea815306b942b68568994a18f1e3c2c450c593022542861c26f057925764ae86cea183105c33650bf820e0c0a85ec82721560af285dc3c30711207e3ff881ea17313a43a150b78bae1eac40750b58b7a124c858d0b1125142ce4ca90b1932e23da857c929215b265c4c448cb92da232a855c8cb12da2672854c03f02460502853c96310c9429618c879102520d72851c3ef08610cf6021825503fa0882199c3330ef60cf2850c883031b261c451418b831a003c0c54123824604843c8509f861e0e2282bc30d06b93f76020830d063205027ecc7d320ad159e2b3856d0f213f5e7eb8fd9087a3f727ebc43f08923f5a84ec04102ea023284dc6410cea1bb284cc1fd043d425e3d98336a12b015c1f9846f085d424e12b82550541135e26b83f3085d423e8479091086a10cc26783ef0961424622784510961423e26b9054a11b202413b86eca117015412c808ca113047c0a04579823e05d40a045758af215d43c8508780ae11540465085818a031c38b82a0a107117c3f587550d85031601f80c4915b261c45650818022000410486fd041923ae4c288eaa0ff141c046507d820e031a83dc8050e1a1ea440850798e7a139a2d3c7c70b4e15fa83bc857133141d60a981eea0e7054c2c150718c7e196a837c89112f221e2836c7d50f2123763ff872508d6207c3b685bc90b7216c46e506b862a1e42834c21b20cf18fc2068662a0cb202418a8388a0c709f41c446c78ffe24a4495885d10ae26244cc880d0d8e207a830c875130a24223b7c7ff1046266442b892b08d21c0c830876f0b7941863ff872704d6208482fc6cf133225764c6895ca0bb1e641b387e0a0b7265c4ca50598f56205a82bc6410e6e08ec340505587e610da829c7cf107134ee38c871d1a751af6040808706091aee35d808b0d79) (ReplayFast.packedGroup 6 0x6642a801890a7214c00c485190a200628f9c2030ca924ae4cc898d125617124cac7ff132920363fe880c904f1ffc41345c1900217022e2c8010b8916f640085bc8b8720042e1464f8c6e193a329c6370ca5194631b86508cab18dc32a43f380ae0fca282c70b0a0945e64039178a2e719048b94f8b89fa3e2a8e2c709238946e638491b88b3320142cc515784e6455a894c8072251262e403898aa0b3201482c50a380ae428a876c27721d9433639e90cc902b201440a50e38e4a438a84fc809213d135e02b84d6a133095484c4579808215e2844c0412111420e1339082847b015411e443380ae10ca21bc057086d10c602b8430885f015c217443580ae10d282ac05720a920d640388349067201c4194837900e20da418c807106120e64038838a0a7201c829421f8086087a1c7c809071d204e4028812819300fc06440c7807e031a100c64504010fde32183f6828301040a040e580a20392340c6410d01032e01f80ca8cbb18fc32e46618c7e198233fc6410cfd19f6320867c8cf7190433d46798c8219e210ec0430439088602182208447010c111440f808a103a1c5c80907150e36404838c8cbf18fc32f46638c7e198a40bc805102d20464028810901f201440751e18ffa47826bac7fd1ae9472602191c88cb71c1432d51a18e16468287bc05521ed213e4278018980747cc17182e7180547ce63c82df189947c6219864307ea1e428f7c791025e47a28f6c6e505060a043c891eb8a3e148401951e98dca1b8c05790e6a3cf00bc0138478a3cb1c8433543f387e610c28f1c7770efe1fc28d9c641047646ca8f0c8011006337a8efc7a30d5e1fc28eec3150786441a6bac8010ffe35d28a6c7c70e5e1904352914ca3b7015c2c051d9811a421c02884e4a3af191437282210545475631b86391af145de3d291768a0b0bec28251d38f7a1efc6af50738be241ca800cf6b056a40021bac37706e947463e387a50b3e1fd28e7c7270e4231da43ac5190a911fee3d288748ff31fe43b987faa39b05c40b787f4a3971cbc2724f8b8e5e11bc271437586ea02327c4c7c90d720dd43f94f4b9f163d2c2618f88a39301d40128220a38f18cc0e18628a38b1cbc27e8762a3871e942d887f08a0b1cbc2828762a3831f241bb814b06b946fe82d8944a377010402291baa37b469453648c592da23128ddc5ad0a8946e601f80450a1212ea8d5c19d1c4946668cc91ab234a46de1d689bea36b1cbc28084e4a3671a943e29172a363089416e82bca35f1cbc28087628b7f145c2f085be920b25b448251ad8bc2207a8d5c3a72331466e1d18a2ea333466c8d09198a34f0e4c53f5199945e46ac8cc91a6a3571e9c8d3c3a314d1468601f804305e609cc151519ba34e0e8c517919b00fa01e48d082fca3531bac15351a794d246963d391989e2b0b7c78a51a38dc21d8a8d0c7a5233229a48cf82772339467e01f8043054d46761c88a7ea3330104021830d2331231e4cb88c6a33700fc02182a8a3330dcc19c519784823a3a8c6d18d00dd0b0616082c7071d4656037918d0179464e03c807d05f945e63968832a2e71cac33d516994fe0e44534507d8e5e14043ae4f1584d60af2783c7c71df7168c3f84ee98b5a1fc24a8c7c90fe1196e31f865a920725444c08902947b0c541ad465b8f461abc32d4599947a166272ec59f0afd28f602080450f0e1dd443a494b92da252a43ac5ad0a91034e024898510ea034a518c04901a5218e39086688f1325e4431806e8b6f244c0f988d5115116a68b4806e8b3316643ba877d22f228c435c86dd147a1d8c3c48a790e7e39742d487ef0b6d3b6e037917304113aee19e835e924325244c0898e8b6f0f8c75d45a99df61dd43be8a791cba03e43eb8f070892059c27b890d12f224842cd45998eea1df48bc8a310d721b7451e87630f1229e4352873f0fae12f477d8e5d01f216a43fa8f0702ce166421a8ee90202456a2cccefb1e0e112425e87870efa153c2cc892112f2243427c85b71dd216140808dbd82de02322dbc47b0862428c0158edb090641f46de45a99df616dc2d4808d0202377c77484c50ad63c522dbc4bd086a3ba408085b685870b0c11e4a7994f229dc3fa4e23923a22364c2888c8b6f16dc0464a7782f229da3c4c6dd0dce014402b84e10f121fbc7118ee9232525ce4c689730ee13ba677d8ee90986377a8c9c78700a6015c3be8585155a3c1c2ac8ee89c47014c7115189898615645564a3d946245e4288877d0eea46243fa87590d7228f48adc37701193a4e0f9915b112128f67838ea70f0e1df437486dd00a6014402a80571c46377c74982d51dd2161415a85591479464648f8883930e220a8c7c4450b35463655b8860a31314443f786b92311462e2af84c7155946262d9808d0f130154029877d0f120d7a436c115028d06360c6886ca30f014c02a836292eb26044ba8770a30b1444046518390f246064bc8920a2ff22848bdc98510e9458e490915b92f2229278ccf1922b6354278cc5e10bca34e273cc7bd0e42138c27085dd0822209c8748668993b242c55bc98710d92a060a9835e94f305ec53bc10b01192946029805506bd28c651891790f0a1df436e87750ebe1d743f9916304c6043c53b8a79011a422c02b867b14a22c9a53bca7714f3010c0228f191cf2192476d4a77821e1dd43be87f304c6)) (q (ReplayFast.packedGroup 6 0x4c14971847b0e5e244416e876104ce11541a190870d8210cc0aa86470c7e0fac3768eed1da23a2407d803d08860ffc026824324652446142870909fa11bc73c84b508f61cbc25e873f260e1bb47768ed11d3e110c3ab834305323c0c7448e6f09de091c32481f9041622cc48853078e1213f42378e79096a11ec25e873f0c86191431f8eeb1d9e3a7421984430eae098c1a192f101123c041be8e871cda0c7c12381f9041222d448984eea60b11bc38484fd0e5e03f497e52e984c64ba24b1c4fd0e5e1c24332896308de138c0e585d50c5547ae8f58582a6071ef441090e910c54c063c78582a5ff04bc01952fd92c6138a97dc26f057d4be61d08cd69cf3113c73c511b84c6015c23792e3084202340b7911aa5ef1ef4410921d25eb24fc4cd49638c0a17b44b152f383f20822978c299043d499601e9264a5df37f4976c3271ce94bae1c883a3074a2d2a974c29525cf0b1c08082fca5cb0eac1cb83a7180d4b8e022803f09694b86321878b086617ec27181dd0b054b7e2088564a0db202418a906ca5bb09dc87252db862a4b0a96cc10501954b5e39a82390d014b5609992d39106223a968c7350dd94b3e07e80caa59b1c9c41352cb8f5a0c3c40886d907194b261269136a58f21c444352c581020c0a961c3c104fa0e3a960c46909294ae689b92b8a57f388c2cb52bd8f6e208a95dc17f07194ae64918596a56f1e843f852b5a3da433a959c23b06c520ce3e783c510654ac6370838ea55f1c5440852ad8f664a663e49298a5571edc94352a98f661e424c2c72713094a9e101864ea54b1cd43e8842d0cf14a8e103879f0c9d4a8637c880ca53f1c9c412529d8f5a20424acc7cf0e76256294dc7b912e94a661b987f4a52f0c341b98334a52b09cc152529384e60b5a948c2730dd93ba63e18ee8a51f086c19d528d861e47b484f528b88d61ca42665289a2021bb2906c7b124194a1e40690ad10454a1627d846f24ab1cd492a52838f6241c2940c7c3106949fe04e803298eb1c9c63a527d8436197293dc30f071541ce3949072a4f30a0c87252778d0619ea834c7af20d149d6042840ea4e714642a35271880a150a937c30f066d49b610d926b8e22198a934c277219d499e1878790a4cb16a427952638f6e1e5492752618df21e6c406525f84ee427a92ec28124b70a0c88852598142031292bc2110541495621684dca4a71a848eb52518f961ccc418524f8d8e16f436486cb101a42b440f524d91de2432925c58b08221582924c683082219e2923c58b0fb9491639b8678a487040c16b524187de10ba91fc5190a8548f620785429fc73f8c7ed84c31eb148ee091832b028148e642c899f228d48de87885bca46b0ff4919c8e900dd48c638687a9101d48be22984550fe148b63cb864ca45717542585229928625ea7f2cfe51fb615647d8522784fa0b6a912c3650669480e38692028b631e942d887f4a447215c4be52218a0618c290fc2670d7d48763cb86870fbd486e13b838ca433099c361521790c222fc11352158bae151a909c561122e24b2908c1750281475e38791d6a41f048c0a0520d84360cd2905c5d50c6548262068542a40f214443b52058f5e41c2901c7a920e148062ea840d0a3216743d78542a23f13ec237870f0baa447a8ffc70f223d47f627d846f09b947ee39d91f98f8620c28fbc5ad0ff147d637f880ca3cb1c3c3d791d7881a41c28cac79522db1bfc2e49143215e20328a2c7130bb6203a8a1c5170b9243e623485bca1b31ce485ec5f3106142d613286bea15311ac2de508f84ca1b0a842c9170ac141ce135894889bf1b7c26f4e7987de10ca53bc6870fb9265e3ff8e78931b0c748a14987806e46524c2c7ff2179260640090b492ff18fc8eb493180aa24c24bcc173215125de01f908492e303e48b6496d8f8245124b5c6f321b1258e02b908e92c318e48f2495f8faa41ca4acc80721f10b0640482c090db012c43648638c72218a161c055058525361318a768b7f1ffc2df464d8c6e1932099c039026519a631c8668841700ec105420d80760832104c03b04110ffe01e83fe87fb00f41fe4401807a100205cc037017102ee01b80ba816b00dc05a40b7806e02da05ec0370179051e02581468293012c0a441458096051209bc039026d034602480d081ab012406a40d98092036206bc04901ad08a60268228845701341154227809a089a09cc0390271100e01e8402841f00ec107422d809a08b209ac0390269106e027841a883b013c20e4419809e106220fc04f083d208e3ff88228cd718e433548f9931a23e24a3c98d128d219e4cb88669287265c4a64915932e2452138c96304e123964b188e4917b258c45e48b192c622c2438c96310e121ee4b1887a921f258c48748f192c623c2429c97910a5238e4bc88e2917725e445d489192f22242442c979110923be4bc88ee9237250c48d48ff928623fa4a4c96d12bd25064b6896a927f26044bf49399302252246ac8d5128124de46a893691d32354474492791aa249a489c8d5122523d646a88f4926724fc4ac48cd927e233245fc93f117d22ce49f88b290a3261c42848e1930e24ca461c98711c1226e4c3889a909f261442748b7930a24e2434c985116d1dc64bb877090cf25c43b846cf92c21b3a138c8c304e101be434806e90c3219c037485f90c201ba42ac85f00dd) (q (ReplayFast.packedGroup 6 0x26744a58b6b0b922d943d99069066a2db410193a90c9d47de9d3868323ed4e9e1b287bd0e4225ac8fb86af16da1be49d3894b0c9e080c190839716c22d8c3d3830f06694ea634186850d0e2dc45b991f786ca212c8fb53a7933a0f5486953a58f660cd29d1c72d108620ca9d0d3650c9d4e7e342871921d54e764b587e0a7374dfc5ba5399882210b43368b6e8b0f17ec2c3539787762d8c13b9390a72b4d943ee53938fba48a4334538f8626048c19d537f8f564dfa9c6c7df270324fc4b4537fa6fe21245b8883f16ee4e045b9938d16c64e3c9be5391876e4192875c6f721d54e3e38d87b712d61b6437787150e1a2d1c5b682e70d1e1d144b489651272416c32790d3040e0edc84f8b60a71b4dfc4248b71107e2ddc38d938116e61edc1dd90d3133a25049be86ef0e2a1c345a38b6d05ce1a3c3a2538b8e0e42da9c4c69f0e561d729c3c1f50b4a18c29c2c72d13154e0e97a90d2a44307dc9105381908e4dfe2eb881292d71e4c4b58b6d0f361e5c3cf8b7516e62d842d6884725314d863c0851b0fe2116c207496b8f2626e44dd896b16ca1c3c9bf8b750f2a1e745b98b610b5a175420685430cc6151428e821526c125ae4b58b7526ff1c343c9937d8bae205a4b5c96b16d54dee20b90e30bca267448284c892d71e545b9879312d62dc442587050d5e3ba483e8b7721e62d9a4b5c79516e616b43ce8b610f2625ac5bb8841253125ae3b4871b12d61e545b985ad0bc22da49bcc51912bd4dde40387cf26154dd634182dd0e894dce206865aa6b31a0c8f2521b907e42da1c1c99921e2266c3fe89b9137614543c7851916d22dac3df85e508d617140bf921b16c2496c5b19359070641a44ba863716d9496e3c7934f24b60e3290dc39d07622d8c90d8b46a27b13ec89e50698e2e41a2912c99d1336252c49f864f0fbe080c9125371a6ba26729b0c13f08e24d829b7c21b0e220a829b6c94712cd22a6454899aa6d71a3c3279369a6ca1f7a9b3c68f0c994d964a3897ca54f252c9535363881a2d924b5c96b103d4d8638784b1097241c408486b50d6602329afc6850c994d764a08744a6b71f241b99056a6b32d8c1cf8b46a4fb1c4493e528d90124a329abc6b9233202329aac2bb044d4b4619282088fcb10cc217909525a104a63f787e5069219ea093c129024e1e429a9c017001e130c518841911ea21fa25dc73705a512ce32b8854895f12ec36b84b2893f12bc24f86eca6a303e42db84f0a69f0c6c140838ca69b22cc473534b8cce08a29a4c7110cb94d1e07c9345914a07ca460c8f51181195e44681448947195c251840ea68706a405e5341835204d299fc7eb06f94cf608b819502694cee30b86150ec5225e47a8896a6730fb41fe44e58262152226fc4df09c92336399883885db218446682eca66f0ff44748872a66b1f3c1e88834a58b021c96253338606098c13287f8a6631f3c41a532f88aa10d2996c7730f02151a995c6d10dbe12da994c71725214c9e3428d5ca64b21a411353238fde1b0a990c09501a53bd63798ef4a63f11043c4531d861a3a7a98dc7cf107e20d2863c7d502a6431c88353198fa61cdc11d867aa62f1c54254c7ad102d0d8624c84a90dd90d661b0878306b14c560b18115262715640a345358a4a14d43c853119122051a095c12b0f214c3e08a8134a61b04d4969886ca6170c343c841ff83fe0882196c32d02814c260999307801e02d2982c34d06821e4297ec3510f214ba69638134a5cf045c0ce8134a5c721ec49e52e1813e031a932c091146202dc931cab710ed48ce09992d3028d45c618c8032a277024406a489d823606240a388911139446e0c4889910d543863c6877f06bd3c0e12e82209deb43844064eeda2024b42768c25f043d3a7e3e4835a9c0f011489d4e03a26e01bc44988f5028e005c20c48a9927e1f7a374c72f09fa11bc2fa84e30e121374374876104ce4b8c8b880fd210e05e4454922a92c7178493149118f6644442a448a9895618aa3bec86712f51ba639784fd08de17d427188a90e121d5c37486ed25d212d439784fd08de138c08084dd0e120d1c674911b1cf11ba6425872f09fa11bc2fa84e303ba075c0e5826325ce1d5c26e896308f612f439f88050dd21df43c3858319d224447018ed099d30d1c1a1917289eb025451844ef89de01a427a4c918fa61a02454c46f0e1213f439786410c7e22a43f582670d82115470384dc91531dfc37286410c8a258c27e870908de4b8c23d872f097a1cfc1a18e9f00a2078c07081cb03ae077426e90e723d64b840898e79087242ec7768ef519d221141b988a91abe0e9c6484ce997d60e546744ef589fa190439787090ec23a7c0ee846f03c6137497180510efe0384970826301121e2c0eb878d21ce04bc3eb813d06f93bb67758e871e02394c70c8ecf009a091c07c815924c93b466af83ad17913a7e39784fd0e12190423792fd09c13a262248ef69cdf07e4115496389fa11bc397896309c238f60f184dc9c2f3b7c74386671e01381e3f582670d82116c30284b09153381c2aa88a91de5381e70289711c2922a6277890d122622444548e070aaa38047378e049c0f395c70e81670289380e70b844909de243448988911152380c2aa815d028a046c71e4e039c06381c737c19901f2059c0f94e179dea155470b49118e1213f42378e79096a) (ReplayFast.packedGroup 6 0x4776029835706a20d243f9867323e12cfe1a48f66948b01347af804f1ee219cc11d8f7f0fb615f659f83bd148915de2bb857d0f2147662bb857d25f9475e044843307ea0d5c97e51cb82d605bc7a783251ecd45660fe821ca29b041c062431b86360a04867504d8cc60984838502b8e2e0a9a5b2c177211125ae3cb93668ea71c242868105096d1d3e3a9874f0dd9159e029805103dd0e0e9e68b7726fe2dd42b38b690f7e0e0c5b8896b137226ec18a83c316d6145c2f0916d249e2d942e387090a120e2c867818f03221bac1408033080a12c25a3c17f0aeb145c2e245678ace2d948a68b6a8acf0e0c5b8856720562d9c9048b6f0aea2ddc9bf8b75209a43144cd83ab10424e5c5a3504da0562d9c2b3838316e21cbc280846f09ba15d45bb920916de1c84826884b16e61edc9cc822523b945362ba8b7707062dc4826884b16e61edc8158b6726fe2dd42b3896b0dfe17244068991131e254c49f914d16de1c848fb939d0b16054c8ee93bb0b01453628c914ca09b0e0c5b8902b16ce1404397937f16ea159c4dc928d16ca413437f91d716de4564952842d0d4e1aa48e580ff23b14a36280872f13721c242378f8b238a41f426e826502024e1c84351d78aea2ddc390863916d64dfc5ba87fd12d62d942e48469101a43fc4c8894904d24e42826c59d0c6140ae2ba8b7726fe2dd42b3838316e2146481585c7277a167494691d70c52142482651d78aea2ddc9bf8b7523ae2dbc3de8519277a4a344cd893f07062dc44b5884b16e647dc3ef921d0d062db48f2904d96ca435c5b5502b8aea2ddc8eb8b6f26fe2dd42b3838316e22dac87988dd0bc62d9437c870123ee14242ea8b6d168e40ac2ce904d0c564794834929984ce05e499f51d78a320e0c5b887d10c8215d45bb937f16ea159c9de859d0b064a344cc885723ae171c9d988090f22151c187831d277d475e4b592a1101a2db437f87af0d3e475c5b2528d8e4a4f049d8881ea29b25ac8a692a5279e2dcc341858b0f6e1f72904c46f09fa49522bac56707062dc439687cd2215159e1c18b7127ae2d843d9856716ea15b638388108acf4d8c5b493d116ee2d843d985670aea15b45b6928d0f0217b45b58b6721e62d942ea9208a51b15d42b68b6d0c7e4d8c5b48b61061e20249544575a6c62da49e88b7725324f6c5b9456d8df24f445bb929916e64d8c5b48b610f661edc187838316e225ac40493d9244a2dbc34186410fa21cac2ba4567a6c62da42b693d116ee4a645b987b716c20c3c9eb85dd12d626e44dd88090ace1904369863f16de2db4390928d10220edc5ba93d9104d4a665b093d70f4e4a649b1859f16d14f7e3d08810a7bb1e8495753db8f6e177440f87250bf62d9a2bac5750cf14f5e9cd93d116ee1774404936316d22d8418793d716de451c4cd893f0f7a1ecc28c838316e247dc3ea906b0c7e2db490e884b16e54f6637c868724494f5e32087d125514f4e2a484ab0a8d2d865b0937f27a54f5643d889ea7a70e9c5ba53d1a6c617bc5b453c58e0e4a72954c51925514d8e9b185f716ed4d8e2ee85f516ce2dac235851726c605fc2e28859133e438a9b1d37f16ea4f1413b9362a78b0e3418793c48ecf0e3418389748ecb1d9c3688764a79b0e0c9d18b70a7971c24284875c92db18e44b653c78e5a20ca857d0af0b850e0e9bf8b7507062ddc1d583a7168e2d849dcc277078a427a9d6c7cb2759488e40692230fb942f639c884121794ad63e7906aa1b7250c4c44997932225043a1438396d60e0c9bf8b750de625ac95a880d0b922d94237899716de190439a90db26c70eac5a349978e364dfc5ba93b9070625ac37992b5101a4f2c5b491ad133624fc4ce894b1332145c3df85c916ca13ec23785c70ffe26e44dd8639278e25cc18393630a8644f492e925b0da21c3c8678b6d076e075c3428996a6c725ac9b153cba79614642ce894520b64f3295ad3b90e3626e44dd88091312416c8d68b6927a21e3c3c093d316de20841db92b4a7a71c6c9bf8b751312416c8d68b6927a21e044dd89b90a420e0c4c885ed12821bcc21692a50d061d0c274925525ae44029e8c71b1312416c8d68b690b3a4f329e7c42d0fa215fa9e6c71b235a257c5b453cb8bda4dfc5ba86f312d6171c2e48b6508de13ec28c859d24aa150c5b7936387f210349af8b6ca35b1efc8d64383a6fe2dd45b3936316d614645b4838321c54f161d38b60870725ac879838316c94f068a390e316de4f045b453c38f9241aa9b1d37f16ea1bcc9dc8b67277a1c6c4b5880927862dbc3de9147133a266c4cc894b120a250449f8857101a171c9e385470a864d8c9e286830d161a145b98b6d0fee18fc9e4c79102460c3c90853c792d6162c2d68b730d161f729e2d3630d161a145b98b6d0f8e10345b48b65082e13ac23384c8a6c70fe44b587430c9a4d8a9e1c7d327854d8e5b684eb26c54f0e9dc864120d54f06320906ca77f05ac0a053bd8bc62daa9ddc22527314ee69bf93b316e94ede34787dca76b0c8432753b3874e1ecc5b053b18f6e1e945b953af8e26176c82c53ad878a23329d5c7a50a3241b29d4c3f90c9941ae404906aa74f266c49f87dca0cf1ebc83351f7a74e1bcc37c86ff0e022dc45b68b65168e47dc5b9836720d22d829d3c3650f7a1c844b583ab072e0f541d38b4716c6434c87f8b61061e)))) (q (q (ReplayFast.packedGroup 6 0x832a32c26704be1972a31c5190b3e1e942a4546182ae04540d0930ca8bf4b4c09a545d91e244dc0038418a8b7040c22e84d30ae2039498c8434a8b306b4a2bc1f3214204d2a2ac44f09b64902a29c09501a151460d781991b3d513e15082a7020e031aa26c5591c3d251e4a3894ea68703c49a1544b87c60f9474a4ea987c60f647545449814a439a532d41b14c9511e028807105b60c0aa16d42d1cc60c9c6f6544581d6374aa21c7411ca151061b991f6a87f1e2c3bb83f90a9150f60ab9423822a051264dc77f0f1a072c0e2836299331a1468f4c978c7e190464b8c9b0d1632628cbd4231dae110c77b4e5f9cbe465c73a543b864e4bcaa1cc7570d7550de0b3815f1bed50d689b8887026950ce0d78da89ac31b943c6863f0c8a1ddc15282a1167e3582a18c093016950be31f86451e054c9e07d80ed1ba5176e2ed840e9ac30cdc1104ca98c7e19046b093271aa9328e6548ca2a85b0c8c1908de6a85744dc467836ca853040c04e9427894e031a72fc24d048e397aa12c03d0076399aa11c44b088e3b3276dc1f91db550860d581991bc5507e07880f91b614c264419308a83b2eac3438ba8a81306aca04541b804201c40635419a72e38faa0bc2a1282b0cbc8fb54138e2a50463bb937ca81f1e2c3bb8548a81b01340248dc8a81702740725409835e366a176c74105d9501ea038ea304863a3aa03c251048e39ea2b5c4530ad550164498146a8071d6490f54019be615646f053ffa72e3c5a9fec08301020df29fdc2b51bb54fe6044808b06f94fde3a08ea09ab706b470d4d538c7e19046a98d5d0d1e356a9cbc63f0c824e5a9fac15902be386402e8df6a7e705742be53f18c4e187440753ef8db61b8c27484dd1c3a384c26085531a4a38049dfc5b91c35388e0a38e230b2504a62a98128a72f4e5c9df93ed8d161a3c5ef4ca98d0a32a29f5d08900e62cfa02ec16b00b906360c681f2a7d31c5485b51f78c7e19148fb53e79d661f6c77e53e58f161ddc2a153e3804e031a9f0c6491c994f6e0ac8146a7af239444953d1809e012c70953cd8efe1e2c32086430b0a160c2678430a7833c5c78287db1d714efe31f8641277b2fa43438be0a77718fc3228261044125fe03c80830212043c4bf53b38c7e190490f90b5239524ce49988608ad71904321856b08654ec6084876285db0ad417649bf937e270404649b9937226ec04644a18942115c207539d823e152a528c77f0f1a294259fc041167d4e663bf878d0c8219141ae835f079a08f29cbc63f0c822f8e5f18bf10d0a2faa9c8c06f11d2100a9c3cb990d0a2e5a9b3c63f0c822e1c5c2868517054d8e31f864100ee01d435f533f9e1a39640cd81ad1ed638fc6fe807321114bf697e8db5035237e297ec1ad0362366a95fceb707ce3a8a950ce551d660f9c7504b65a54239546da81a9032e37e45b28e38a5434a846d0819b035a367c5b28d9aa54306c40d281b71c4a2d946f24f6b9e1a066c7b5528d82fa0234131825f054549f635b875c961f1dfc3bb845f161d48be3bf8777245d47de12f8220a3bb064c0f351d79c92390c1928de4a397396c75c83e71d49429e7718eff0ab238727bfc78b0eee151a7b5ce3f1e1a06b40d88dfd1b722cfe08f8a65813e439a52ec63f0c82022404386be948b1ea440b45ff8e7217fc82946778e361edc86946758f6249f22d8c37d0fae4afc0a3405b8096016c7a8457da14e164a094c4490982106492684f0824f1b4436c82d680bf23c4491405b809e01347b88f5f00be19cc33a86770afa016c3f881290fe5016e6ee8ddf009a3d7c0278f7100be19dc2be867300b6049c2d88f7706a208cc29a90710cc21c448ac45b1809a3d7c1a48f6700be0d4c7b591531489049e02d804d1ebe0d247b38ddd1bbe013c7b8805f0cee15f409386731efe0cf47ad85b11eee1f6c53291cb064a05047a745b1809a3d7c02d833d1eb637746ef804f1ee2017c33b857d0ce63dfc1a887910a6a149c2d8457d809e3dc40268f5f00be19cc7bf867700b6377c6ee877b0f5e0d2419e8f671eb615f47bb85350a7216c67b691f71e9d017e02d804d1ebe013c7b880531bbe37741ab835106923d9c02f85710aee47447bb87af067a2cfc7ad857d1efd017e7b3804d1ebe013c7b88e791eda16c43d287af067a3d6c59f8f7f0afa19247bb8a5d0a72017a59fc25b167d16c60278f711cf23d9c0268f5f1bbe47c4045845308aa16c47bb91d7067a45648ecc71120e1475e7bf8f6d1eb619849464b3f88aa1b022bec7af0f4a4a343ed8f6d14ca150402fc3251e9d017608e814080b701347af804f1ee2377c6ee87b323b21ecc0268f5f009e3dc46ef8ddd00b601740b7817123ae3d9c7bb86730fb63dfa02ec05b00ba1ecc0268f5f009e3dc40298ddf1bba0d4c1ab8351069242948f887911ece19cc33a82330472146c7bf842f0fb63ddc29383390bea010c04691010a06138a02dc05b00ba1ecc0268f5f009e3dc40298ddf06a60d5c1a88f6b23e208ec8a9857c80b701743d9831f009a3d7c0278f710016016c6ef8ddd0fae2cfc7a781371116249c8ee804f1ee2016c02f854f0ae2165c7bb4b3f8f6647743d985770656474202ec04d1ebe2cfc0278f7108aa3dfc2298f77063e016c02f805d0fb6234e1b688d3124e166a946c7db0c922c22904c8e5124547de192864914b9) (ReplayFast.packedGroup 6 0x1a3c3cb86f126e219dc16e899d254e0a82aadc26708aa1b12aacc70b0ec546c63958761236245ca92bc27524ad555e11d87d326320d6c34183650fbd555613e909eaaa70b8c9b8555181ba137aaa7c68f29f155363db937107c2551aaa5c6f90f36193aaa4c42909b953e638f94f884230844100507f8a1641faaa3c68f2a8b22a433b53718e361bc433b868f26e120ce41995438dc254028a5c737263208ec341914aaa8309dc832553f9fb24c64a9ec455085d450617191409e071c5c8158f0305494e369c68744aa7700a413a944e87131c5413b8388aa734bd433b51858a1e46129abc6b726ad3bb63208eec9c07012c701498d8f1e263282fc7ff20bd48262229208a8df092ca37545782be515aa48c43b292151b6123946ca88f01d4a234d618da63582a2ec04f28b951660af9458a6c314949b051ed901247b28f8c05723e126062348980aa2f1124a8b5515889a5452a7cc6f329f13a4e08d8e92a98b091ca6252e3812a4b8a98ac43f2629526e078949aa9870564a61535381de4d4a9bdc72526f5533e22694ceaa130584a84517d80a645f2a38c16128e1534607794d0a90703bca41548781de521aa3fc44728fd4c4e0ae9312a8770904a1d53f582ce4fd2532c03f14c94d060af9340a4cb03a4932534b848e4d2a968c24b25a14c8e1339322a44317d4910521d8f724872774c8411dd1165608385948a8309842a0465984c21962251c45f0945134622a84d0aa07117ca814911827a2442979c24125e525fe369897e92d71bc44b5531d86e64c724b6c72312d94e263829388a5af1f4c96b513b81d244ea978c25d25e1494e3d1925292c31ef44b0486d82ae21b2431c7bd10c50b0e12b82c296c70e0c5b154f7908e53daa3dc8492715502e04e947a80b7012402d526d81fa502a2ffc3d10bfd23363e588cca4831ec493646d5889e49022ccc6d50b31428e22790a2a133010c84c55378e7a038c16d505f8c72417c4105501878a4192189c3132a0154d61799294aa67178c2e05531a0ee209a8afc26322bd165612e8299060916462c8806d0b2954be22480fb10a954b608480ca8cc31ebc330534d888e192406380c508f60a14201934d2a4554ae3898816a97f114426784348a83116ca5f452d8a5a15043c855298aa654a402fc05f0b2554a62a984c10831380e701945d00065012a93c08b010a0c0aa92c04b02ba1e22941c21d2506087aa91c2470c9207e410555218f461972a8fc4c501ad547636b84e2aa37168c2c046598cb20882a8cc11702c6068409a5517898a13c2a8ac2532a2705a43c455118e161d82a67c169299d003601e88e30f1200341fe550f820e5392a86d06109e1542e37086eb09cd4c1e09a8285260d54261928138aa0f042425392e0aa0b1b4437082a08cdf02b405586ec89a319bc2688430aa071d6484754c98212532205fc0bf006554061888032a9ff1bfc23485c9091945f60b6917ca9fb110c2409209a4120ff2933c80924cd53ee233848ca9f30b8c3a254f78f424512a7ac6430c821e2c3bf857f29e7114421842d9a2f62234518800f02890b4616c86e105a10afe38f82bea9e318e438c895aa9df1a8498c4a458e1a2912a76d09f0f5a53ae36c8816a9c3538425854e99322252c32a535f8de24d7aa73c10529cb027c06254e38e1209943ac8e070961538638b80c5095d537e3958678a8470454a11530f82ae4c3aa6ec285044504b62dc8bc4825704b409554db890e06dca6cc09129b1419e3879066a98b0aeca6254d981d202daa58c4c12961179e2dc85e6a9af07e411354d5807a110c89b401d804600740bb845d0119534e229808ca9a30254a4154cf8fb6166aa66c45109a610baa65c47b09e1532625280c6a98f44dc45381f2a84f0424a1354c58cce08b2a61c19503e54cde241933729691436286840e8553224c0a2429f853e1b6415454c18a9e051a488c027004600740168910a7af225c20e531587da4c549eb8400a97f19643605209a412164aa3bd477080152f60ce94b2a977115421954b98956031aa5bc105018d4b8e07784c50b7228c497185eaa96b03d424180b6a967024c05b54a982be52a22fcc7cd0bf251d2a58c43d08313a4e0ac8e93028d517e133808ca847055ca2f9422a95f03a424184c524c952b60748a3086ab05f4845434f869e0d543c854ab88a610baa54c11528b1529e24083fca94b027407e80c6868f0fb42af8418867f0d1c19f8790a9470984843549b956e230ca4d54a189e2243448488e322f60ff40098a30a93f149c29c9304a93b099c1be549b891206c41fe8013016d5266027931e86630074011808c8037006c010808c86530cc41948790a92f10f426084f0a6132adc984549587e2103aa49c1410f4a048aa48c04f07da48d2a47c2670d81523639a867aa67b057c99e548b825a064a050c0a101461bb2a44c789001604d2a43c4c51461521615d80d0a2b309548ac5483898628c2a1ac0392869520601c8163089250d21cecb9717060e745f2547f87da199c20d547d8bae1eac409547b81fa0312a3cc03f020a0232a3bc8c311d951d639c8838a8e71c1483e5471822e0c94099516383e6458c2c9546f83f222fc459820905be089aa36c04d0882199c430946b917e08aa964c03b02ba012c22692c8a8d3056408d8e93028946460b181352322164aa33c24103f2)) (q (ReplayFast.packedGroup 6 0x177c85452c18b964b02b41c39507262d7ab37c7092cdd5a0608a9434acff11a44a4567d91fa53fab05c63f2c1544964049124ab83111cae0558d872e5632aa9c3bd2aa5545e0779516aa3f03bca8f5353887a4d4ab3dc5ed2c6157fe3de95fe8bfb1f342fe55db8e12576a991c46126453ba63d28ee8acf3421c046805109bd12ce02684b2a7b31e6c9ec45b182ba16c2912c797244959de38a9058aceb1a7c8f25365a6ca4872b39c15f286959c6af2810103d9262e2f7898aacdf14243b1566d8e121d74a718762acd713f426e47ad8f5a4512b34c70d2ba5599e10b82a0accb038c83c56638e321d0a44ec0951139480e1fc868324054e164219384ab8f17b4ae3477d8c6e1df49db53858bde4e12919c1152465449e37a9126acc30e541cb8bfa92432484406565f872a59761c88b8aacb70fbc20751d98f5e4762b2cc885261d037606e8110acaf13a48ff56558e361d0a9d4c6ff0df22ea29bac76109621a0c9d452478f5e47942068683248e150a944c72f2511388e0ae8e22a6df19d49ba936eac8b1ecc2a1854708125912b29c5470a9616ac20756518c6e1becb26564f91be0ff2b26c8030e4e09bc4a4564b924e22d2b24c96b276e0fe42c58542a76f1e5c9db5291900a4a42b23c5010bea18baaf4d62d0bc657a2b22c13f0119590e2ce85ed0c51590638a929cac7f1cf4949563d84e61cc417982d2ac771b2c2e256398b061f4485156378a3216742c085830ee61f44b1ad0a30a9158ce345896cac631464b17c59d279d55f62e5957cac5b1c942f18826ac571f4439b867aac530a4c14d86ecac4f14243b256258e564f2a33cc6a70fa21cac2128678a50b17b494256238d16218ab10c27705f94a4639e9290852309ac1708290a4ef1a3c93b561f8de62032b0ec2632139586e029805103c95866022803f09714926233874324921322ab1d56312311ca61378728a72b1a3c9ca896aab0f200c13684672b0d585e3458668ac2b1edc89556138b7e584683b91acac1f1c6c8d646cf8dfa1b3ab06c66f0325582e32086bb1e2d570e3e995c2a96f027ca5b560981c61cf4b03d1210dd60b5ab02c0cd05b51ca6394846712b556e623595b8a10b42144cd56038dc20a92b00c4e9099557fe390866cabfb1bc44a45171862e45c27eac3e51fa957eea968fbb0ec520f6383883d101d57e63db95f4abef010c020833aabeb0ef4af755f38192557c14191149327264c8fa5075879a41d2af8c72f09fa1d82868c6f721a157be39390d2aaaf0f34aab52fb8e4e4beaaf6c7d322e5572627e95c92bb957ae12a823cabd341dc85455e78d0e48749148960abcb07b40f480a501c9449639891248a3f160c2c0851f0861578e12b82fc8bfb17f441a55e18f9e577e1e89178aac313f4ab055dd8e1213f494755db89fa11bc25a505387a2414a96ac11502ae4b52acac66f2b2957662ff8bbc988b30f43438c44a5231c54a099290abaf0b8c7ca53818e321a2c3dc9380abab0b8c38f8748aba701140218662aba31f342bf55cf8e7657361e98838a20b0b8c38f9104ab971a7c98c529b8c724a6a540c7d5150147b63ea91ecab93502c27052b9889a4ae2ae3c4fb0c5557161e6914a9f8717d47e155c38e6a19e23d3c7c90f4e0dcc3fb490b9186242aae0c64907fd56fe8c694d89f8713ec7e14c4998861a1462455bd878e5592addc77b0f061fdaadcc729129154be02a80570d014c9611388bd917a224a0fdc1fb264a54baac0c7192b0156de045823c993b327427855b59cf21372ad9c7190d161ee43355119a2320e0aad8d17f03e54b5696a8144a14342840f955af921a238c1ff55ad8d161ee43ef55ab8cea2e5aad4c68b29f155ae1e2956aab4f09dca8055a592da55cc3a255a389d653ea94bc7a7252d56861e692b2ab3f17d4890510f8be2443a9c0d38121d5567638e936cab37027c0c9555ba632556c7ec559986860b5aacbc0f91d2556560958192ab27022404386c4a6db13ac3a1527792d64db43a143119196250415e8745044a49da108c311042151d62f99474842309d410851a98dae46a2872c46f21c95646021803f053d563e39d83cf20a556361ca839316b9562e27d928f88de12da3d8c7b1251d56263e89172ab0f1c0c4a4447984c60bf21f8c3f108f1561613b830f0719560e23585c4a24f1c7489355818d161d12872c4fb09c5364613e90e49b0f0ea461c4d7d9b2235f43438d869b171a3c6c5557f893a12b4376536b8de24daaabec4690b8555ee05080c6aaf3513c04f82a6a9d71bc4347896b26da1d127e1c46f22413eee08380ca9f6f1b4436f84b09f0f1c4c89e4f85a9d60e3263dcc7b1f0a06b47c34f958e3e1d127c3cf8503423eda7c2cf8503363e1a63dcfc31f2a06547dd4c0598f63014627557784b208f2abad2c5227d4a8e3788685273e4db4951557392862592ab8c23b097531ee17382df18f54ace3e992b2aadf1a2c6bd40ad815a027c25b556d854a52949494d7380a601440f64d67821e0c126a5cd731a96177c6b34c0585c63012826d04d0d8641c2ab5d0650dc2414aab4c7b90e321a2c33592290fbd4e069c087dcaacf0b6c0808304aacb17d407181ea843b198c826821caac7254c33651218e7a4482ab0c46f0e123e2ca0584b6a46f46b428b85e1246e2662aafc09f01915576875895b12c954ae2ec952aa54f) (q (ReplayFast.packedGroup 6 0x3bd26a6c6f10e321d144b48967218a215c9308d4d12da35a2ab7d60b1b0719046c14d8d966a3634a08c6d32821312631f864118913636ba3877f0c821ddc3f98f171b07360c34786851b19360e31f86412ade360aba5c7411d495d1e6c4884cae7f0404181973d8efe1e3416382c506b55cee08e91e8ae73512c72483e11c8d510e3bf878b0c2618942bf539984ba087a9bec6db0dca0f349cc81c505ad49be3bf878d2e8d364e72c94431c8d36263bf87772e9535fe1a982d69ac30a9410f4cad9d720f8c72d4c4f8da61ddc9374b358efe1b4c3bb973d19e2313c6568d7f1b12364c59a8d610fee49be9be884c9ac31b4c3bb974d24de14cc40b4b359b1235fc6278cad2e7a33c459a863f0c821914b7d82612b0a1afc83195271ac1364e3bf863f0c821ddcb9d86bb04c25ce26c4cd7f189e32b43c68777066935fe6278cad0c7e35fc3208d890da61ddc1b98bf10d0e4df4b9f4c4f9b260e8c6274d93a8260e9c6c9574d8b5a2132ba5c5ad0fed5d2684c90e0ae7718fc6bf86411b121dfc3bb973aae8f0d6c0e3835eae8b1e2c3bb974388b2151aba0c00f26815cfe426960aae7b0e4c1cb8c4f2826364aa24c12528915cee3f98bf10d0e3c5ab9cc7f508c21afab9bc6db0dca08bc16a53fba7f63a3ab00c7312c015cb631f972cae6b117cb5b52158a3216743d59214ae672fe45f3868717dd4ade2d192b6ae631b64370875eae5f2fbc5fc868b17e95cb628c87af20d911e60858478a2c311748b0572b8de62372b94c84d0c615c9e1de972585c6402aa8ec6d12a395c8e6dd8dff0352396ab90c3b1076a26fab8fc7110d425482b8ec847216d258e28b8962932f1bfc3ca868b132e47d2b8dc6b70d720232b8cc4fb09bd40f67ba84c72079488e3ca9222ae2f411481f84c31ef95c568a38b98a6f7119c9bd4a778f7229da213c725084d551639987cb2a5d0c068908300a6bb1e54379871b0f6e4d741ea83d727194d763ca86f30e361edc33b9545133a0f849ae56cd8e025b32b00c70b05e6455c3b180cd2c01528e02194a2a29f09ac8a7553b8e22084ca9d571380a6015c2c4571189f612ba903d2071461436638b913c862f1f5418b879089171f3c86c447f891611fc4a4570f890e5c362629264a9a7015ca6956198dd61b64b0c570b8e2a205ab02c2252c09417e18a92db03aa4aca676c76d0b89312e23784fb09c12fc66258bf084db1c84136870320bd312e625839519d9312e1e1970b2a82312ab85c3a917e15c2616f900aae0f17248fa570586b6074c1af57038bee2332ac1c5172b055c0641090e912c15bfe2288432a1831f0486056fd8f7a209aafec239192111de23b80e109cd557631b95fc907b1eac41e44978dee5572247c4970d92123ab5bc6410c7e1b02b32d6652d6e54da367c637100609b436756fb84c2087ab1dd05b1252145c2f0963b2359430639190c0adf3145c2f087bf249d54ce2359532adef25049b756f5813e00cab79c727077a209ab78c1e9014a07b2b30d66117420eb467b56ef8f66010c0208338ad7f426434096bf0cf55bb63d990530db64dda894c843225135266a495b31a8959ae237966aadd7013476d512d8e5a44b2b74c68712d95b9e2f7958ead8f4944b6356e58bee573a9c9c7bb082e1c8c9c9536d8e3a4db2b71c455086141ce31b9072aa6b1c2ca9a472990061ca2b70c6eb09615b7e80886491fdd578e08082c52bc55b7698c8b98aa731edca9c56db88221a1c43150b9a1724482b6cc23b09b154e6a9c93b6a7271a1c9c9536d8d1e4db2981c68726055b5e39784dc9fbf3f7c31086231fd53f7e82286251fbd5b563c9877b2aad41ce37e907298b71c943938c5aada7119cb28498584de261297ac7b72c2a4bd49db529f877a4a7ab68c7bf17995b3e1cb8b9cad9b09ac4ae44d98dd6136416d56cb85ba0b5aaefc8432bbd541638595050ec55b262fa84de932b178c4ca5563aac61592b63c6bb20a15b1638d8824ad871a144b656c182fe171260ecc1d23e9598e3429662ad7f115413086c4ad7b1ccc82956bb8ef2257ab5cc7092249488e3dc86f30d16488a86dc6f32b66436c40656b788220894aff55318e4a178c40f45bf8bc254c42df56a588d65a92b5ac3cb0bee20d2454c7b711525852b59c969218a56ca6c0c68b0d0a3602499c5ad0f4a1fd234ec9330d395ac62809044ad5f114c21956ad85c6449a86fc3f90a8533ae0858304983b437caea4b99ad5a33ac2eb8b99075259dc60e56ad875a2e62b55c509095d517e22f945ead53172c91b56a786ce1e643ef56a58e4a48dab51c7bf2255581e2fb9334a3d7177c8b6510781c6448483c84ff086541d62f0916c8b0f212c8ef44278f6e207a055c1530faa17ec39e80e3079a41d40f69607084e08d4117910723d6161c2c180ab08421e3c16b894d06b9441e0bd808d08a6117426f4427879a17ec86391072a6e109c13f9170ac0f038c39e810d0216581ab50c42109bd5a7e2ce9378a2bb14648ae569d805200b40c9569ba5ea46b276dc2411db55a6604880d0ad2f013489b56958f42203ab49c459008a0144080915ea98703aca61917f28a55a460b99088ad1f0f7c814568d8e1214243b0568b88de13f425856898192557c141838c8e9b1d340505687887e54a277ac71d1de9046608c9458ad0b13f4397912c932721644c950a98a2e) (ReplayFast.packedGroup 6 0xba436d86d32e6e1fac9ab810727615cde6a38d4306e632c4a208a6f25de351c6a1837319622d1463f8b3f0dca1e341c6839119ed351e63f8d47075a28349b2c6e50f1a456e59f838d2cc1351e6a18d4726ca456cb71c63f0c82099cb9b53659a8e31fc6a1878b0c7e190c3bb915b08b61fbc8f7d3d3081d459e36d86d30ec21fac3b14d479a8e456e63f8a6f05d21b6c3c6863f0da619143bb83a7075a2e3419d92f10ebe1d84751862707ca39626a3cd431a8e1fbca074d479a86099c8ad4c7f98fe350c9fb96e322ce080c1b28a6f0c820e5c6a38b9926ca33d28adc78b0c7e19043bb915b0d8131fe322863f1a864fdcb7191ef06de459c10f82e92a6a0cbc18f8a6f0c8233dc63f83b9072a5d1c2a0973eae8f37f4763834525aa387ab9fd3f70c8a18fc6a191ef06de459c10f82e90da61b941528371168a3614197878b0eee456a8b3d3f72e66459c1cb83ab18495cde22d86c0ae671b9436982a6a3df350c37286d323ee0a9c8f756e3a7ee5b8c9fb8d430da61b94a2082a72e653126369919918915cce6a1837325ca314ab71c2850756459aad2c3a317194d969b2954aaadf4684519535786ee4d5aa25cda11c8e0a2c72153f78dca42ea146c28d1c8d4f866f28e7b836a36826a1ce7b1a865ce29bece2b1c5a0f9c712523d84b608f26a1cd43247a2cd2190ce430642392291ec7770f1a0cd402e942d171a0eb465851aba356379286fc25721ed39ee1748e7b21be19043228257047a0bcc59a83531a861b943c68777066a41948f7d2e522cf314c1c98cf6a1bf39ec59a877f0f1a071c1ad4e7b85d21904322926f1cf6096c86f50e191d610626a1c04305d21dfc3c6863f0c8a438412e821f05e643dc6a1835aa1c329bc8b3826121c25ce28b3ceb707c23a8a8adc4610a914386320864524de437e9be823c9cf71b6c369875f0c4e1d82608c77f0eee1fdc3aa87f494df0ba43bf87770d0629bc608884b0fe5365602186e50da60a9410b81090119363e252840e9b1b1e2c3bb854a9b0b18fc322804304ba459c10f4d838c82190c2b884329a87190432282c3166a29443bf878d0c7e1ddca1792f1066e04740ee970523d11436022863f0c86115c286837494df1a0c36982e90db629bc3af87610f1618fc32187772d1a143c30d8621247929be5378c119a8630426a3c63f075a2f9a6a1c63f0c820eb4b994ca78f1618fc3218777227e4fe40be81750a92151c64fc5d5081d29be60882e90da60dcc5379199193d29be1d38a6e993f0ba4341884b18931b6c369875d161e043c1ba4c118d060ba43bf86db0c7e1b4c32087771b0a2d145a18d8f0d0e3654608875d0ebe3e243f98b0f021e456a608c2e90c7e36143208d8f0d0e212c6ca4b358efe1e34320864506ba0b0c8704921a7c2390a326c7c10cd516c607084e285d7248432642e98c7e190417482eb0d76297490f87ef04ce1fac1b9843908aa116c3c587770a9201740a081130b612cae76e8ecb090636ba2d8cf051dce38842ac85b085d70ba45958373166a1dfc320877718920bac3f8884718221a1464f4c118eee1dfc62482eb0fe2211c1b986411822327e65383a71b1d3046a208c4905d61ddc3bf87f1108e1bc41b986e50da61c6464f8d43273e1d1416e8c109a87211c3bf878b0eee25a469d8939218a32c4334879f0f8219346b483f928c6150c302805d0b05327e38c87770efe312417587f1108e1bc41b986db0dc61e2c3208411193e1d144b489391a7632c43cf864d07f2150c2e3861b0c0a15fc26e8d469a77259c42b896912721e2c3bb879b24c219342e390de993f51043bb877f18920bac3f8884706e61b9436982dd05ce304664f83a70542304264fd4410dca1b4c1508c52989f03f404642eb8fda0bac78b4c498c7e0dcc64f86d32e3a0e9c6c24b2b966a313cab749b18bae41624bfd3f71e190bae6c194411cee0dcc371863f0da6190432186850c922cac5948ca71db2081c22c852f081e31241ba897f018612da174cd8d05d20baa469ce771d4a0a2c6dd48d19cee3ae41928dfe85d7190431f86bb0efe24ca174cd8d180a350c320863f0d761f5c52e8b350fd2234430d861f05d23a7474a8e471d3605a407c84490b36248c17586bf047e098412d8e611cf600ecb4b42eb8c0a186c42386830db61b8c22a84dd1a750ba630f861b05d2512c7288e491ca61124127816911a50ba630f861b063e4eec17582e907c226c277ac25b21ed26c67318eb11c923abc01d81670892166c4919137009e01344d88ead1cfa096c8434d7b8efe1e2c3c687850eee071c0e091ee91a3363446886410c7e211c35d4c058c7e190404280830d7d234631f8d8d1a862cd43228d7b2df63bd4320863f0d761fa43c587770a8618fc32086bb0fd21f5c3bf878d0c86116c20786bf047e096c1ad835f11a230140ee973691a33a7474a81692b4a166c49288d1074e0db2ad2c641089210fc74d8e99254713ec8514ef58f1a18fc32087771b0a363c62992a3066a32c26bdcd8d1a86190431f86bb0fd21e2c37286d30eee150c22d86bf1ab309841504d4d8c82190cb714d438c8218fc6c686bb0d062cd43bf86db0dc61e2c3bb82dd04ca42d4b9f808508be115422d8461060a13843fa94130a8634ee3c5863f0c82171c30285a71a8e35ec6c28d431a76356437995a49a8f35346c78d470f36))))) (q (q (q (ReplayFast.packedGroup 6 0x485e116816f156e5e0490b8dcf01225dec05a5217af02503c11691671dae4d540b7888300a250c40528e67049a06fc726815f261204cc1428113022a439c70891932ea2578c15592171d015e06bc09354a81f4d54a07978181e203a472681bf1b9d503e18f816f156e5e0405a800f2f2644fca0787ed1db1503e098940eaf2705bc441815502695e06116977b850a5dea624c75b18915dee131810f060a1d6c76c53559c624d54116816f1106188c30e8ecf2a323b4a9aace4d1c6205bc441933c845b08b474b930707ca3932983c1310f161ddc2a58ed18c3e3b62635c63f0c8a0a141458ed11ccd08b60b788ad26aa3a04b9a822d156e00e49838dcf2f0236b4048977b1c9a31acbc994d9016a31fc1428ed31a8611e473382ab0482071c30c96991c223b3cbcbd52510f15e4e0ce81c11c6131aebbd8e4d02164c1c6e797811b5a0244131816f115a4d547409735156e1b6c37286d305b611e41818285016a06dc76986070c3e31ac3ae577ba60e373cbc08dad012205bc45693551d025cd4026822d156e00e40af977b0352399c12094c6af03191431f92f11cce4c1c9aa8e8102de22b444186db0dca0c9ca1d8285229a027c7188117033e04cc0af81571c9a384423c834505b54c1e0b788ad26aa3a04b9a888300a250c473397811c9a057c983803f013a439c0898327035604ca983d3551d0205bc4569735286208b4bc08e4d02be220c55b8dad03524c1c73382410202098c17e82ab242d50c6028826302de2adc31f8645008647dc10f92f1063e0a146d681b5261250c40ab8e3128923842bc0d35519355cd6766863f0c8a03ec07780f51d2e373c6d692f12f02399c142943aa6ab08b4766825921ee4d5407d80ef1d2e0b146e7422d887208b29aad355069238440ab9793007244dc449943ca6ab096487b82ab0c7e1914bcc889310f64d5474b82c51b9e5a6406b8dad097a130c9788ecb1cce35341268ed6a6ab0d0c1eb8ebc82df223cbcc816e9b2b099c3f79734845b18fc3208ecd0892465c76787ef291d05be740804d117200e43bf86db0c7e1b4c322979700a60d140b7935510720ba476c8c6b1dae5d44123822d0cce3b2cbce822703f2399c021944123ee097c10f9413109a36548c284531d9a1d8476792f102c636b407a885eaf3b3af43bf86db10720ef4174542581f207ca116cebd0c8208b411582b3077e07e474b8b991cce50bc92f8d4298d73b5475e877f0db63b6474086e30f161b9431f86410fd6420ca4794391d9a11542308e9705a63b2c26e857f1d9e0acc2a984c118d54d569aa815f02c639343068ecea6ab0d1475e88b9007218fc32294252f3a3b5cba8979526aa07e4733804323ee097c10f925f2f42373c07680e92f3d5e8602986410c86512471883811732199c76584db0af610dabced79d068a3af40b78053009a22e4bd08e6703f24d569aa81df1b9d5e86133863f0c8a010ca20808d2e6a10e4766885f01ea03ecbcfcdad25e23a5aa12c243048e3a5ca128ed6af3b05bc029863f0c820214bce82410486091c7338e971dae361490f579d81ce02141a28ebd009a22e431f864110be5d4476b948f28821fbc7338ecf03f211249aa8ecd0206373abcbc88f2f2d5e6e2a786410c8615542af8ecf2d5e3b2abccc3492f2f50f47085795809a091c42f5793809a012c74083491c21509631f86411db21faca1c526f844a0d949375217809a399ca1281f9242d5e463438ed6af1f18fc32084392ea25dfc76b575188725d44220978d9b063b2a19bc78d0eee0cdca1757858f161ddcbc28ed8af175e2476b87db1d9e189476c57898fae18fc32094391db15e1e3138ed8af0b187c3128542af073b643138eccaf0302748a6577f84ca1d5c35f577da82a47dc6f8831f0352057c099577b9a860a140d780b4aef302443208643290e52b476684bd098e53cc7655777851e4bcabbac79f0f3a31026bfc6db0dca35fc77a577381d603dc6e5577184b65cd2bb7c6870d0a2fc2bb6ce0d023a37aabb5c05100aa0b6abb4d6ef14d95d9e02086450c86029408f8032ae771e3431f86450eee5bbc19a833725e25ceabb2ce0b1c3e199c70954339c9206aca198b3f1bd95d8e59f807129c95d862d691e2aebf1b4c85b575daeaa3b72ba9d7531c9d5d6e25e90a2aeb3098c371878b0da61ddc25b8547020e4272744ce89089a112c7754e899d123c02babc441087e3c02250c63f0c861282baacef70cce3a12ba9ce450cce3962ba6d74d1e2d53a637c879b29d24982ba8c447089a3b3aba7cecb0c9239a2ba6ce910cce3b9a6cac6d30dca467c36d808d05f654446ca82a0ae8f098c6b3573f9e2e3b643248e76ae6f248472c5403831e064487353e3a4224ec62ea93e2a733076c1c651678c7e190422f940294f31fac133877f0c7e19043bb921f14f2459a9b2c01b01894d5e2308d46a35746ac977c1a9032e378a8adc6db0da61d7c3b191cb04ce5cd26a3c2652d6d350e31f8645273131fe6d684871d992d16371863f0da6190c2ed84b7081d29be424875e85d329bca3d82e894df1b943c68c7f1a8e2d148ad93571a8e2d1463f803f1a8629bc17486db0f1a18fc36986450eee4bbc1b78371067646149788760a5df47dc9778cb0a6af4d5c6a38c7f1a861e2c31f86410eee099c36096e308c215245a29364a6af351c5a28c7f1a86) (ReplayFast.packedGroup 6 0x1dfc32090a30afe047c022863f0da6190c72a8efd1dc205cc2a990891a4e34a455690e7015a103c22d8f0d0d0e34b41b98d889857177408f816f0efe1b6c371878b18562cfc04f80572e2653240c984dd0446442c5568ab10bc20ba2615c5dd0b8e05bc29b863f0da619043218c2b09d2115c207958b0a12428ca7a8c7f1ca6393c26385531a4a349c6948d2b0b9a1bc438c8d2f24ee53dc6964c7f8bba53d4274877f0db618fc36986410eee189c9f8883105d23c642e68c7f1a6a34cc69886f10e321a1469d874298ff131c7734c2b8bba1b8c2e3816f0a6e033436d86d30c82138c25b90a3044608363c585dd0efe19040b790a30afe171c1068628844713142638edc841b18fc3698641041a33ec6998d310b9e34e4a09921b2e3a212461582e91a6e34d4173872129d5083636985cb0b9a33e468285e124360ba20b7c77f0db61b8c369816f1be2083476982231d9e373c7088e31023e36b476a8ecb1c9a188c312859d216e3b3425884e31062131453282e918fe3c6467d85cd17453b6693180b49d971dfc36d8dad04463b64310883105d2083476981b30dc63b547678dcf0b3a312476584e7098e2edc2f08bb49db33844718820d1da606cc7678dcf1b5a3b540b78df1023e1b8c3698ecd09625c3c90b4dad82de37c47088e31023e088c1068ed30dc61b4c30686091c9a12c40d98a651b5938461118ed9044638441068ed32f0a39340cd8ecf1b9e3b542dc86e30db63b3427184c5176d459e9ea81889b5b36b47678dcf0446083476986090ad63b3463f8ecb09864992767c2231d9e3b5476cc60b1db13b3e8b3820d0da61b8c76784b100a205bc6f897671c623b4c0d29354a2cf0834769805102de37c4bb38e310b721b4c3718ecf0962529463f8ba69daf114c6c14ecf844638463108ed88b6315647494223a7ca0836111816f1be21dfc31f86410c8614cc767820d08721124226843f1d9a3b5c765861b0862140435d836da43e24ca106c20d28623b32106c16f1be20db471885331d9e399c6e7811f0b6213a476c86051daa08348b38e1100a62cfc6d6859323065de28b3c16f1be213a4767811f041a233e2c9891d111a05221b6c36d0b62233c767941d0baa459ca18c61b1db1459e029816f1be2010408e90e7011e3b54766820d22ce03e42c9891d230245ec452948703e6373c0cb9354a83b3b544678ecf1c225e6c08d8ed90c363b34983c4491c4516c60b785b11be149fe3bf878b00a6015c2c2526f80a249fa90bca651b59459696491649da304748734ebd8c7e1904a0e4eab863e017274bcd830a853a060d8815903e5399e028976698d7080ca744c498c82190cb7f48cf82de14cc6f845b182ce14cc767420d9daa05bc6f880410db61b8c32086430a9e5e6c2a98e111d96014c21b85b121cd05be0b78eab041a3a5c98383e71c990db63028ed884473b44726420d844608341b68dad035206dc7268ed11da50db60b78eab119e49bc740836d166a578cbc148cf844608340d58e4c86db31240b78eab02620cdc73383250446058401c86410c8a015416182571d7a2cd46359137119e0db41ee978b1c9931ae083803f0efe19043bb84392ea2459cbc7808d1dae3b348e69502989301340249430844705bc7558131049e092c74b83371ccd08366248ecd02de3aac0b0820d1c2204546358133044603ec59a8e96844704540258ecd02de3aac0b080390c82190c4408887111a44dc21c843d1d965304219420d98923b340b78eab02c204c401c878d0c821ddc0299167242e233c44395e32e6a373c024885f115a088c7338339064a51c40998e3102260054104820d05da36b41458e97170a0db4bc4979085db1914321803f2de9088e6248ecd2bc600e48b3816f1d560584b9a8dcf0092217c55b9217110e014c09886db0dca18fc36986450c86010c19b8e9704460c7c0998113001e045c0198e31013e36b405a82852df6426476b87611d020b543a082b516e1088e0b78131066e3a5c0248eab02c200e431f8645067a4eec1118e811dae0a141765735a42e221c029816f1d560584b9a8e67008651247188117064604cab9ad217110e5cd474b8c491d9a578c8b3805302de3aac0b08039064a51c40998e3100160054a24885f007e22b46d6828b04115cd60b78eab02620cdc733947103a238c2af1c0ef01f2373c0e28e4ca42f312476688b1242e03ec07797351d2e50c66e78e81281f095c162c2c521ed485e6248ecd22ce05bc755816100721dfc36d86d30eee44dc027804d00923b2c7408dcf242e022c229845521ee3b3c76b87f7058a1f6c74b87610e822fc290bc03918923b348b3816f1d56058489b80491b9e013c765800910e2243c3208643086212f427b84f108f6485c05a9355a94a36b290bc0491b9e0134740828505ce578c74b51678872112421e978d1d9d31ae0b783231d55312690b816f07c63aaa116c97d0fb905be09887770f16152c6248e97281e393407b916702be4d54116816f11062adca838dad18d602d4984800f2efa0c9c733540faf0e08b2624c22d1892459c90bd7871c99459e9aa822d035206b46d695071da5312611691671dae4d540b7888302621e3431f86450eee485c6d6803f013e4bc4733833b064e3124726815f0266044c08a90e700a63842624c6d30eee541c40b916702f244fc9b389c11891)) (q (ReplayFast.packedGroup 6 0x422c18f8e271c5638a414492f2993b041437184110db6033427089d30b8e1e2c3bb94e71c622cfc97094131782151c31f8bb90f3605bc2e38d3113a619045dd877f0db61b8c3c5858b1be216245da87c10c4a16b4b368bbf272a2ef2279c6e30db6033427484e101de012431f86410c86389464e8e311c0a2ee45dd89d3167e0bb46f2811302ae3b3c22c840f08f64c3ca1a8887047e1a244878e5909e61cfc35f4ecf8b8e3dfa64ec0ef1b4202442438c9d016d299612d82d482531b8c04a84110db6033427484e1087a03bc31f86410c86498c23d8487081e021422d948310fe244c27b8bb70b922ee45dd8bc10d0a504c0658db881a705bc53280d31c4a04a40d38e549a6b03bc32090a3097a34ca094c53d033e3792069ca6502de04a4069853d1a693b2e78b974b1df134d60b780cd01a63b2c69a91890dc6128436d84e11d9e181c0b784a10a5e49d40ce8db31b62485c6db527582de12842978df51bf637dc90bc4c319f14626765852f0efe1e2c303857e9d9f36bc0ce8df29d97128402286db0dc61e2c3c6864100ae428c73c91e909c614f42bd812e9a6b05bc06984a11c6a033471984c31c661b8c0b784a10db613842978e370efe1e2c303857f1c7633e62a98eca81a7033402286411a6a428c67c80770872115c22c974523d2044c08e8ecf0c263b348c48e331c6a38ec26180d2a313429c0d28efd1c46386a853cd9d1c4636ca767c6d30dc612dc3bb880f1d9e3c3c0d28d9d1b5e36cc830c5591c453b3e7198e351c72130c1064d8f8ab215f267cc6d30dc618fc321840f096e363c0d38cf89b1f367c0dd8e389a6301143c5863f0c8602240438073010205ec698840e9a6b1b8c36d80cd1a6a138430884e69a6b1b8c31f86d30c86113c20784fb096d04a6066816f0db61b8c3208c2b025223568518e790bda138a094c16f14ca363c615812911aa3b747198d3501de11ec2558ee1034237cc29b8edf089234ce278932112112356532812902de181c30686e318561b6c06684e11b1e235423d8ecf01de10f40e484f1121a2424448917b29a2520c71b8e01001e4c4a698d6450f161ddc204854702e60cc40a04d298c263c3a46ac78b020a18fc3218777081e032c06385470112116ca098027028256141068e390efe1e2c46a81c90b0908361068d050b9a33ea46acefd11aa060466185590392386a46acf0d0c7e19046988d330d0e1e9c69b420d8b96173c69c41298dc605bc61586db019a13846c7877f0f16429c90b85370a7a15fc069906108f64624094816f0c7e190c207845b29a221e443f918111aa34a41068efc9a5318fc32085530bce349c69485910d0e3c328c4c20d1dc141863c5877f0afe1b8c36d80cd09c249d476e8edf23124184a8b5275a6aa04a67758ef10aa616e469240d38f161dfc2bf86e30db603342708e371c6638d471c855301de34942e581292a2e004c0698908a42f05bc8538c2b1b1e18fc32192171efe1164207847b24ea378c0dc8e38a4eb49d47708ef126ab03bca68887f1226525a93ac1a11bea37cc931c0ef087a5434a6852178c3e39040cf8dfea14f429c71d518981de13d2853c19f034e37ec29e8f0a9b1f30ac32084bd21463b546158d8f1b593b3e6158dad8c263be26c7c641097a428c26186131dcd34d631f8643081e116469a853d034e3b8269ac78b0eee373a615c63f0c86115c6c74a65819a05bc36d86e30c8229946158dad1d9e027ca6484e321463b543bf8ecf1c621e2c320816f0db61b8c066809f2992138c85185891c9a041406394e7282601148539183231234d417481c1107146260dc8dfa9a6b1efc320816f21463b340bd858b0efe1e2c2c486e30db618fc78c85e11a622ac431285ad0f3659b469b93951a69460e7858ee10abe386a853c6db0dc60334271877f155a349469785cd1bf23c2c7788e1b10da224c0e0940310f620e47608cc32a3e0efc1744ecf82de1b8c3c5863f0da6190c3bb8ecf2e8a103c2a38623096d3b3e066816f0db61b8c32084a109c6428c7678ed584463b4e77984c31dc53b3e0b7852f0c82428c3c5877f0afe06f47668eca85d71e6c37c82ea9d97187cbaf8eca9d9b39ec8534ecb875a34ba73dce7b0aa615547094e7b9dbe157c70c4dad94ca05bc6f28dad1cf6393631f8643013e12ac93a94b89b5b36b46f24e3180a604941764e038c7e190c22b84a1081e39542528e02985729940b7878b0eee30ac2508e118c12151a701c1b71b4130ae5328c2b1be31e2c3bb860d1b9f181c2a34c2b94ca05bc6f28c2b0a5e36b60dc8e549a771fa435d4c2b94ca3794066816f0db61b8c3c5863f0c861ddc61584e1089e103c9e98e7a98573944729844914ca37940b18d3b01de05bc3bf878b0c7e19048518e4f098630ac17681250b0a38142ac8d271a5234ac72c86891c0534ae3c5863f0c861ddc22d91ee985729946f28da1036e39543028e5a94cb05bc29b853d185634ac53281c31caa34ec59f81bb1b4134ee7288e53019a1b6c371805300ae49fc70284e12312393a532cd2b023e14f47858e571b12299469d4d8982e6422408f86e30da612dc05697630326070492f4d2b8a7a18fc3218457081e12946958f0b1a7706ec6db4d2b8c22183c72d4c2b82de14f46158e5518fe33e63138f0e98ff1774371853d019a1b6c32084e32146088c29b878b0bba) (q (ReplayFast.packedGroup 6 0x428c1118ed30db61b4c22d875314ca4e5c309875c94cb1dfc30991c2929b190425e90a304463b4c3c587771b9e190425e90a30446183476948d58d764e5c3a9cef709863b92102c16f040a1e2c25087771299165e0ab9232840b05bc61580cd008a0814029811d037a47a2102c16f0a6e190425e90a30f161dfc2c2863f0c86115c20784e90db61b4c3bb86111d9a189c9f885091a525d8441882e90e4a08122bdd74d15ad08165e38bcf17962f3437c927681b3190425e90a30efe1e2c31f86431c9e130c2638e511cae115c2508c2b081e368423d803701d25364437918101b214dc729843f040a38142c285592a4a05745e4823f0b2e1a343eb96b71cb1081645d8da101d200dc02480cd040a39642ed8d7f1c8e391415a8243044e31ac0fc8e49282a390a06cc78b0eee384206ac0d302de035406c8e4f0ea618fc321844f081e11ec3208e792146015c06686db0dc61e2c3bb8e5109c615ac2bd8e531c0a112446a93d3167e34d471248d588f61b8c3698da1096e536429e886f2cb237923a9c63f0c861d4c72740d982de18fc36986410c86036422b84a11856103c46a958b0c4e14246948bbb17725d84bb78ee491ab18fc321875388ae103c279c64125450366066816f0db61b8c32088d5019a1b6c371863f09c22ee437186db019a138431f864302de036422d840f09e61d4c2ea8d308ea705bc22d863f0c821afc4e98643081e1a0c3718e0728f21d4c5a285c718fd13ce06686db0dca099412d8e991d060b5415a8b6681b3033436d86e30252138477286db0c7e1b4c32080d885131d748f193fe82531b6c371864111a9035606980cd02de1b6c371863f0da6190420881290512299406a84e11dee03665dd8c9d1771035606a863f0c86115c207847b24c9035661580491b72110406c8da701da094406a81bd09e52536311854689e730ac6ce84f31b3621f60ab968089e730ac6ce863f0c86115c20785371b664f342ac84fb176903560768457185601146cf80d51b3a13d443c8885112235ea06acd9f012a09440768441021a0124066805322fa05b48f48113023a366ca1a81611b52422c12f8da51b460ad40fc80d5269622fc43e40d9985636e422b80cd008a13cc6cf809501b201945188879110a22446bd8d9d00a647a44a6811d1b5205846cd40d99856110406c82ab21be369415d8dab038e367c2088d9d023618443118ecd214d13ce20884f281b330ac06680451b3e025406c8879110a22446bd8d9d00a647a4089811d026a366a279c63f0c86115c2078c2b09421b4cac586110c4613ca532c41108b63b3c07480ed14ca30ac2ed8da69d9f18fc321845b081e11ec2088ecf10de53646948a658c7e190c22d840f019a1b6c3718a649d9f18fc321845b081e11ec2088049019a1b6c37192651d9e29962708db1095634c44e9947904ca096c5328e9b056a3a12767cc2b1d9e1d546dd4d7ba61e046c6cd93131af53b3e442863f08b6190435f921f047e09846d48da3007654246358d9b1af714dc6d94d298efe18fc32087770c4e142431186bb243e1fd2532c63f0c86116c20786db0dc61b942708db10956274c6988b6714ca51e22edc63f0c82176a635c43f2a250a2631f86410c86394422b84a11856103c6d0847b006e024407480b710de21ac8bd80d505560a2477a8e45056a391c2edc75921690a2644280491cb211041028e530a6e37949878e05051239240b082530f110a261a48e4505760d147254205888222ec024878b0eee162ca8a85471c925054721824d2a4a38141a283491c96531472241298822034c06686db0dc613a42708129040a05bc72a852f082218fc3218bb918d60a24341845b0bb631fe1758bc098d7394c208877f0f1638142c2855917690a263208bbb0c7e2ee43bf87771cb25d4c3438bbf06921fda102c1290dc6104436d80cd09d21384069816f040a0a24694841118d631fc2ce8bb498ff2edc785877f0db6460c2f082e9038e20e2635cf0b08221dfc3c58efd0afe154c5da4289820a1dfc36d878b0a5e14f42558d2b0196504c5e086070c3e15fc41891e3176e2ed41748963177d08160b780d302521b8c20886db019a13a42708205051214bc30384f38efe1e2c2bf81bd1d9a2ed2144c6e30da612dc7158c7f03863c2a102c6e308221b6c06684e909c205bc4e980450da647a42798205096e38aa102c16f08221b8c36d80cd09d213844e9804523d213cc3bf878b0512044c07780490a5e0814303857f1dfe2edc5da85e105d235ec41c420582de14bc3038b4f0c7e2ee4208877f0f1619142bf8bb50aa637eca40823f040a087c73944f388221dfc3c58537023a16145da853d1dfa156470d42898dc61b6c2709413178218fc5dc86e50da631ac1534129882210f4069816f02520a242794e2b8f1618fc32187772e86103a144c5c70dc6104436d80cd09d213840b7863f0da619043218bb917760a2425b840f1746116c2438db9193b1a143438bbd177e212c3ae428982de171c37184110db6033427484e1087a03bc0248105193a2edc6f88d3113a61024a3c823f08f627443208bbb0c7e2ee43c5877709e224343c482891bc6151c0b085ad1c5a2efcb7186871c7d0a2629b82891c6d37c65d180cb0b92504c5e04289820a011423d840909e251e4486823f115e1e24a9281691c0238b402e9415129a) (ReplayFast.packedGroup 6 0x368435f8e4f1c92391c4a681a5047e013c21f816918fd02ee028814f08ae040c05d828d2c3a30ac6d084a11caa399c71281a50a6e394c32088d50176503cba98e590efe1ddc72487f70fb62faa146c28d029e02ec3ad8e5909421e2c3c687771bca151c701969323ae0ce49b340bb88ae040c61584a1051a390c3c58777289602ec6f285471c0631aa05dcc2b1b42391c07986e50da60a34151944b1cb2190446a8e4f0882013c31f864308ae103c23d84a11caa040c721824d008a14dc7338e530176389472481a502ea261c845815d2ea6381461b85b903be395a0a7ce59051a390c126803b00a20114728844b029e14dc72982c51c8e364c69880fb0d3a22bca928e05023a439c04e944b0692391475592f28d3b03ec486853d1caa13e423d8487294a3682162c14f1ca2014402286450c860b1407a8da1013a00cc08e8b35029e014429b853d281e040473386e50f1a1904131909d089e5d4c31585f703c60ba4725838f06db0eec5cc42c5851a390ca078e450202053c29b8e531cce3964728844b049a00ec02880450c8a190c1628da1013a00cc089811d1c0a057425942c59c8a013429b8e531cb239442258e43049a00ec162913712460db4a678e4886db39647218e4500760b140fc8263213a113ca368e4e858b14dc72981691c92098c84e844f2ea6102471286410a7a395424381a51755053e72c8e51089637940a78da101ea0b141b6816102c63924b498e5286db0a34721940f1c8a013472c824d0076011442f888306da4b9c712436da81e391402886450c860294a2480331c0a044c25942c59ca2053c6d080f51bca3964225828d1c86093402880450db61b943698d930ec2512c1518a27058a512470281b510f90b166d091ab16b1053e6f28051008a1b6c31f86d30c8a190c07e809d0066044c0a7816102ae058c7248e051ca6512422c96931c4a103c7238d930ec21a741b6414f80a2190c3228045013a00cc08980fd1bca394472c828d1c8609343c58777058a03ec723940f1c8a07e40a782ab058e16cca248e250d3a2c040998881110e21a4458934b0412393c142844f1b064f4c9674b019bca0c9c721469d834252e472a45b3a81e1dfc3c68362829f503c02886430c8a011404e80330efe1e2c3c6926d029e04bc0eb8362829f1b6c371864103be053cada42c5a94a39641468e43049a00ec728844b058a1e24486885f110601443218645008a027401981131bca11ec2558f7f026e475cb498d9309f10b163c5863f0c861ddc027804b1c9e38142278d8323dd0a3672c8051008a1b6c371863f0da619043228643051a394422582c51c92094c67c8e551a52379419b8e2b007205847238d930ec212dc07d80fd013a00cc0898d311ca616cc3eb81b9286a2c64bb78b008b6711647288e4701f6364c72c844b008a190464f859f0b6639e40468e4f04aa013cba9869c9a63392472c877f0eee162c3ed87f7193d34a667c8e55058a392472c828d1ca21dfc371863f0da619143bb85371ca61fdc3ed8c9f25e2368425b81bb090e2eba67cce59058a3924146877f0eee14bc72987f70fb6327c651c53d066d327e36d86d31b261d845f842c59cb20a34728863f0c8a097c8fb9415043e0c7c6f28c4f1ca6058c7bf82c5193b12aca5242c580720a1422586e50da6368415280f5036a4c24bca82c51c89313e02880450dc618fc369864308b214bc0be840f189e12da146c051008a1e2c31f864308ae1284081840f051a097c8fb808d02fa5912146cc2b1b4232741428d430519327672482530c8223547278441009e18fc3218457081e11ec6158da1017614dc6f283371c0605847238c7f81e6261a05dc63f0c86115c207847b185636842508e550f161ddc72985471cce38940d28093017621bc8c094ce81ab034c06a8e5a98d714dc6f2863f0c86103c23d8da1008a31ac4438871116202f405d80f30022391c96896931c9131ae6f280510dca1b4c320930f2a1238147248d8302e24a34845975316ad2d9e133909c94cb30ac22b85db129a368472380f30c7e190c207847b0a6e36546f28e491c06058405e886f110a04e418f93bb23ad253631f8645050a5beca25436d88f6394472c844b0c8203ec27c890d110a04d4987815502c238140468e491b060964ba98be881ab05bc06a894d14ca0db436d816f0efe181c371878b0c7e190c2ea840f089e15fc26e8ee71df23c1478984c119f12d1631f864308b6327a532c36d0c5207346ee494d82de1e2c06a836d0eee12842a38c2b1bba399c7878dbb034a39021b6c62306d9235626990a286db14bc29b8e2b008a1b8c36986450c8612dc6ee8051013a00cc3c5878d038a06fc09742898c82328c64b4205889e327a06ac16f0c7e190c06a8457081e081414491e30a124ffa144c0d508ae18fc3218d29081d081631180d5808a1b8c3c5878d0da6191432180d50a6e14bc71584b71bba014404e81c5037e4bfa06cc6db0c7e1b4c32086bb1a8e1d8a06ac6db0da6035422d828881ab18fc3208643081e17543148d31168a0db435d9397039a376a069c16f01a6035410280d884471bc493b420582de0814532894d0a7a05cc32084bd2146088c769863f0c262d1446a836d8efe18fc320836d2ec12d1630986d30dc618fc321840f096e04143bf86db0f1a59b40298055039e0d8a532c641097a)))) (q (q (ReplayFast.packedGroup 6 0x38fc019809d1bb612cc44482ab25e23a8caf593fa9aa705bc61586db0f1a18fc36986450eee1d846a3d2f1066934a669480b89a6b02e43bf80bf0eee1fdc0aa816f185601740a082891a0e34a66948d31836638e2683cd0728310a260138c2b008a1b6c372863f0da619143b0828925e24534204944e9a53066405c4d07a72e0352144c02700461b6c3698761229a041c17c808c81ab02e40b786411c3e0354749854f1cf105560b78c2b017e3a24022878b0c7e191432187770112021c039808102aa103cb228547027611ec02e921127d60884019809d1a0e0a2471f88891bb50a263bf87770fee3a2405c93970e7e0a244448dd31baa37343ed8970851338dc71a828912e1341e05c81f102de011499f8d071a4a066c71b8e2722ca3802692cefd1ce2459470d4d078512066c9f340bf82de1dfc22d8d2b017e021c0ba8a5d2d6e212c8bb40bf8c7e190c0b7845b081e02e40f886411a5202fa2dbc44909e245ac2c940bf8172341c31f864302de116c207847b185602fc76e85b704ce099468fcead07ce3a6205fc63f02de116c69580b9185607c432080bf1a3e5adc69286be9a3f07c403a826704ca2cfc9be40bf9a0e02e431f864302de116c207847b1a5630ac0f880bf03363bc42db826704ca4a822dbc63f0c825adc35f87d70e7e25c205fc17f017218fc321816f08b6103c23d8c2b008a190432285b71a625adc35f87d70e7e347c029811d017e381a698c26704ca349e75783e71d3516de21f80b902ce18fc321816f08b6103c23d8d270e7e16dc27c4d27887e059c31f86410d761f5c2cd9181268d341e31f864302de116c20780b90c8234c476f8d27243e42d46834d31817207c40b786411a53428cae38e789a4f1cfc0b78d2b017207c4615845b0c7e190c2078d27167e38dc775847b0dc610f427c890922f653446ea80fd1c0e538c1338d079a0e3a72693c07526c65adc692c84b0c65347e4b88e351dba16c62d88e148a1b116c31f8641243e1434b714cf999f2341e1f38eb099f319048418f04995322bc6dc8db31b46059c6544c9f817203ac320816f08ae4f3473c8c6b18964f4461588af193e36e46d98d9d1b5e368c2ac8ca9849a15f264fc16f185622bc05c80eb0c7e190c22b840f08f60244a6c886f10d61e248bd869d0556034261bc64102de115c9e68e7918d64f443c587770a8e30ac05c9415115e30dc0288103213a08fc1318c7f192f03dc0788da698ff312ca634c6baeae3b7c2268ee49897059c0ac8e18986f22bc9e88ddb1baa371c6cc8dc11ba211340b3824d01e2363a607c7411b96130c74c4b19809e01347414b019dee121c6dc4a65890e5362513c167129b059475848af807600dc6d14889809202e40b78641096607cc15588a1114e45ec27a84bd21461a7489b803b1cd65344734469d847e43dc72f44b3ab62514a175c0f928890b366df8df31bea130c9a8414f807200ec6f3412d8db61b8c71e926c81ab38fc77b8e1f2b2e034e780944d1dc902ee31f86411a3a347c3478d14817305bc06a80b90176034c0a7812c858b387c2208e12825b18943bf86db0dc61e2c372878d0c82072c0e281bf039a433c2c18e791d9a189c74484dd058a04b47788ee11d823c2c2608381198504b61628ecd0efe1e2c2c182cd1dfe069c09642cd82c24fbc70a42c59d9a38dc7198e011c7638d40ae8e23002e54a2144ce371c7e1f6c716414f8172187c06a41298c82325c144976f0d1e3282069c16f01a6035405c80bb0c3e04a43c587770c4a151a094c6410a6e37540948e791ba2053c2a986131bb104a6a2186270251053e6ed86db0dc618fc3208e791ba2053c3138613108e51ec6e984e11bb232a46a984c10d0e349a0a7c6411cf237446ed85371baa113429e8dd70db618fc32182c5081e0b346e186271896053c6e942cd8c4e3622162c6411cf2374429b8dd50db61b8c03b84570812374c270814f1b862cfc6cc8487174a34342e68d06829f05846e081c91bb216e42608d24817702e406a80d302de02ec312814f1baa189c30981c70382374c0948dc11b86112476681618236388a0a7c45b02c20a343bf86db0dca1e3416b8ef506b502ee06a80b90c4a05bc06a80b90176053c3c587770c3e151a0a7c0ff00a2116c0b0863f0c86103c37186e50da605cc29e8e07096e3564a0540bb8172189c06a40b981aa034c0b7878b0eee371405d845b029e058414680b9094229942a3428d8fd65b8a0b0c63f0c825dfa05cc16f01aa034c6e2814f1bca39240b08e51007218fc32180bb08b6103c23d86830f1619043bb8e4701f6093c14696b70d7e1fa44228e531a56151c2248da1129a171c1628e4327760c7c1668e45009a217c55b88830172003c09b42cd9c92391c77a82cd07b6392a162c6e50f1a18fc369877704060c9419c82a3181e0bac605428d9c92391c7288de502c2190c31f845b081e014402286e30da6191412d82611c8a390c8eb828d1ca614bc25b809d0066044c09b946f11110a360268e4701f6379401c858b089234ac4a68eda829f18fc32180bb08b6103c02880450dc61b4c32285370a7a394c0a78e51096e112407e809d0066044c08e813b027a381470393bb02ba08fc12d82651c863914723803b01f612ca0a7c6430c7e02ec29e8e551cce389429b8e5308b6103c23d864118561d5446a90830bb6) (q (ReplayFast.packedGroup 6 0xdc31f8789130e21bc142828b29b242646e3450d84a209241278e75282a3ada21cc63f0c8605bc22b840f08f6190463590a3097a499219ac0b901ee0b740c6828902ce18fc321816f017a115c207847b017e501ca068335006e10e47478dc9089a56fa21cc0b9017e02f431f864302de115c2078289031a0cd401b940d05ba501c07b816708f610e46ed844d2f2a261c42a8ab705be21a405b8011044d10e601b864129b20ad4437886b0f1245ec635975b22750cd637286db05ba0b5431f86411b7236646d282b516da2dbc342850916e1063605c828902ce05bc05e8457017e1dfc36d86e50f1a176c64b8439066a0b540c68da51b32369c15a89bb09661434b828d9e831b05bc22b85db0172059c31f8643081e11ec2d88dcb031a5362457c8a303e50cd621c84570f161ddc2a3863f0c86103c022877f0f1a0144081850d06be0174b228261066910e602a84388b6302e431f864302de115c20788af0b6214341f38e7c915f05bc22b863f0c86103c23d88af29b20ad4435917b2d3122be31f864302de115c20780b90b6214341f38dcc8b6314249b142898b620a22444c2671c0d16c605e816f08ae176c74e8cf9017110e622b863f0c825dc412d850d18221afa144c78b0eee05bc05e84570a8e18fc321840f08f602fc6d980b901e2222455b8289006e3c0421c8c6b1c2e3a1c2d89794911302dca6c80931baa399c71b45b19b661b943698641144e50541538e6d051e2d5a21cc0bd017e36cc1448c6b1e023b7c02780b901e200dc31f864302de115c207847b0f161ddc2a3804500aa16c46ea81031cce503c71b8e9d0126094405b8c7f10de017421c96448b6303c401b86410c8a5364437886b22f610e411e82ab2d3110e611f8259144e5262144c63f0c8605bc22b840f08f6190485188d5097a49946ea413b8db61b94320864504b208f48458343021e490a05ec0bf017207c40b786e30c7e1b4c3208643096e103c22d813b017a3c0477e8db3090e06c45d58ba91d7a18cc3428baf10962eb205ec0b9027605bc31f86430da602fc37184b7081e113c22d84391c56059c1448593123e248c55b88e1017a16c40d981af1b6916c648780f9111216c401b84871dc2013c89b8253049a3acca0a8e708b6336bc02785b11951222631f864117562ea434284f8817b02e407c816f0c7e190c36986e3096e103c22d8077008a3dac7868db9160202f41d585d2851302e40b3813b02de18fc32186d3017e1b8c25b840f089e116c21c80771c56011432082891ed63c347728b011756105c9a842898da61b8c25b877f0eee0a24129824d055222243fb8eb30362121c75e8bae9113505472f8e690ab20d2470442a99b4650546d442898da61b8c25b82a9051200dc45785b1a82a0f8c6d442a9809e4f447708daf055201740d887a713f90a260b380f9226e217c4538ab705125144a1242a99dc236bc0d884871d790a2673382a91dc236bc1448dd0855307c42ac862b03aa367470d8dc1051306c4532413b82de18fc32186d3017e1b8c25b840f089e116c21c80771c5602e40228ef11dd636c477b8edd02ce00dc0d880f1009e04ec154857d0ab2154c1448e151de607548f442a984a6093475794151cd50a262ac85531c2a077c779413b823e04742d88e34817f02e40b780450f161ddc61580bf01ce03e407b82eb1de23a6c028809d21ce06cc154854718563bdc0288045013a439ca528c2b0efe1ddc09d840905125d643fb9396855334ac132813b1c0d02fe3c58777017e151a0aac1551c7206546fc4155833606b46f140d59de206b46fa40bf817e05bc61580b90db61b8c06a8e671c622cfc02b927f2836138423d81550552376c069875315590aa602b8e3118963a2415488890d1a244c49384f91dd63b7470a89718ab2164a346c0470c7e25c4343868d134e01ba4b8c0470c7e190457e89ab0d2a01ba444c63f0c821a3c3458afc8553015c7188c4b1d120aa448989270b363bac6ea8edf098613c2154c6e30db6015c2708055008e38c46258e890da619041548761280e01bc4d289ad1356303cbae42a99c62312c31f864525e206cc6924155a4fe015c02a863f0c8227bc4f489d91c2e5d7406986870d0a25c206ac15502de30ac05f8e89017234a4a0a888927ea01740a0811305120aa468387d701aa34c471f40d582de30ac74480b901aa4d148c0859b1c3239b4025803b049a1e22154c0b927ea3a240f8816f008a4cfc698819b1dfa39c470d92c9055134c63208e371c4e380401d824d009615f42a785591cf238ca444c0b91112066469848898da61ddc6948817063e50543c586e302de30ac05f8e890172011436d8d530ec2098c0838d7b1112059c6258eeb1dfa014c69a909d2c8a02742278dd509c23b7c2618df1176d222636d86d302de30ac3b0810704c61e34372838d0eee205c18f9415017222246bf8d5900a25294204909c9ab3371c6ac8dc89aff503c1a494691b8135ee3c686e5071a38dc71381671ab238a41a183d91c5d356601d8d7a9aa702fc6ac8d531c7d35ee0268edb07560e4c5cf4d599a52505405f80d51aa71e9c9cb4d3580a63b4206ac16f18563a2405c80450c8a190c78080d502ce014c08e8889006602746ed4d2982de30ac05f8e89017201143bf863f0c82191432187770fee289c69a8d291aa6341c9cb8053023a) (ReplayFast.packedGroup 6 0x4bbc0f9441f8512059c1b282a910ca217c441857d066a059c22b841f035236bc2ac85531b3a07546db441f8fae1b6c369841e88af1f5c36d86d31b3e4bbc20fd39702721d8418f8ca6840b00440b784a11d1202d40a786430c7e02ec23d853d031a08142078085051202f405c816706ca1b6c3718e4d294a031c270808f083e00e419a87891c66370c43c9482883f059c31f8df31bc636fc26194d110f221fc8c087891226164c2cd803b156613dc2ab87d926d5081614480b902ce05bc250841f1bea00e42be418d82de128405c82eb294a507a05dc16f0022128405c8205002205bc2508e89016a02f40a7818d051202e40b383650176115c154850d10be2adc0cb85b10a7a37ca2d8c4a10a7a37d46f184c3098236fc0ec8dfa8a1b0a2405c816706ca0aa403789130a19115e0b784a10a7a12ac6fa8df3098652946df40bb802205bc2508e89016a02f40a782890172059c01c885f00de2adc441891308ae1434255857d10ca107c3eb84f90e7e1a2c05d450d82de12846d88daf292e36dc3028dba88af02e40d48439ae8202da0cbc19729650aa601c803b006e0aa46cd428996320d249e8418d8172059c0b784a1008a18fc0c68289083e13c44868913110a46042cd868d087214f46f98039267a01bc719804927a251246e8443991de5264003841b0d0e1754548441f8172059c0b784a11dba013c2a985591de638540ea8e35066a14f46fa4335832a0cd2144c16f094202e4102c0e705d6507c04e94b8831b059c2c9891d11d6063407c80f705d63b7474d841f281e5d520c6c593124616dca2e8edc829f05bc0c68010817b02e40b3816f0022128431f86410c863bdc07c80bd2146113c73c84bd081e153c23d85b6817b02e40b3816f0022128405e8db9040a3bdc07c8e891dca013c01b94c6817b3b9402780b902de00442508ef701f2059c744853d1bfa00e40a740b582de00442508e89017218fc3218a27051202d405e8f011dee36e407c853d095637f42078039089e3b94027814f8afa217c06988831c624cf471f40bd82de004414480b50172289c2508e890c7e190c29e80bd1d623abc6d48ded01f212ac01c840f089e3ab4027857d10be15644418e0f267a38c471640bd82de0044250853d017a0a2405a80b9144e3a2421c814e866b045ca1a414f802205bc29e84a101720cd407c82eb0baa52946d840bd8efe1ddc3fb86db0c7e1b4c3208039029e37dc19b87db0ec202f221cc16f00220a2405a877f0eee1fdc25085c701721b6c31f86d30c82012421c87db16122c842ea85d72ede2a7c59d875d10861bec3cd82e907ba43fa21ccdb3193a375219ac011017205bc42f806f1106249ca678df71b664cf47268e3685130a241288253049a3a546518e6285133adc127824b1d46328c73a40b5817203c401b877f0eee1fdc513816f0022128474486410c8a02d47808eb7040a14f41448dfd07ba4afc1b38ec702720b0c44396971d1d081605c816f035214f46fe40b5802202e40b780b5040a06a429e8dec840b05bc00884a1016a3ac405c80f1006e1dfc3bb87f7144e3a240c68ead009e0a242be93c10aa6181475a40b58172289c0b7801109423a2405a82050a7a37da102c0b901e200dc0b7863f0c861f6c102853d10ca013c6f940b5817203c401b877f0eee1fdc513816f0022128474481a9031a02d43ed828993fa219205ac0b51dbd063631f8643040902d612980b9035203c401b863f0c8a013ca4c885f10de220c9a081392a12003c18f8e6d29ba02d205fc16f0a7a004600880b9035e02fa0a8c7db04a6219205fc011017e02e40d98db4817b2c74bb78b0480231e2c3bb816f017a115c2a3863f0c86103c05f80b9008a1dfc3c686410c8a063419a81510a1614344d580f100220a241618257213a02340b5835c8513269c751401182de011405e84570c7e190c207818d130e054405c828902ce02fc320850d135600dc2d888d511c2004421c918c8b6302e405f80bd0c7e190c0b78457081e0a240c6804502a214344d58037130e059c6358b190b621e24437801082a306343c58777017a151c0298a51186e505464f4011831a02e414481670c7e190c0b780bd08ae103c23d80bf008a190428689ab002202dc73c808f279a054487349878f161ddc2a3863f0c8a08fc72f9407282a088459a8053021e5912008c037016e53640088ddb1b9251b46e845b1831a02e414481670c7e190c0b780bd08ae103c23d878b0eee151c05f80450c8a0144081850d135603c44c3823f1cbe5914110450d8efe1ddc4d24335831a02e414481670c7e190c0b780bd08ae103c23d878b0eee151c05f80450efe190407b850d066a014408188d518d616c458c8987135626961ba87f6930f399c01b878910aa21bc05b808f001e024c69a86571c0116c60c6864102de02f419a88d518d61e2c3bb84570a8e399c28680b901ee0a240b3863f0c86103c23d80bf008a26944d585b1009e279c4f689fd0d0e3b922d8c0370c7e261c3c48285051621bc84c94b31c4d0cd63c5877702de02f422b8547031a143405c80f70512059c31f8643081e11ec05f8045066a23844d289ab087216c24d5cdb9134f14249cb49a58efe1ddc3fb83770275247e369958a91c318fc3218457081e1904027804913ce27b46e88ddb0d0a428c27e89f48873113421c8dda8b63))) (q (ReplayFast.packedGroup 6 0x2d48518b19029e22143c48155087a035475795091cd50556023816f002214bc05c8ee11cd23ab40d69508829f02ec05c800f02de004429785371c5611ec486810f09f210f468f410f8172003c69340bb801e02e407c80f71d3502d605c800f02de004429785371c5611ec25e80b5121a13bc69340b580221b8c36d80b50c16137205ac8850da605bc008852f0a6e38ac37184b70172011c0af8459008a1b6c3208e790ad6360c2a784e3013a439c08981351ab602e4023815f2621011e0b780110c82011c2ce8e78808f02e40b780110a6e14bc6fc81b302de004429b80b91be6011c0078deb0da61b6c1f38ded1bfe0a343f68761272e37f2023c0b9001e05bc00885371bd6011c6fe8d9507ce37b2023c16f002214dc2978e2b016a37b42858046816b003c0b780110a6e37ac1f380b8808f003c0b780110a6e37ac6158d9b017214bc97e8459008a1b94369864102fa422c6f48667008e36fc0289161251a097c6f3828b16ad011e0b780110a6e11640be8045211637a43338d9b017214bc97e800f1bd638ac23d86db0dca190406694d9056a0b544378a41117602349a5825f03f2379a007c16f002214bc29b8e2b08b2011437186d3017612dc08785db001e37f40a78df3008e094c1238ded06aa37a2023c0b9001e05bc0088537008e37b40b280bb1b3603c401b84590da614bc71586e3096e176c6fe80b508f6526443783dd29b2065c6f78dbf03ae378a023c0b9017605bc0088537001e366c078803708b21b4c2978e2b0dc612dc2ed8dfd021e02d423d80452d26457c6df8053008e015ca6c8de11be621bc0ac931e801f05bc00884590da614bc29b8e2b0dc602ec25b85db01721e343bb800f01e203ac6dc8d992d260cdc19c8da91b460c9428485ad0251003e05a800f10de221405c815f02720c7ca1786d302de004429785371c561b8c05d84b70c4216bc2d6913f11a1053e0b780110da614bc29b8e2b0dc602ec27984b6801f05bc008852f0a6e38ac05d8641055208140078daf123e428a007c2a9040a063405c815f02aa05bc00884590da614bc29b8e2b0dc602ec25b85db016a11ec022814f29b202dc0478009001e50d4a5482c500a6360c87381251c650b1632082c511aa3702154c15502de004422c86d30a5e14dc71586e3017612dc2ed80b508f602e40228db9029e536471f8ddb00a2512410fd4a91c3d081602780b902be00e4369816f002214bc29b8e2b0dc602ec25b810f016a11ec22c80450882063443e885f286a220c0078139016e0c7c6ce942f00a6368c8af95091b510636369816f002214bc29b8e2b0dc602ec25b810f08b20114129824d048e06346d483551b4906360b7801108b21b4c29785371c561b8c05d84b70bb602d423d80b929b24d0c1428d431cbe503c6e3415582de004422c86d30a5e14dc71586e3017612dc2ed80b508f602e46fc8db51e1a05540af80f11dc2013c220818d29b202dc9a18dd7001e0a14a0794351a86397a0c6c16f002214bc22c86d30a6e38ac37180bb096e176c78681551dc2110405c8db501e237e40af8039016a21bc55b888529325e5498782531c360634759415582de004429780bb1b6a1b4c29b8e2b0dc612dc05a847b0c82428c46a84bd24ca375a0a7c0f1267a4b1c0cb40bd822e515a05dc1070c8a18fc978816f185602d400884590a6e02e402286db0dc61e343bb833b017602f4b49915f05d6014c02b84e1029e05547098dc11c12130c1938a5482ab02e408a9456829f02e4175816f002214bc77894a91c2902f60b78011017602d405c815f0c8a18fc9788537285a04e44428c2b017a02fe1f18eae817b4d1c05c40bb82de004429b810708b202e402280bb00a6457c1f18dec817705bc00885371bc22cd405c815902de004429b8c2b1bea14bc08380b51c5611ec22c80452d26457c02b8df3087a0b3205ac16f002214bc29b80b9016a06cc6fc40b5835602e2035c16f002214bc29b8155017100460b78011168a02e431f86410c8a02d405d823f017e01ac78080bd04a2091c74e8e8725e25024102823c80d702fc05d823f016a05bc00884a11d121b6c372863f0da619043228643029e093403584ab081e113c1248343047a0d24154821f25e255b2154cde71c1239a408a9060849318fc322940725e2397a035c0bb029e091c05f80b5017201ac05c80bf0176053c12680b5047e0944154940900ce0d2412442a98dca18fc36986451ac23982124c6410c8a08f4155940f040a379c6d18e091b8e5a64837943c840b18fc322821f288254d49cb406b80d6019c11f863f0c8a37a46d28e5f035247dc10f831f050a08120c6c34907b20d1473f414f817e02ec0358067047e02d400880b90c7e19146fe814f23ee087c18f8285035606346dc8205a61222ba0c6c0bf1bfa02e400880b50176053c31f864525e20f94751414f80ce02e40b78e5f0d3a39d4155824906923a8c70f940f287a376c44994c310f638fcb4c8e4d1b7102f6780824d1cd902ee0b780110a7a02ec6fb80b9286e02d40a7828902de00442508eeb01f23a2419a8e37017a39346d940bd817602e40b78011094250dc6fb8eeb01f2053c01c8f011dbe526445281a903e502ee05a816f00221284744814f051202f405c816706ca02ec23d853d031a081415487890afa229420f8df31b3650042a98dfb03aa) (q (ReplayFast.packedGroup 6 0x39c320845d01aa02e46e4866715fa026206ac45d001603ac02380b51ba20fb4007804f1bb6191431f92f11b8e192401f806901ce014c0b8808d04ae372433380d511ce100206ac1f900ce51aa05dc00b01d6011c05a8dd107da003c0278ddb0c8a18fc9788dc70c9200fc03480e7097a02ec02980d508ba05c4046840104ae237c6e488eb28fd035601f80470c8a003c31f92f101d6371c05a80bb00a612f46e8800b009e376c03480e707f21e2c3bb84ff01aa372412b808d02d613946df40d580160fb4324947728fd02ee25e80eb1ba213fc0758dc100160fb4007804f1bb6192403480bb1baa1564a3b8418817703ac005800f00ce039c05c8dc928fe199c47988bf1cdd02e602a8098802301940348010816b003c073877f0f163124228809b099e02d405c86150b0502e607380eb001e011c005804f1bb6191431f92f11b8e192462484510136133c05a84a70a9e0194034806707f21e2c3bb8d831baa15242c9816b023a0504492952d063e22cc142820e816b015c00583f90f161ddc74b803f0efe1e2c2c18099a2be2cd2035c4d30135011e02387772a0e002c1fc8051167e1e2c2a5404780a200fc04e90e7001e503c02786450c7e4bc402c80e70f1a011c03580e505560b0404c809b029a044c00586411c0238247058e132eca07e41f6934b173202d445c409b8c82190ca794099801e0274073806b01ca0aac0238051007e439c089940f009e191431f92f100ca019c70f8e8f1c7e39d469a8dfd032a02ec099888110d2535a035c04700a200fc04e90e70226003ca07804f0c8a18fc978805900ca01a4033800b007a1dfc36d8635097a1354269806b01723b9470f8e8f1c7e39d46cb83ed1a6a07740fc8dfd10723b1c0ca82e91036207405d81331102221c4758899109e22c420c809b01324204a33855d0bc22524325818b070e1dc205dcdfd0c8a18fc97892ec81731914007863f25e2011c25e84d509a602e4a07800b0efe1b6c372878d0c8238a47138e011c6651fc0fc81dd0cce23cc41c838f1c5e2e6445f82e9077e4d2a05cc645001e18fc978804f013a014401f90e70226011c25e84d509a601aca0780bb03ba02e205dc00b0c7e19047049765284e19249df8d6a81730274028803f21ce13540f8814d03d102d6005803d0c7e19040fc864910a206146b5406b8f1a003ca078059001600f4372863f0c823a347398e3b1c3a3b8c78881f907da1924333947f1ad623b40ee8851071e0614671404f88be176a023c00f013a014401f90e70c8a18fc9788113284e011ca07806500d2039c005804f01ca12f426a84d300d63a3474183ed0abe0046008814680d7044c0328145001e01a40338895111e224c459889b11e201ac0cd80b51dc639a42dc81f903160e4c1c88208816b050c00583ed083251fc2af8ecd1e2211742ed406b801638ec1a38e32809f0274028803f21ce013c08980650289013e00782c70556503c322863f25e2019c44a88bf07b23994a6b8e7e808f003ca07806500ce039c7388e8b03f2011c07282ab264a0512023c14300ca01a400584bd09aa134c8c18ee1028e0fb4008c89311e21062007c0f701f25dcc64b8e9b013a003ca138ea0801f03dc64b977300a2171c07c8e9b01ce003c0a1809d03e2002c1fc878b0da61ddc2a58543167e5294304913d03d20f34072400f80a200fc04e90e700160fe43c587772eda04c4a14854a801702e40b780110a6e14bc0058c2b25fa003c64b80471c5611ec0358883009e4c3c6d380b51b3a0f7c1a28daa80d702e4023815f02de00440058c2b001e325c06a806b0d0600e422c8045017605f409d94070512217c22086211dcd0356005816f002214bc29b84f31c5502ee0058011017207c40078621239502d600780b91b4e0f9c6d4406b81720044005800f03e218fc320806b016a472c3aa8d3a816b01ac05c800f257d01ae008800b1b2a188478b404f956e220c21c400b801e05bc008852f0a6e38ac37186d3096e02ec05a814f00163bdc751804f049e3ada005c14f001e01ac005825304a23a52035c14f0896043a005c14f001e02ec0b780110a5e011c05c81f1254201ac005945880d701ac023816f002202ec05c814f0da614bc29b8e2b0dc612dc0af800f08f607c40aa833510fa065c10f937c80d702d405d86d302de004429785371c561b8c25b80b9008e057c01c800f08f601ac06a81ad1c62112c750897f1c36094427c804b0b51053e369800f016a02ec0b780110a5e14dc71586e3096e02e4023815f007211ec320818d051a013c225814f0b3a06b473c897f051245ba027c04702de004429780b91e1a08140d6804f087a0a2a146c00f002205bc36d86e50c82191411f9407189e566411e428b8172011c0af833510fa38fc7188e1e829f053c36d86d3001e02d43b09396843f38c47064205808e05bc008852f08b202e47868ee51b06087a0cbc03908961d0427c890d110a52220c6c14f00221b6c369800f016a1d840b7852f0a6e02e406a93971ded055605c816f002214bc29b80d501761b4c71586e3096e011c0af833510fa38d47188e14829f16b400840b5802205bc05a87ef2dc502d60b78011017211640f8863f0c8202d435d87e9276502d605d80b9008e057c01c800f02de004429784590a6e1b6c31f86d30c821cfc3b187e90a821b0403a823f04b6) (ReplayFast.packedGroup 6 0x64008801d0da61b8c00583f901ce0164013922b018d01660b9878d0c7e19143bb80d50282351c033401d80320044372878d003a070404f811f219e064a00ec01902e60044073800b07f21dfc36d86e30f1619043218777003a035402c806704c601ac2a1860709c6160c21b8ecd00be01a40778eea80d7002c1fc86e30da614cc2d584b10036031a034cdd50c4a3772033d3271b9603bc74d405f80d2058202ccdc301de38d200ec0e70022009c06386d30dc6002c1fc922a8033004400780e700161dfc3c5878d0c7e191407b80bb001e004400e80f71c4a046c00c878b0f1a04bc07380271016016472380ed1b8a002c0358e4f07da031c23d806500d2195cb274059804e509c72a8e2500160fe4372878d0c7e1914978804f2e6e0e340d3813d073900660078e25002200fc073863f0c8a03546e280ed012a391c978804f1c86016400c80571892114404c805e80b3191406a86410586079200cc00b001e393c1f68e5900b2019c01e8e452ea607e400c885111ea22e4a3f80cf045103de008800f00160fe431f86410c8a03dc728812d05da035402a80571b8a03b472392f1009e5cdcba98afc825b002c007801101ee3944a83811f023b0fe46c640f7801e047200ec00f003a03dc728811d81de03ec6e28e4703ae16ca07bc01101ce0074a72941300160fe43c587772a0e4e74007864105da035403b805500ae2c9c6e2975301da176c723401d8022003c032806701ce002c1fc863f0da619143bb8e250236047400e80d51b8a03b472392f1009e390cb9b80f7282654b4253880f0eb60bfc18282ab04ae39140a288bd29ad03de02780f703ce133c04d401d8f16004408e80270f1a04bca13800f1caa039c0118e2500160fe43bf863f0eee150c09e801d025a505475d412d8022117407380c5007e003c3728977009e457c17c81a71cb20c849b3411d801e0044073800b0efe1e2c3c6863f0c8a02ee72880ef01f63714723809d281e03549788e45025e390c9a680bb1cb103de31f86410c8a35e40f282c32ea5035601f86450c8649ba02fc77f0f1603542c24011802203cc07480f5001e002c1fc86e30da6190402f811d01ee188c62486150c1238146e28e471c9e395472b804f281e157c24497530972342207bc0f5001e03da08ec0f70efe1e2c31186091b8a01ac2c440f79ca2189477c405f802203d4007877f0f16017c2c285830bda026c6d68e5080bf004407980e9001e002c1fc878b0eee03dc08e813b029e017c0968e04829f002c3208e531baa3a74308861d009e503c7668efd1c2e1224684413b80160fe437186d30972187430d8e5a80bf03cc074800f00ca01a4005813b1b8a391c727804f281e0fb42ac975300be107209dc00b07f21e2c3bb812d8c3a150a08ec01101e603a407a800f1ca2374c74d940f1935043e00583f927c903de00880e901ea01a400583f90f1619043218777189210dc70a8dd31dd6136c7798113023a38d2008c00f1b4200446d780f71b6203bc0878d9881ef188c07b410f802236bc087800f1b4201a409686251b7504b600583f91b6e36743c587771b66044c6cf811d9cce1522089c55502c1043e0078da100160fe43c587770ad6181c2a140f79892035622893cc802300440078da100160fe43c58777017218642a540b9a87e002a008cd9d001e3684008855f0ab203546db401180160fb46ce80b91b6203bc6cc8e671b3e046c07b8db70982004207bc00f1b42019400586071b6a53f406ac60d1b6502e60078da1016b187400583f90f161ddc023c6230a85003e034800b01e203ac0078047283e3664027940f1b7236940358daf07da199c05a8d9d0172367c08d80d5083a225c9ed40d580d636bc2af85591b6e18246d940b9801601ac6d783ed1cce07646cd8db70abe4f5c43640b581e2011c007941f009e36e40758d99281e36940358daf0cce02e40289449016902e6005863f0c82010c05c8afa816b011c078800f01d63664a078da5283e013c6dc806b1b5e199c372878d0c82367c1c68b99070202d205cc6491b4502d60ee8daa808f003c07c804705d60144a078e850172035405a81dd07b23afa06ac6450c7e4bc47358b3f1bea50ec142950e816b03e4023800f0016191431f92f11cd602d43248ef705d6503c028803f013a439c073877f0f161e3409780bb86c6099401f877f0f16190432182c7025a078ca5d908702ee160a05cc0f9008e1914007863f25e239ac1758051007e0274873811300ca22ac45888870172195c70a40b9807e02ea05ac0f90c8a003c31f92f1008e39ac175940f1d0a014401f809d21ce044c03280b5115622c444380b91c2a02ee7188d35284237d419381328173019432b40b583f2019c10582852299011e322800f0c7e4bc4075800b0efe19043bb804f008e376c6e38649016a374405d80b91baa03dc02a82c3021e0d243fb8dcd01aa1f6c69f841702a63552087cdd51ba207c40058dc1262a36fc59f81e481ef03ac02380b9016a3744005800f009e376c322863f25e2371c324806900ce039c3bf86410eee372433380d501ee35dc34d87f112ae1d6c4569747050a548a07bc2630db61b943eb8ddd0eb65d1c181941305b60f3c42640d59baa376c3bf863f0c821ddc3fb8dcd0fb635da05cc0eb008e02d46e8800b001e013c6ed86450c7e4bc46e38649007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1edc15a8079007e0a143818305068e11a419b89a915fe2b44128871b2c2a0b9c91b899d1336172c4a0891721d61d242b186970d32121c276887d1e450cde0b787b70f2e0cdc56c85e126322c5c34393a7228d0cde0b7807b00f201f403f8336868f05bc03d807900fa01fc5758aef066f035497a4335ad522792176c2b502de1ffc020804505da171c2eb8af1167211a487986ff157a0cd456e85190b3a59ec2f68549163e1dcc3c986390e4243fc2bf9707076e10444c88953129257fc13482252a6d0cd63df85170bc20b04927871b0f362fc41638b0685db0ad40b7814f15ba0cd4583813b058e0bb459c4335829e2b7415a816f066a2ce4a3d8bf115e21c6c23492370b9627ea19ac2b5029e2b740b7879b20ea2bc2176cbf10e362bc4160c4690b9248da15ac16f008200fc021804500fa01fc15a8a9d20ce17541768b06856b05bc021804500fa01fc15a81e5152604ec33087af058e2a9434186c305822a6c3ca871b0642171c547896311ba2a34b3d8a8686431edc02080450a8a053c2c58a8d0fba5a6c54741e5903201ec03c8041007e00d400f8043008a01f403f90670baa151425791b9029e13a4310860909f61b1457f8ad1085e07947a38fdf20a23eac81b903f02be03c434c9490856b05bc020803f0086011403e807f0c8e0ad42ea82ed8a8a12bc8dc814f0c42182427d86c503c6454482841e39032078a15ac7970c6e05bc3db82d50b161674176897b13124edc3f08a9b06ca4684a3d8a15154a1bf440683b10b8e0ad452942ed951a05bc3ff905b122a2a3c10585172262208c8a3886702860edc54b830725650b563cb8041008a15142e385d7151e2a944b186f9101a2a3446e89910a322a1c4a985492cf617b43b98a972db615fa166c03f008a3d2481c8483208d0b163d987ab14d10a3613e823b2a6d082655d91a1142d081e577868f15d5065e0b7807b00f201f403f80d5115105be14682c5059a05bc5548b33167a010c833807d00fe1b1416a8041007e01142ea814f0a8a12bc310860909f62bdc0cb905082df0a341628b3d05da04ec589807d00fe0b343628b3305aa00fc0218209064228cc103816f1e5d0c8614682cd166601f4162807f05da04ec3628b3d05aa082498c8b290e320cd458987970dea00fc02182730e2a0a8c16e83672719082603e82c500fe0b34176813b0d8a0cd41468b3d16261e5c59982d5064225f4878828d15ee11a410485cb14150cd614682c5167a1ee498c8b2885db0a3457b82ed051a0b3459982c5167a2d0c3ca82d500f601e403e807f08d21724b83898f131224fc49483210eda03542de432194da1ecc02080450fba1f7c2c583650a921e3cbb442ed851a0bae1d38b4285ab01ec03c8043008a01f403f86830d1e198458a42cd851a0b34a3d8b42841301f403d807900fe035414685c102fe4b6c1048a82859b0a34166812d14d90b3614683b12add0b1e02180450f5e1c1433142c5851a46ec2eb8a0b16860ecc8de42c18dde1be437995d315fd0a36146958f0c0a2562146c28d2b1d0ad602080450f665bbc154c78f0a950a3602080450a8a182c4ac428b872e597a144c7730f02152a114c7a324d508260c08a0a83f3038ca85953683af29d409d8a7e812302440748ed92d31035600d833101aa0234104828d2d3e177400f822905ba563c07183cd1f86087c0eb8aa916662c4c14486f503f210cc59486bf09be542c38c84e9051654dc3a38b3d044a5aca146c0d5011a0824b4f80e30082007c02285dd00360cc410f81d704a20a2421991070d7e137c36b828b051a42dc2eb86210a890a3614685e115da2bbc5788af52ede4d72146cad915aa2b74571868b26b90a2e3e491bb0b5a1e9430d87f08513038c39e83cd26323f6411d86c52a6e13648dd827d224218740c981ea83af0f3402180450f5e075c331823b0db254da128cad10bc22baa114c0e30e7a0f3416b82d10dd608ec883421f81c61cf41e68501236a4484b6c843284172a342f08a8e8413035404680410bba08240a996368413082406a808d0bba563c0f1c19703c5082606a808d0bba563cb4f819715ed0816422969483f32ccc3428b2883cb2c542f28ab483c72b2c2f28aae832f065c2f085df158d065e0cb8ae683af038c00f8043008a10cc88391b50dae574c32f87a30d85065e2f18aaa831b2b748d28a5682df02cc5054155908e5a520a7c041008a16742a2413b8f5259a2096c7b3061a57da08ec847256d03562ee958f00a2015c06a811d159241e41e680ec823b015c2ee958f01aa01541e690c715d2177c57c40f780aa014c3c7878106c503b602a80510dd61b7c16d40d581aa03b407b8aad0bc22ac207bc5e50bc62b32076c05700aa014c2ee87d50b121e3c1e6836281ab015c02a80510bba1cf4a8583cd05b502ee12d84550ce61afa054c44f2cb5029e072802b0052029c054909b2b6e10c204cc18f063a4b0a035c0ef29a901a629385390f21019e34786f90f6e44ac4ce88a912964ed2023c7b316f21eac00ec3a7173d00660488b7d172252b41cc8ed88023003c00c8e0500160fe43c58777008e0064008800f1c0a002c1fc86e30da638540778dc1294a12c430f8e208033002c1fc878b0eee006400e80478c3a011a02cc0230281007600e805900bf04740054059803a006400583f90f161ddc30c8548803b) (ReplayFast.packedGroup 6 0x78a01ac01f01aa01e403e8045060605bc02190ed144a0e8c0968a60803f060406a807900fa0114181816f027600d400f80432aa6081c0eb90ed143a0e8c03d4207806a0604aa9816f02760e4403d418182de035403c807d008a0c0c021820714fa43b451583a30301081e1c8818083cb1bc41de87272282437441041e3808a29ec530839b13e50636243900c82df007c501801f008a035403c807d060600fc021829f075228ba03dc12d14b501160b7804500f601e403e807f075204b44df4181825a298a0b7c3a3008b007c0c68707025a01140b7919f04ee08a4527416f803e00d40b7818d025a1c1c06a82b5142228ac3cb87b723260602022c12d008a28441cd89b4808b007c01a816f031a1c1cac8803f008646a4096813b008a0e4452d8a630f6e57d44ce81e30eb612d4529965108d229620f1c01f27160636517870b233e04b413b916882df007c0b78a2f0e1646620b7c7070f4205ba0c0c3672bea266c49f87df243a1a0c511872b14dd00d6096803482df2114408414f80fa0b3201ac0d5006a290c00f80d528f6292201ac0d5146a035439f807900fa0c0c06a801f149201ec03c804300fa01fc1d18a0f21da26e41ca8a36803f082439f8041007e00d400f8043008a01f403f816f029e081c0c68545237606040f19067095e1b1427484fb0c4218247ef842f20a23fd47a38fab206e057c81f824d01e252420f1c041008a06342a2858b02de053c10381812376082438d8043153a1e5419092f50d061984549418d82de17541d689cc829f05bc3d287af029e17542988a9d05aa2a4a0a7c7a50f6605bc1048041007e010c0228545029e162c0c0818d153a298cb0c83b1205628aa0c6c7af0f4a4bd40f28a92830300fc022820b2e22078a0b7c209030205bc3c9961f2e0e09420b7c18104121c6c0c682c102de587c128c5cf13b905be3ca879b15e22bac0b789dd076a286a0c6c2070082011456597070f2a1e7456e8a57066a57da0c0c2091312416c0c087930ed2081c86a83bd068d06064c4905b1322250410486f30e36010c02281810cc21ebcae98683040e1c443a2834705c20cdc50c41818302262482d82af040e09441a3833703190d1e104871b01aa28ec1608a3e84a3262482d898f127e26444a082090de61c6c3db96150cee0944347874507b61f7a157c98920b626444a0894b04121bcc38d87ff01aa1ecc3d28a3514b6298c347896b0cee1d143a1847d055e55720c0c181068e082438d82c106aa1de406a8381147616744af438184121c6c16083550f5e06044c889412d3e2b74aa78ad086ab06044c4905b04121c6c06a8207068e0b0451d95f915b90d1e4c4905b01aa28fcafc8af08303262482d80d500820114a3187fb237614542e38181147e2b2c19bc7bf2be906064c4892904121c6c23482c10b86275c0bf8181075e29c450c832584ee4452104c20906490cd63c787fa84130cd409683370412284219bc12d00f601e403e807f2e410cd609683970e16467c13b83a7149d0c961d580d500f201f451282cd8606564215aca2f02762872125c71b0e8908a61d289c4840b1c1c10241978e3643aa0b7c043008a08a206ac19702de0104022832528c6092c57187bf01aa266442b82b5049605bc02281970082518c57187bf01aa26744a087a500862c3416686610cc61c6c34186ef0e221d141738a2e81ab01f403d807900fe03540cb816f228e207c592871b23662cba125c24b032e469483192e504e6467c3888c828497092c0cb80450082518c37c82b500fa01ec03c807f01aa05bc4c889891282416c8a38335066e1c6cb5196c514320edc139914a866f007ca9f8197236601f403d807900fe03540b78ad90f7e208c1db83bb051a29ea19ac16f14462b548d096a3162d092e0cb91a520c6092a192c19705db175c8dd42cd808a2c3432d8b2e858f012c43e42c58f8a1a943f842b5832e05bc020804528c646ec3fd85c70baa175c3c0926115ea2b8c5528469246e1c6c3908b2f164a1a9410fc7a50b5a212c3f84209876626d20cbc1970412087c1628335075e280a125c3b1073e293a104c209043f0eac0cb4209832e0cd48d3833515ea081c15a846905da2b8c28b816f0bc2007c03f92db02fe171442c899f21c658545608b2f0bea087a103c041008a14642ce8548832f0cd417682b502de206403e807f040e0b1c1a391a1109a1b140cb824b066e43cc2e489630411092e020803f008a0b3481c8f491f5a122482786030c2a187482885491fda178428c81a913ad065e03e807f02de0bb419a82c7056a081c1a391a10d8a2064426879304962cbc162833706ce065a125c79302de1edc87985c92e0e258c4c7893f0496082619286870d1e2c5c56c92a504110c9657f8ab515a21a2cb3d8afa84971ecc3c98041007e00d40218045059a40e47a48ff71f5a413c3ee87df0c3a1114125832502c63fb44d180f10af90d1e51785c912c65a7c50c42c78086011433087af0cc60b1c3418711144a4d7451742078086011410387af0cc61c4450d4207866a0bb40b78a1b2342081c577935d15e90cde586868f165d0cd61a385d7066a59dc50d4335808201142eb85450b1601f403f813b28f61b1490a82ed056a05bc234833715fe2b4438d8334868f010402285d70a8a162c3d5854b0a2a01f403f813b28f61b1490a816f05da)) (q (ReplayFast.packedGroup 6 0x25b456240039286416c003800500c601843de9531235a57d44b088630832230411340018ffa1bfc234849511ee1e7c38c94f10dfe125447b905b0b9223f44c883970756587c3b483ad08d224a43b585c30b7a00042ee88ff12de20745044001800a000c00095f5030e09c444f481d908201ec77491fb0d06575c3a184eb14711e7e37f849511f624e43b888f7125217241d689f110961e7c85491430bba178440e479f909627543cf89e2904f0de484e481d903a2b1458888451661207603d87c322522ae23cfc6af03ad1e4e0a783ad13b519b608485128ca713ac2ae4651829e0eb44fc414f829e147c2ca8a29075227e22cac5d72ced147e423947c8a0b00dc01d803d1fe6165479e414f966e16b459b814f0a3e28b20a7c14f00f62d043aa8505165a194c57085ed04a210443368b0b0d0a19444a388628cdb17b4128841100f62d042828b2d15e61c843de87ff0c7200dc01e911f154611a437a8a01258223ec47b90c520b6256c33695f5104209a41128a47076e54da329c14f00f62d043aa8505165a2bcc3908037007a46b44ce894b11fa1944585911f15461bd49608a008ca31bc440e450595e601ec5a087210f7a26bc01d803d10961414385884520fa46bc58586830d8a0bcc52383bd0ca22b842f08827133a252c329879f255a299a328c7a50f8e17b48e6912e8a3f0ea4500414f957e1d540a7879315c2147c3e4884f0f461fc4420884b16822cb4871899d11fa19448f28aa2909f1f245858685043e2cb23c9c51f0f262cb44258f070f66299c1d28a008f27147c3aa8abf0d0a2c2c3d18f0710822d043de8793133a23f432892011545194601b803d08ce1bd42758490829f147c55f8755007600f40a78b2d10fe2c2c3788651128a416c4278b410f7a1e4a43fc755157e147c3d1895110822d043de885115c21e4c4ce895310c6219e20887f98be209423c9d53115e5053e425814f16161f248ef414f9096053c4a2894312da2b8435cd6bb1e0d053e42587f9135e00ec01e86510ca61bec37e87930f3e2a8c51687f114ce053c3c083790baa0bec34d451f90ce2c2c3418abf0eaa1ae44a2894312da2b843e385f102a6147c22a951a8d731a0c4d7803b007a194437886fb165a2a8c42586b90d6e14242ea863310fb07d40fb808c90cf1a0c55f87550d661f244278b410a3e2b84428c96d21d2438a28fc5f102a6147a427c8412c0d21163579472892b00dc01e84690b92125240ec03b007a1a14328475593d60ea451083a514be1d54591880f8bae4c5a3f6c70d2e391f6638882772b0a086c83495788ee300ec01e875b8f3619523aac3ad13d50a4601b803b05211d1ea1d83271162221c006401f803e34d23a2c01f22c11d0600f94488e07007c53c46c5803e5c6a352c01f29a51a6e00f96448d33007cb3c4697803e4a22346c01f22e1198e00f91ec8cbf007c83f4657803e4612189c01f0625192e00f915e8c6b007c92e45db803e496a2e7c01f1dd916fe00f91e886eb007c1ba45b7803e26322d9c01f220111c600f84708b63007c88845a9803e439a2cdc01f2115162600f90868067007c019408d803e023227ec72709f915ae2d6884b255906362b5818d202e120c807418d891206322b5cf351e66120479840ab803e02aa11ec73b0e6608f22b1c5f5220d157637f8c1c8aaf03c474045418ffa5b32298c03b2dd514be378936c8a1b1e5c9c944fd8f7e16fa250c72f094111f6378847c80d7012403543178c8a0c5a26cc73d09b113ce3ca90da883f1e5c20f400d82ae0032146c3c1051900d63e1803489df17647c344e58f66499a19dc7b306750ce628c833889b71c249ba44b38f664f62255c7b32449128623795c888fb1c648a044598f2e4e5222bc8012b7111063cb936a88731e5caa6441f8f6e551a20ec03d2921100602a9446879f1ecc9c741338ef24d8203fc6f52b45004ead89486801b045409940098906003443780b70012004c03f43b182ae04542af82af28090e761da83b117190ad61d682b48737007c206851d222211c406084b88733145c2b2928b120a24621c3cfdd00d10e06b0a91bf12d50d5628c859f040d0d1e2e791f48673015c029859f0f8e161219bd685238a099427e87090e5e11bcaee84b1020e0fe400590fb224a0bf219ac7b306710bae18682ea8643007ca2f42ed8b7206942438ba685d71f5495442d581d612ca166cbe517f62fccaa98b7481ab03545fb8d710b96348a06ac0d50b9e17245ec42b5874e0eac5a442af90f623c451880130831094628c87c71cb908a63dd871d082e1a2c105c66912061322104c0e30e7a0f1c91342078f4a151a0f1c71d12822414275924883af1f1c3d28efa830300ac017819282df05bc7e883db1f9505be1f3968e829f212cb13413b803e014c6de412d81de130c06b40d5975e1734689407f807a120c221923480fb1b4437082a680831f3caef403590825ad200fc12d008200d41d3801f233501e67b1900905763fea00fc07901aa007c0a7407b8f8642f200fc01f008300d48db8a68803f00d400f804105d5011628b85c280871f3c1e28a3c80830e9c01a93a3233900d61768034807f1ecc9bb4035a8fa04ec00f80d500f2010401f807d00fe20fc4248a4d16262cf45058b3306061b14171868f1e6e3e5c2eb81b72039007e00f82ed02dd007e00f8035025a) (q (ReplayFast.packedGroup 6 0x27b61d689d093d71a3c3458d1493cf1cfc9f68be293cb114c21a49e389021072286c4af18f606345d78bab174a2ea42868ba293bb06b40d88f2693af3f4c7f38f2d1fd23d5c7c88fe1090206dcb8649d593aa0f6e1ed83e71f9d275680383dd1f89272e378879727424eda3f4c7af2691061e0c3803285631fa44e54287850e0ac404849d19b02362c6bc49b99f823ca47e689b91ea9273612e956705fd272e2309132938b16cc26e49bfae6e512c2e642a98ef60aa24d6c6d92dc125f61e881ec81fb03f404e897c81cb03f404e80e5135a5b9219ed15923b20cf2223c4e30867137c23a8432807700ec3248447272126f602a8257011921be0ea8fbc8013120ca5a800910de1a4c4718402937703d40748f7493730aec04849ab81f226aa4dac443266d26ce7538ea50f210406028810081cf039c4d78051011926be4d789b301ea03bc78d49b39e5203a47aa49af81e203e40758f1c8ba316e42e849ad909a20b441581e8917f1f2445f49ab81d63dd24d4c3d103d5269e17382e317f9269622d83ef01521a8421849a38e6e54ba4c6c3e507c23f2a4bbc15f12ed261e02b844f011904e60af90a1027125fe36a842f07ea152a4bed5cf01c925de0b181571f5d25be0ac81671f0525861b7813a92b702540c449578e125a2a3d1c7110f4641c24a8d2d3261d251e01e9234928b156456b4943911a50f2492c3ed266d12d636986e30969248e7ff82432009247e93c80328b0b1f442c2448f8162123a2e7c7351012433c2e787832a5d20ee9758b7907262d221d8c43d09820ec23aac5d710761d5248ccf650986405248ad717098a13047b84903880a00ca195c32b0af123fe28b92132151123637a894111fa1234901874291f71ecc32087d3261523de316862911eb05e408683208e8b01443a2413782b60454191813691e71dec3c7854291e30fb4a5344e18dc61b6c27048ed82ce458a475c10300a205f41904699aaa21a62080c1010119239eb7881928acf014c02a835881ff159c0f781e901fe0232470c71f0e3a1c6463645c39f363cec0da85c29183140c27f808c8b873e6c7f885c31181237e2f085e3176923061938b48851f0a3c32485cc917b1f1c8ae48b98326159a458c71b00c10cc636c86d12ed5006e00d8331032522be284920a914b1ecc1878f848b9b22c460d83c30b99198e3e483731265173645c85cd114a30fc3ca866318812296452884728f630f483188ae914b1734bba8c0b263a426494b45cd96aa2294621866318825a7c61785cd1869198e4528c43062a287c831906507162ffc0bf8727117a1ecca768663185e30d42e39612917b2d541d28c0a8b9b1734b7c48af8e7e22946218bff05fe5c9a452c8a5107e31041d68b54914b25645ff88a5187e22bc60d83c5278e454c61e82ff0d7622f461d48af92b22ffc1dc87cf07a222ba45fc7b306e61fca452c8a516a922f634582e3204922ee1e293309173306c458c39516a922be1559179187a0bfcb9248ab8f22150c1fc800a915320fc40a48a5806a0e5460d489f90924f122a8c7bb218a24fc94d86690aa21f7244bc31d031e0e2a327c797127224fc32787df04060d949d2433584c2099c19a487fa20e0f3437585b3046a54da13dc23b04f5213e390871b18e920763ea87d31cf11e7e07a94bc8f2743742974771823606223b5c2e705be319a3adc847246114163de87bf0f6e1414b4f876b1abe211c2eb875a8ed71efc3de969f07860eacaa08c308eb71edc3df87bd0a0a1d563d088128d531c44a90427f861a4e9213dc735192210a407183cd05b609fc13d868d00660534ad043bf877e4b3232ac4690b9616f2328c25d274917f63e286ab2385170e79d828f1fe1125639096fc866f177419b84950b86177c2fe969f1abd170e24a83370bba170c2fec3d12635170e2ff8d448b0f20fc90d86d110611416b4f8d5c892b0cdc2ee84950dc20e5ca808b98892b44341cb8b9887ef11a4b8385c9215d0cde2ee96bc85c308cc35495ec85230b847ca4271900259fa113c407027a00ca0c3c5b107ed053e37b829080c311a491b4001829e19440008792800b1f1c2d1858680071bfc24a40018eaa000c00083ad13e10006002884b000209c4341818727961cb403087bd2a6226744a58227007600f437c875a8003212c000803b007a0eb44f189cb13a253a41cb85c7066e270a138c03b007a09c428286f90f3619544a283ad128628244b6938513a9141658884198f86577a138c03b0f7a54c44ce894b2a96089e1d689e2830f000454886f90ee2251482d8ee903ae2a9c54580638e4246b2002c001075a27c49b989ca80071d5400086f3000625143b883a7075a00144f1403984260e6c2a14005875626cc4de90691395000e3aa87a50e7e00f40058037007600e40028003100e21043e18ee9000e487c22d8fa11fe63cf4282832f202225e47ea4003a0b61c6400191ad00c1000e0018061875a2822001d05b007a002c410800307761a1453993ab159d001682d87190002001477491e5154e46b4b4f8a8a800b250c00086830006001400387c300f6210440386830f4a16b401e800b00c225b454285d5081a0dcc1bb94930a890186403803d001601845458519067e17f2030c5d5081a419c2a185450a3a0cbc90840038e32000a003c7a50b5a21043e187f4800b2a9c900911f15ca) (ReplayFast.packedGroup 6 0x21144bb8f8c94a309141278ffc897312e40748f58949f1e949e1838f862a0e3a25ac00b07f212d21c7c635071d22ae3bb878d0f1622aa10cc0a90432261a526c7770efe1fda512c7c914491b363e486cd0fe929263f387e30f21291e36c86e10ec1290e1f283d9201529063b893d509e928fe2d89271006528f6b1d897a947704547114a39933624fc4ce894b0d1e12ac3c79648946f1a3c2554a35a2fe13d2519c1092a5a49641b04a2f8ab2265a516c7810a850e7e5cd8bf3073e2d62515c6f30dee2d72514c68b1731289e11d8358944b1ecc98542d985b22282511d06307051d363a6914c93e3250c45047018e0227c2510c7952555287e3cb87de943b1c6cb0885c486f757d462f43798e36584a199c37b06f1046608c833294371de43c087f094331b143f84827904e484213ac2750065285e3d29270925711ac495962c942b56140ed925e942304f409f803313f2495a507d1f10d31282e36b86df0ec52826a0580c92a5a028c271474b896e1d2c3764a03801612242408db093fb1b6c36980d90eb905f60be913e93f7014402b84de85ef08e4019426d88d209b217ac2f505ee02324fcc2f905f6023206dc0db252527d638495f086f30de404649f3882255424f8c6f90b9927b6ba68afc93d71bc49c649d58d7a4a4496249b98c4607b2159d00105660adc7af49a9812a004a1eec3dd1f31265e43682af1125263607581f2802703e4009465d8bee1972148c6f7052125be1e0905e908b057c4b746b58e5e59aa354c84b108904763e3811c84ab1ad4354412384aa048a3a0c0510e810c4638f831092fb012c9f9477d8f2e1df2259c7b90965082e391820a80cf1e64033496180a65cea196c719132d05be0b7832d2015247e37186db09c51dc604a8770824f0f340934915877a0eec62c43df93aa400c81383df1f91240e48188df176e17945e2490397a22f742ef8bc2837727ac0dd48979a96225c2f185e11a59225e69b85e51a9d20e686a90dd04951a8e05486a31cf11fa6a5290d92815086610c87e8906f0bc4177808c905f176c83546a984321aa2414c6f10dee17320ddcc991a31027e04f81ba8a4b149481d412b82563f1a39cc915207a5c5a366c77b06bd103e07780fb1ec903d638a921a81e703cc07a9018805f00bc207465d87965ad441b87832561152e37986f5176114962638f72803317dc00c93348a1b0c4c19d44b981d603c478f441d8d9a15d21eec1a91e710cceac68b4b07562e7a158c2b120490cb67e383dd20090ca638b82a485633ff43339014855320ec145829ba5d60ea46034293976213ac5e0423d931a3f1c1f1900484035b7c81241b9a27206220dac2e3057d05de356808c82573e640ca8fbc81cf080414940698dd6137200cc5ff0c160064034862502550066312860b003201a4a0589a880d30a6c03480e70a4e182cb764119872a0eb41d48c2281cf0f4430580690e7e2334073932305620cca073c7cf003201a439f85ad0c42185c312858b01ce182c466823d00be16ac3d988072dca20e417f86d10dc2427c0bb89e7036a152c154833b04be4a0c014948b0a1a0f9408c41b58a4a06d44b081b882ef1ecc32e92050a4a0ca2034c019100e0cb42998177211205040908625083a1f3c034441d8dca2d941c6883a87e34c644f3429b8c2e1884305829a865b189430b801901ce182cab5883a85db1b4c37184b0853b1b4c37184b8852b0ad45ae83a317150a4e2388903030d0a2618d8897123d08f61869096845b201c1e5959483731cec41787392bc9048e0fe823c8033185c00c41018ea6376a072c1650839006630580190e72414a00cc5ad0c160062052c295053a1bb200cc6250202006429c970b0a4e05dc07e88070e7e06e405280e5053e08343e78122841b1b4c37282a4824705dc091832d00d1029684480a51cce06ec13b909f105a13920ddc11f032504062d586250032149c0bb80fd0372040417783d12ce106e600c8527037203f6b76805c80fb5384063401980fa03f400c8625037503f602f8807294a03f493688290512127499441bba0a620bc0f541199f723fa47968fe105da3f9a03ec11920a6189400c85ab0b5e20bc03e825d020207aa00cc625003204ae0959052837318944be41b5807e4ff2095c09f0dc220a441780fd03da0494a8081928033006408cd0530da2580a00cd6bd0b56017c14288070e7e423c14986750f5e1c4482691e50cba101ca9d825d003258a433783f081cf08340da8f2103763e3a00cc6210c4a16ac2d780e70202279439f908f107e017c403858b10521cec417823d0a6a04ac181830700e200cc0dc89b9032247844ee89ed13ae18e43dc81191ef23d0c8259043098a006208cc1191f523c9c7a6970f1f49046609c81190f3225cc11649ed8d162e641c88b84937306444dc89d713ba1a2c7f48f2d1fce5c3c7ab49ddad9e2fda4ebc28b173106e60dc820d835e06ac0d98f24837306d47a5820d1f1d06d60dc81b51e550a4e310829305374cac82942938c4a16ac2d789ed04ba0404149829b0e7e423c41f805f100e27744f389d72c525254144880723ce442cb0649d78c4a16ac31085af105e07b407381252a02064c0c08029081e08844eb831f02723ea47938fa51f3e52bc7a649dd8b561cfc84789dc93db01f482949dd93da27747c881b51e5927764ee81af1e85)))) (q (q (ReplayFast.packedGroup 6 0x10c1b193fd27f2097c09d43b5874a324a1d9c3b3076a30223b5c6d921750e6e20b839a8e47497c17f900a896f142438484b68cab1c8c2ecc417120a254c2669605218110ce17987312cdd0dee059837b075a10cc88e84ef8752314a219cf19223a0ebc54783a918650ebe1d48c2c86f702cc1d6911d1b0d08a61d28cb080731e942d685d520ce103401c41e5874a32520d8cc93075e30ca093c5df045102ce1bd85ff072a0dec0f28127016607941ca8595036210ca059cce10b2a30942fa85d7102a42dc66086d10166172c5048f448363049c0f2837b072a165440a85f50f56175ca3d90b70da21b5c50485d90f7e13bc0d88c61183e1dbc66d41b18e3612ec0d844ef85fe32dc609876b0bc2408a093c1e5072a165409384338752305a093c1e5072a165409383a91849049e0f2837b072a165448a87b303ca21241ca837b0bea175c27789a30e7a282421985e1024e32ec60f85cb1e81049e21985e10a2e211c093899d133225048788655197a304c37b82e72b0226e2219c8471092337466d8c190dee0b9c093899d12822a8a093c71b01c61efc42485f521a60edc093827b086606024d1c7bf13aa145c2f089a30752307a4d1c71b1346266487886550752304a4eac3a9183124562ca8847109217d43d585d720b24ebc52286d70bb21efc4ea8a6f0a2e178448a8c850746307a48ac71b134626648788655122a10e465c4a6f99020e8c60c49d598420ebc64349b984f62e62219d121086658240458cea8bb34484093c4ff0a0617d40c0812727e113be38985d909de562ca05971921ca1cd473c49a78e2a5c720c0c27b0301049e07186d90dae049c1e689d5153d06c639f89a705fe407c8118f39034a06c47de8fc7038206f40df8fb32a3a15544dc901a891b0f340fc437b83ca272c1ca81e528f60dec66393af28f6334467887251976119cb548cda86f707941ca8aa5150e147c2eb93af08d61c741bd8a6f19ea330466b84eb0b9642a44978941091a14bc6734a6f8e3a178c545881f133a29bc4a0846b0e3a32d466984eb0b9614bc2468cce94df2a2c2f1871d103e2664878899b127e245c4ce89530a2e195465e963314de2e621bdc46b0e3a2a9c2ef851715522a341bd4aa99982319437a84eb220a1952543c51f154a1c742eb8ce1199a337454385e5133a254cb198b991552317c39b8aab275e32da555c7d303c52aa6aa98a4519b12a9e66b8c5d196a2a2c17195f521ba449a552cccb19861c6c6628a870bc2145c4cc90f10caa4ebc6594aa3832e560434196dc939720fcb0346b58d1e272a1d0d2292b5907961d085ff075a0e541d08cf703ca3f0c65f8cd519be145c2f0865510b2267c13d971483cb0eb41ca8cf70742318c66a87bf0bea337c28b85e115462e64b79899921e2195465f911f0baa33940f286b519dd2a8e66f85e10a2e1efc2fa8735077a5bcc4cd8999122e43c432a8cbf09f6175487291fd082215842c5862b039606fc81981a71f7d2a5e3d98a96817702ec74f41ed83da07ac0a6959a93a327446be4a5988461aacae146ad8f8a1ab452c4a9f937a54da0c0c3cd01c635cc0f5818103d91ad635a8e7912ad2a7617186f50d1620e20dac26f077206d2534c6a714d12a6e3ca87dc952f0ccc3fa4a8b8f6e1efc669427b8fa609ea53fd565045e33aa4d1c37b2bea31721bdc7bf235a0dea48dc7190d1656cc334887f844a10440fc41818302049443f45fd8f921cd4a9785ad126617f4910837484f7268c13d43a1874201041d0891b075a29fcb304a7b9fb229ec9594a7f9e3229fc1ca8cc919aa11ac39283cd1516438c4ce89052c020462545c46b0e4a335428b87bf1096438c91b8cf3133a266c2e385cb12a6245c49f8cbf14de2e64b74885126b2339253fc39519bd25563e4893292370eb41ca8cf719aa332466f8c631e321efc28b846b077a5bcc54595e88737430415d928a8427419c923821307351b7e3db95ee87a718e4b2643a1874217dc1d6839519aa33246778cdf0e3a145c2ef846b0dbe318c1e996e5119a1ed43e18b9919e6241e20b9633129e2554878890712361714266856502fe03340a181ee8dbf581c23585df19de210467985f707a2414c46686df173258cc11490c509d213ac4b48cbf08fa175453f4a93a12210d2548c8fd00fd0e8654883a125f235a21d0c3a1072a33521d0ca9307423342549c6f30742333487a8cc2952359841d68a9094df3f64b6a924b14dd2a4678c83951992337c547c7250a2e11ac8d68a8da46e2a2e4cc90f1034e171225fc3bb1282232c13782e32baa593425f82be950f46b48718cc4950b086cb8f4a8384064e921cdc717073529fe8ff8ce481b71cdc06d4a79abb639e435a470f8e1e29e2097c13d025d1e0e3c187f494fb146c9384a79881a29e253dc14325bd29e63d7821c94eb03bc6994a73aaee0d8a527c3c3062a4fdc52787c9230d1dbe1de85e10b961dba0f1c6f503c529c613d887e94df1f4c7ec9319134609ec22a9155085d22ae3bf88aa94db1cac3e986a72a221144a6f4a698846570a24fd3f7105d028e06580c51466127cabf8709014612c2533c27d2c41298e3ca851707ed298639882f32ab112ee2e58060846308c425d44fd877a13f252fc43322410ade15b82bb1ff1296e36d8c4909cd2966119948c94af1e9418d85b1278529563cd96f894a7) (q (ReplayFast.packedGroup 6 0x1f5c00583f90c82190c3f594150baa529448f88d1086e10c42a788bd0a4602141a4801f063e032c72f808f050a265c4d18e531cb2248472185912c96083a4d1c167033238da4cbd40d00160fe48cb803d0852394c72c8e511b8a03bc95c4429a81a002c01e800f085215f443c89159dfe3baca438dd491a31e2c3bf88d091a7394c0ae8e048213213c3bf86db0f161ddc8fc87f10fea099c084810502f2234c2c488d18afe02ea084c7770efe1fd43f8878b109e002c1fc8631021e04242538b0f28362d9c3fd484f91a2180442748d191a21dfc3bb87f5120e05d448a92ad211125de0d78db2924730141814915917e1b943c6838c920f002c1fc878b0ff523463c2860511a1238695693e291a753dca0980ca834751446d081a31c49234630588aa917f17c4059484f8f0a16b44554845ae6604623f4c76318091f863338ad68f475cfc46985cc8ef301dc03a96b68eeb1dd4724815b1c091dd60ac81651c1d1dae2d885468eaf2944491421d8e0a0872391d40927c10d76539835c8e1f10f420d924d09ed1a5e7f286968d7b1f541af46b3a12210c22c2c42d0b0913be013921109dd115645e81d704a2115409d42898512064401946ad8f6e4e0c3f046a1888656bc27c4699a8c6269412846979fae3e4c7ac8fb11fc6265c7ed4673a732433a1acc1c106b119a613b92588253582c46881288bfb10343d785488bb33e647e381ad203d172e27d94a485670acc8058ffd05763d922b3c6d9234514960548542849b19cc91e403b849a00ea291c05d117913be05c85490eea028221ac845086912ee2578fb70fd2439224dc7730ef2160a119c057084a08cc43e44978a4a13042628f6e886b25dc529815d1f0110a68c087890b2601340248f5c88171f542054423ad3e010a0bbc6ab02ed102e0a9930121910dc61d2837088031464b1a95d087bf11242be429b872a0a6a1dac31b2d390ece2a3849b0a910ebe0b9920e86f705cca494371872a0eb464442f780ea01cc1be856682970bfc0a54187886a061a117cb992632316a114c7ff0e4e09ac84941e581c60f348ab41b1876606c20a6c6b308161e8a073c517143900a6014870e808702cc073804281ff0d8c1ae93f90b35039e85d86d91361037621c85cc808702ec2ff80428177010c2fa80b3029a0eb41e1925f0176140406e837101fe13bc8e783a901cd03fe4fd93f7101203fa05dc3c324be17d411780bb109a0bdc92f8c030e460bfc1de902318e2178463940bb8786497c9fb830f0f6617d440487c923824f0c98e837326b6461c28a822503ca050c11480bb219a213c2828c0306f60ebc63b8c7118e61784ab183df08220714b8c43af877a08d48038c330bc230e21bdc0e7046a31a463884bb18e508d61de95ef21563c52117c3c324be13ba114c2ff01320824117823504510dc62fa85d52ac1039e61c8c33097630a206ec5f50786497c180880901ba039a180c72f28163e2c504414b877a5c2207fc27d0132038c10482352a3a1a5a073c5f50a0227ec1708a6911f621f407f40dd8bea14044fd83c30fa60b8453480e710fa1d5c06e808d06e2052c82b40ffac8e148c31840e78fa6445c9fb83c30f66202407380ff06e2429217bc27d01324334104873d045e08d420082298d7a23042d9912083cb1f243d985f5117e4ab42fe825b08c22304507414d875a010c059837b04520ed49fb85f5029a0c043df831507860e2c0c7817f222e07942f0963b206a25ec1de906318f2292c63e8c5706ce1e64b5395ad0d06039c63b41e58786418c64a8d7106ce35bc63983bd05c640a4aba900a829b0c541e1838b02fe4fdc2fa884d0e5e053483182f7239e079428b85e12c7646b4b09897b1332172c06a90f1191a34841b385c5075248742328c292196346a180c5010e5e1dac3ae876304ca0c0437590ba84530eb4114437b81660f0c18a87c9230e445c9fb8a568603138c846830085ef1cbc7c58a7921f6502a0a6c5f50a0227ec39a83c3062a445c1c5818f21760c6c3759549006502ee39a87c52a5e29642fa83c3062a470435680ff11821fac35080bb0d31048e46089c481ff1f4c88b95c3291a039c2118233031e053407f40e78fa6570ca46842905ed010e059837b075a010cb0383cb24be17dc4668035108617640738d511a5e357c6b18c33100211ac38e86390d16125c135958f18e1039e1e5925f1086039c1d48c4c81cf17dc1e588cd24be210c01a85d911c2145c3dd830f120e1c641d7873b04fa0264891817f0322048c3458719158630b4875896912ce43148788d490cd255f411284111a0a0b4c4e680e6875f1a2c2fb83cb119a210c47082ff18060ebc2ef841720424cbc80949078752311a470cd6d1a7235bc61c87190d1658ccab990ea8bb30ea4628404386f617dcac78042824711ac2ef85d9125e1712021c37b2c0e0eb41bd85f701660f2c4668035108624540218d2f18e235946af8d6319261c7417187b90d160d9c3cc938d20a61bd437881231a1a419c6ab4043908600d44d18043074a32aa021c7bb0a2e210c2fb83cb119a00d4470804308d6177c48383a51949010e4708c8f18de35141b3879905c61a2cab4938d044a1bd437880431a0a35049fc921923c9268e1d28cae922b35c46b68d391aa232546b787bb0d1658cc91496a68edf56b411283650085048e18a87cf0246) (ReplayFast.packedGroup 6 0x22408c40138db6004430f877f0c0e20c400980b9003e027448f969f009302ec04240138022181c3c5877f0b061b6c30f88310dc61e343c286d30c82190c3bb80b90092004c05d80850ac61374a5d91f10eba549a042c6db0efe20c413040498baa4b62009c6e50da6505c2184011909e1b943c680c90022021430280b900ba03643f48741135e01240098d4302224e92009c7e90e82007c047805d02121b6c3c6863f0da619140a888d1274a5bec3b09397002501263a0805d02a21e3431f8645274a5bec02441518dca1e34088c345219e046206cc01f011e05ac427810900160fe431f86410c860834b999439282a234406c8741135e247c0248013272e54d44fc90df08c650342d384370a9e15f2024c8d1001600f4107943307c6371472c804902a10366b999415003e1b8c37280af03ba0f52009ce591dee3c440098dda810b0044318808503aa1fa2042c0c9054602e2008c0c9096a002c1fc877f0f1618fc320864311a602143028583017202243f48e67123e10dc7668011174a2ed45e38b2b1daa0fec6ea8dd32d0e3762008c0850c0a190c3c5877f0b0602e406480890fd2191408f8033011e234c06c81111a86190c320878b0efe160c733891f086e3b349e880110afa1a7483181188223190c320878b0efe160c733891f086e002c1fc84631d9a234c31f81112e921e349d281b08223399c08886450c86047c019808f109e002c1fc863f282a05d484e89bf0b3608fc21440d9821218fc32086bb108602ea044c20d2e66505459a40858192066405c82a30346350c084878d051e03640449089274a042406c808504c6046483182fc85475ccca0a8cac83db396c0d78dba8347042436d863f0da619043b184310d760a8a0ccc0c90dca1e340d1838d0172066459a86e50f1a0e34a0a88448333042436d86e50c7e1b4c3208763054a1aec2d440c98dca1e3405c8b3f071a03243028199003e017404e839f12c20d140f6439fae72007c04e834503d50666064860501722cfc0cc839f166a041c31f864525e2190408494390f161dfc2c1800b07f21b943c6864304c6587423185bf086e24c448f83630dd252921cfc0b9167e032430281990dca1b4c15094152e710666a0581e681931b943c680b9167e0e34427863f0c8a032400f805d0baa027418f819925e23eec4b082850692396c7828e771d22003c0b3853083331b943698431282a0a8408c40c981722cfc1cf8b3501722cfc08486db0da603243ae93ff1cb6066472040c981722cfc1cf80c9063e18fc32292f111a60044372884f0212190435d8703050a24c449247038db61b4c2ea95fa873f18c4372878d071a042436d863f0da619043b184310d76505476582a1117e0e7a2dfc1090efe1b6c42695cd217d16a6765839e8afb213c005803d10aa15f48bd89148863042436d863f0da619043b186bb1d964f045f841098b5a042209dc4811df10426218927f00ae014c09d81090f0a27647668607115510c609d84310f0a16a445544318c4610c22d4c13b0c3a10c62d6810f02761ddc3bf85a90f0a22ac218861f027510c609d860702761dfc3bb87f108621b6c8fc86e302761c0c91784dd021209822d4c61f0fe9016603980588b4f169c12982471cf9169e75b82451d1d0f567548e4b07aa3922291c00b07f218fc320973f13d90a3e005863f1e2e36ec1478e7689df002c21d84431db90a8ea0a82a2827716b409d42a38dca1b4c151800b07f218fc3d1426192063c4a105cbe5072e2e5a07dc00f1ca203ec723413b84c21dfc3bb813b0fea186c087413b920e09840ba878509de13a4084877f0c7e1b4c32087770fe22c3c341804f04ce487c8d785110a12195c04d813b13de49fc4ec89d3139e1f0473d841708ce082a277c61b115509863bf878d0c7e19043bb84ef0fea29344258a5d180a4d8c2918907023e2cfc2d4808f21124e9413094a30d7e399c2708841109e0424005878b0f0a22ac30285a71241148e3bb877f09de1fd4526878d0a464e94130884b0c8a18fcb7d86e50da64d8c48387a7054a248c09e973d0b7d1e9e3c693a50c7e191497897388a47241c2778a4d0eee1dfc3fa884b14ba211c9dd87a709de293448387770efe1fd44258c0514ba043c9d8814089df241ca0a84ef02ea148c42383730f4f5ccc372878d21121e9a291c9070a461b4c9ef8907282a13bcb9987e98dca1e343d3c38d023113be08787e90fd6241c3d380c9a82a002c1fc86db0f161b9436993e3020e13bc2ea82a101911fa648386330efe1ddc3f887e911c1249673b85311d211fa636d86d3020e1fa2490c9031de63b8c4928db691a7312c46948d191a22534729484f8016110c2228eea8b2309849d2452386e615e2107c9771ca504262d6878511560424427877f0db618fc36986410eee186c8fc87f10fea2c3c02785d7243e46bca7a80ba82131e14455884f0212187c21885d7041d10c63bb877f0fea1fc43c5927f086215fa107c1090c3e213c36d91f901750426483884f0efe1e2c2c8857f0a460424733820e91a305a40b38e488b23213c3188841108e02ea084c109034510c69178702841f247c6a687a6821316b43c28109120e2cfca0d85d5115504263c28109041e187c455420f8f0a22ac0848841108e213c30d820f149a1754a52891f1a9a2342107c1090c36241c4208847109e))) (q (ReplayFast.packedGroup 6 0x1845c9410f817600d4059410997b62ec40308bce82032fec5d98bd117ba45b407dc79d0f362e345f3924101cf0eac5af40e58e32585a06dc7b72da1036600593c281af1c6c3928bbc81a71dec3c140c9872e2e4205fcba3174a21445d540b988aa474205ac4fb097502be2f080e680731c5c01c409b8e4e08d2047d0551525022617880da810b02c425c405f8a36285a027c29b107501262e490d722561da4234876d132616f2004c4430011007e2aa897c80270c6c2e740118bbe0e62007c5df11fd002e009800f0022002c1fc80b505d9004e024800f00161b6c36980130c4a188c00f875d027602ba024c013001e1894024401f8212190431f86bb001e1894311846113f9003e008810900160fe4027805500ae1de404280130c42017c00f847b053a396c124800f282a148a00fc04f010a004c304809b01121884005808f091236ec042804f0026188408487790da61b6c03880570dc6014430484e700ee144c00f875e81371b6c02b86e300a2139c3c5877f2e2604243bc80531c3e376c772918b1e2102263c5877f2e2604243bc805700aa014c00886411e1a3a2c77091830fc10216027801100160fe41768013010a0224047941b1405023e084863f0c822a8454c868715290226028805709c2004400583f905da04243bc8ef71bb612043a98a88810b013c028805709c2014c008877f0f1602247859183092e5c4c556404fa822004c02786211cb6023c04286db0026013c310860908ba1b4c05c85110a021d7c04d859d0b5e36144de86db0efe20c4174800b07f218fc3208f132e9a5cfc8ba8d6a8173004400583f90dc61b4c3208643017244f435980b90a16002c1fc8011053a11ec310860908ba18fc320805f0b5e2cfc32f823f001e50542cd8f132e9a3904b9f80d88173188430486e308ba002c2ce80af091236ec33694a514b502be08480b92c15023e02781090c8218fc35d80130c424d5c8ad400f801e002c77380e51d710216009804f0c420122027c0130c82190c057808f010a004400583f905da004c08486db0dc618fc3698641009e39647288e4f090202e43ae860b09ba395c2608cff19fa1a1c68140b98212190431f81bb1a2e5dbc68e404f811e0214008800b07f20bb400986db0f1618fc36986430eee003c064862f0b3a594c2d785ab01721cfc42187611b0a0bd486f804f14061204083864b017d013e37186db09ba002c1fc919700220bb431f8641009e3bdc06b8e6a809f002c027890d11c60ff406983ed1dc902e60078109001602e45018481167e3bdc71a819b272d02e637186db09ba004400583f9232e0bb4084863f0c8202e477b8ef30376342c68085df1a2102e6084800b0c7e190405c81bb1dca3c441f6949712160ff206cc5b91ad5035e324975d1a29034e174800b07f218fc0698ee32e9e45d468740d38212002c1f686a12b8239cc44b84c10d0e1c3a064c00f011e021400580130c1604ec36d86d30eba002c1fc919700220bb4084863f0c823c5c77c81bb01730424005863f0c8212040278d171a3a2434bb788e326723b92047c0850022002c1fc82ed0026042401e86db0dc618fc369864126ae1aec230876301f61cfc421948f2d6e182c174823f04b6023c7288e571c8a110c240804f009a243447787890eea3b5c26e8e4f07da1304a5885e119f5023e00986410c8602bc084801308c25adc12d823f0c8218fc35d9357291e1cfc07d8085001600f42778b191a4e1204027890d11c61e241fe816507da3ab2042c011002619043218e55001e0214044862f011e02be2ce96ae811f004478586e31e1a002c77884430db61b4c77084dd07da1304047873f0ec213dc38789090cce45ec74590df281e0aac06b8dd6811f004477884c11e1a023c084859d00322132047c00b07da042431f8bf10e1e1a1c69e40898022182c78740858022042431f864126ae1184750948f07ce3aca027c48109f101260088f0e8027043c008c0130c32004c008861f24fe04243bc805700aa014c3208f051c425d344a28ee6803f015431f864525e2148a009c5d7021200443bc805700aa014c3bf878b0c82004cb89801f0c2a186c766857a803f1b6c00880510dc6015c00984e70f161dfcb8981090ef2014c31f8641003e185c7668adf15a62b5c55686870201007e36d801100a21b8c02b801309ce1e2c3bf97131062377476a80bb13a5004e08480110ef2015c02a80770c7e191430286010c0627f40098ecb0a463c5c97881ed272d004e93f81090ef2015c029863f0c822b6c5818b1b2ede034a008c011010a013c30d86150026187436d877f0c0620c400f86d320fa53d43bb88110091007e369877710220424005863f0c82191472d8f051e2e003c2228167195a007c4e8941505860e9c1d58924810b004430d861d0109004e008861501710046008853301121b6c00886170c320424369801326ae1d7439193fe8027022436d80110c2e1864369933b2e46004a044c0110a66004430b86db0da6022431f864525e21e3419d810926ae1d74084817d0251022600886170c3202163bb877f0f161e3472d83e51365007e1ec8ec88023175c0084013821218fc32086bb27fd00460088013010a02e40de801f0dc61b940e280ae810b0044303861f0efe1e2c2c180b9010a399c48f86db0efe20c40244085802602e4372878d071a) (q (ReplayFast.packedGroup 6 0x2f3c28b90f910b2267cafa8289a5b60e0a12ec29d01b6090e00789991046207c1db87271b220e0a06bc0db0272003c4cc912a80ff035c5d38bd7178a2edc03f96a281af035c0f686c90de648dc5e541ed91ba07b45de412d800214ec29480fb0b8e05fc09680d92d3e090c1498bdb179e0424b5284fd0e422f041c1827b17d9090e5e88bfb17662f745318bf884431c6c084413997ae2fc45f989631795003e42b90f1001e0a0c3ca91f4825b000429e80fb0b8e177430285f50be2076c36a8003025a0fe40bf82c30322063c12183b5080e04e413b870b289e1964110825d0ec904e614482b517b62f3cb528bc0825b075421a81d903b6177418f8a152be626bc14e869703e604e44508fa71f3a3e8c7a7917b077a04b2161c29d01ae036c084881f10ba26745d38bd715222eda144c28917f50a765e88bfb17662f748ca8bf8841b23342fc840081f7002c0d880010a5203ec01f837081f7002c000853b0a524ad40d8407fa16601fa001c00b000214ec29493c28003000c000884302a10006b4f8003000218c442581b10b8e03ec5fd8bb117b62f3c06d81090a2e11a42f096a50e4e1c842de8bc116ea2fb442c899f10460eec1468b9e81f7000c0008631109606c42e380fb2cc2060606d818712060a6c3ca828323ea262482d95f5030217841064187853a061c069429d85061bfc510829d05470eec5ca429d872e0a7207dc631109603ec149c2a312060a4c06942a381b60a8c14d8795050647d44c4905b2bea0e0c8908099055b11d4538429b85362f62151c0db030e1e5414186c723ea262482d9147103e1b2c3938383224256f4104809902fe16cc2e0823717a9061e06d8baf17b22f3486b80632bea2fac13d8b7281f72f745e8851701f605fc19280e6800317c400040bf874e2e32000c5c7000606c430280010bba02fc5fd8bb117b62fdc5e780db0a2e11a42de8859133e4af4b79806307762dd45f6896f173d02fe2e380030362181400085dd030e59842fa80be85271e5406884271332215c8fa828385462e9a0c3c5c7000606c430280010bba17d414980bf817e4ea4069879501a2061c40640d3975e2f648798bbe817f1c149c492050d06034c3ca80d1017e47d40c3d0ad084d034e5e68beb10a22efa068cbb7176a46545d14097851a0e0a007cbaf17b2450c5e640018f4a166400085190f8e518c8e8819b03ad000600087a5058a196c2ee800f17f647545d88bdb17ca2fb45e78b9f0a2e11a437d87210b7a24bc42c964d0d9e2dd45308b5c801f00043d282c50cb617749d4820b023259843cd8a61255a275c5b087bd077a4a1a000c00b0b321e9400085190f8e518c9e491d080031f5c3d282c50002196c2ee8d7501a62fec8e991d517622f6c5f28bed179e11a437d87210a2e16f4497892d10b224144a98949122e267c24a85f51782105c266896d0736003c264856501de025c0688689089a5e5a069c5f5030e0ad413b86730f1e034c18e92110ff5061e3d282c5061a244433986d90dc21bac140828324fa061a149c3ab074e2d7c50a8b8c85130e745af424386360a220ddca4705a504ee186835e821f066ca314003821e000c5f8813b08462f5c5d68bf32d3e1e545e591eb2bb104ee087800317e2171c0d88bd717e62fd44b181ba8007043c001813b0bee108c5ed8243051f5a7c5e7424397ee049e5d8846907a217fc4668bc10526049c5f6413b8006171c0d88bfb0e365a7c0844003821e171c211828f2d3e000a094c397171d000e2fb800313be2f645d389db178a1e54b0f8991128204ec5ea87cb0e66442c13040038bee09243ca961f131224a40018129174a42a42ff8ba2825304a40fdc397172504a63ca961f1322254c8ca80fd866e488c2a9812880071e54b0f898f127e26444a089530de60f2c4668003174a2eac91181292b0256b42a983da80070f2c46687952c3e2624494899111fa11a4001824323d601140bf9123071e07a41c180fd03f615245dd877328e90926b6783cb0492497c1d58b5a851f108c08785c7051e2f645ee87952c3e262482d96150bba5ca20c0c18116d50a3eb4f810f0846171c147972885472ecc4b18ba48487090c5e4429d9726258c5d0423597f208d414dc5e117990a3e37985dd0bea08d40f68795176645b45e842438f2a587c4c7893f13222504379922309e60cb4ac095ad009a090c276811084c30e5c5ca413bab5204ea124c3a7171108d65d7804917f1083e1d0812883f71c7c4a089530dea18e4345864d2b020ab4138413b8f2a587c4c7893f1322250437987fd0e321a2c91184f3065a5604ad685510b1e09140fd41298f720392088c16907bd043e2e38111021e2f5c5d68bf3025218c44208bf5027606eeb4f8bca827711a42f0916d246e1e6c393872117c22dc4a778be882532fcc2fa85f7177a43cc5fa410fad3e043a088c12903765a7c005852b0f4a171c09d871b02124f0c088420d83022da209dc1a317a22fec5ee851701f605fc527813a83db23740248ba2837704a429581a303635a7c05d41a38f4a201c3e18ee9000e066e0058175247629220ccc00b101213949074129825205f642081518bee18c2094c7a510ea043c3fd85150b8e05440bf80fb025218d485d40fb97f62ecc5ee80fb07ed05460878a4f02522fec09dc397174104a638d810902230e5c030cb95171e) (ReplayFast.packedGroup 6 0x2f3440f899d1336232c48b9131028607a40f383b7019a453c0cb404f85060a142ce8423025a018c2eb8393055a013c1d192db148a4dfcaa98b82855b162c4528b930bc24bd45228b96850716b42ce8423025a036c03186250c1651ec2eb880b0b1616545ac8b5b16a21784b07899d1336232c48b893f226241740a18b4903d2079c45280cd169606d40cbc3cd273504b60318423107e175c09695a52cee2d7a0c6c391174104b6211883f0bae4c5c45296831741018e211883f0c161884a3d85d70b5616b42ce858b05062004096931700c62f445fc8bf516be145c3dd82e7032e557c5d984a90e1a2f9c3cb86b508b21df49c0820307f20c1c5f793a5031a556c17f41978e2612a2031c17f0b16036c0cb8bcb061a145c2f080630b8a11a49d78bac80c7178428b892d10b2245c4cf88232bea018c1db83bb16c629ec5f4419781b64c5c0cb8b5107262e4c149c3c329d9065e98b817f1016145c2f0963b015e583c1bc896508d211b4235899b0ba6245c49a856111de0a4c97a8b5b032e4e7c348841a85274ebc5228ba8825b162c2ce85ad0b56175ca3d86210c1620fc211817f050604b45c68423107e175cb3b83a316bd04b606d812d17e22f340578469275e2eba096c12d170e2f2c51e905c825b0a4c1dd812c852754e433b899b127e41745bf8b83015e119423491ff16f504b61de8b63052658544cd893f20ba2dfc057812d08d62df2149c12d11bd0a0e5eb8bdd17b21c6c06d827517020e443cc836720ba1ab44bd83bd20b62d8cb0a812d120509d698b8b53148a2f4c1c99539172a0edca764267889210f4221901b202a404440e820c83f307e42118b62846b0e5c9cd41f9872e0e549cd41ed84f209d20ebc5190be21674996857e836303bc26182ae82a3057408a930c82731804007412d84f6038c52f41098b5a003a080c2690dc21bac88482be81af1edc54e40d38d065672068c73524aa4f3c21695fd0a4216ca05dc5f50559003e2eb800e80274a74027400f8002186cb038013001e06c45ed400fad3e003a030ca670525003e068800100c2142428080130b8e02ec5e28bdd176e240c3df8725001e44d2068c00100c2186c0a84061ad3e175400980010c3613a41d680610b8e2f5c5d38397172a034406b8bd912061e54196855d17aa0a345b540d1a55a0e9c5c040b98fb22f4a030c3ad17ba004e00086030c3613a42e381b100262fec03085110a0214245e0846b0bc61c9405c854f00fe2fdc2138feb2092267448284cb099203ac21f88ec81732fec5e08725021101860d8801317f617542e3800117e61c6c05c854f0c06186c2748bb10a9611a40698bc100c2178c5fb9615133a23f4a7d80d10925034e5f9871b09d2140cb3d807f17da2fdc3de868b0e8625a44b290c520b6588cad990d52bea104411283b703f22dd205ccbcf02125a9427d8bc0802706c4000861b09d2171c00985110a1e1404284969f017103467f5904901e2111447640b98172034407d80d28173240c0804013ad3e004a03fc1d723a2099c05c4061917a075c34c92ad00b9004e0d880010c06186c27485c70baa0dec030812d01ae01fc09c82350bc24d741418795065a0eac347855d17922d445e38b6904ee1c441e380990025018603081ec86f713a45d98bf50202240c27f850301f608d41bd87950aba09ec5bb410197a2145c5d98469020216f41fc967d125d07b648181ec81a3240c14190f301a10dee5d98bf517f20cb45f7400b80160dea1ccc00b075d0e1e00583868147002c051438f801628921c1c00b0e99029600580a486ef002c519436180161d2a1afc00b2af508b6005822c869f002caca42eb80160baa19fc00b2d710cde0059304864b002ca4f42f5801643ea176c00b22490ba6005866e85a7002c29642c580161392050c00b01410b0e0059492853b002c19f429380161d3a144c00b0aed097600592a88493002c1e7424380161f92110c00b265100fe005803e841b002c29a41ff80160d820c3c00b12f1060600586ec82fb002c3c841518a22143c07d412d89fe140c07d41278de6595207dc37512a9000e00593aa800317540058003100e000429e85290a7603ec2f787cd041a0d3c89740fb800603ec2e3812d02fa0544302884303022f6c5e78bf7024e2fca0c0c1fb04c20924094879510864654b8391eb1322254c2ff80fd177905f60be8002825b000429d85290006002c95a4069903e451c3df8bc880c31bcc37f8bac80075a7c030800301f6171c034966100ff06045d88bdb179e2fdc5cf85e10a2e0eec87c9077257901a62e385dd0c0a01a406d807f025a2ec45ed8bcf173e145c87c8859133e0efc5ba8a61023104b62ee818700d101fe09c80d7044101a62ee829c80c35a7c00180fb0b8e59840308bb117b62f3c5cf85e10a2e43e442c899f00d218c4425960f17e501a630292ad2cb9018607d80032cc2171c034863110960e5c5cd871b00c101a6005800101f614ec00185290c0a01a42cc87c9255a3e243fa821f23be1e440ff837708b604644fc950480d31774b3083f90b8e17d403f40038016000429d852901f6171c096800304ba18c4836829300d20424393828880d30a4c06d82430016240c88a882f103a1b84034429380160a74481884d0e5e4454417881d00d10976005853b0a52171c2ee906d053a036c12e8bb117b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbc0378253048e40147fe832f067901be025815d007600f4224952500de219448688e90fb613e4220840280fb022c11f842f07d6251a036c1131f3205cc80f801f1f7a046c00b90190c1a408c2dc82d31e72041409b901508a61a940a3806d0a9e027403e94a4813b407c7de85b91eca103c2118a4080fb114c84a809d0a6e01f20a3c105203212f42628f65013a5294a05926d039609cc11890a307e65382036c11b0bce24ec49e8891121e21ec0a3806d00ca13d42788f6508f6529209bc11b087a13042af85e7127624f4448890f0362051c7b2806529965292089c01f1f7a407c0d081570236005c80c81351102221c8bd88710226406c31484492322153c2ac901502864044240879f1e7204140e6840f026e0b1a0a1d4550daa3d9420784bd09e9044e0ab801f1f7a046c0d08135111624dc4408899002e40640bd860d204616e4a3085d105a61dc42a7855f08f6120479c8f65202a4b3c808810501d3261c3518218803f005c80c801f202206fc7b2840f022603a40a18f990386408c31483b1202a167436a41438226007c8088017028503a60898017003e40440748f99028714dc8e340e98226407c00b9019037e3d9400f90111d4e055c08a80e91e7252dc24e84ad0386138cb8c86290dc2113c1f7859d0485044e00f9011002e406430386190a7a408c80d8f990aaa112451d40e9836e4ba4a6d401f803e070c811401f802e406400f8443037e3d9420784c52941007e23d848301d1005e30886230c3a408c80d901f02ba155400f9011088a044c7de8e23002e482423d848901d352dc79c401f8c22408c311901b0aaa187480f801f1f3251847de81e71e7206dc0a8401f83720fbc3088143003e2354a6687d1225d007e30890230c46406c2aa815d0c3a407c7b2801f1f7a16e40d3889c803f06e40868173130e08fc1f780570c3a188c80d861120463a9cb4881e71e7200dc074801f089a409447b84a32946134417483132749079e25294b6837318448118623203615540ae9015087e06e40df8f651c46164c263801721c224720dcc6112046188c80d9015087e15540b0c1611f7905b67e381b903ce18240b6901b202217c414e416d83723f1c1e58609203611140b68f6501d6027ca348fbc82db06e4304901b1f8e3a9c0ec84d51f7a05b40b08f390a9e15649369015297e114439b84d7294a0884a0541b99f8e18b4317809f0371079e7e381db1f8e0f2c80c80f928d106e67de811b1f8e0f2c80f8609204616e40f38f390aae024c0dc41e78c12050c753832b09f607a40f3926d05960b3c0ff432b9f8e0f2c7de94691f8e03aca528f6485a703cc0d28093090e446c05b429d813e3ef414e9015087e15640b041db813e3ef20b6d01f02ce0f2c07881f3114605b4808888311422234a8c80931f32076c7d9811b1d264c4c2a79015053b133c36a41db82ce07cc450917b1d4e078480581df1eca52147fe835706a20b4a0b6c4452935027e1ef83cf02da0f2c80f829d03aa076c30481d91f6640647b28159284a228c55b888314ca003479c8f990a6e027c1959269219e26b4b44429d82da0f7c75383d51f3214e4293829d14850f560f883cb02da18bc81183e707aa0f6c7d943e782be04c41ef845d02da0f3c1e587b307ce0f6c7d98597001a157c4419015114626347b284d312fd0f9e3d98ea70a9e165c7d985690ae60c340be43df83e218b40ed8a4287b70d141a481d107b6402a1e7c31f02da0f2c1e7900b07aa3ecc1a481d107b73ff47b282d107b30aec0cb43d582da15e41ea43cf82da0c7c2bc8f9907960d147d98951063e05b41a28fb30af20f3a1eacf990796508a1e7d43d1f310f2e0d9901e877f03ac11ec1df1ec905b60f8823c826f05b40b98179026d0e8680a8919145d04de7cc90051f6604dc4a18880858f055c08a82c7026a08fc443888b0b12261c4728927204a40442018695231d0e7e92f809e839f3dec7b68f75088623c20c3d4ff2162450a0a5c819055621340a540058b46212c00286b8821f0ea41d182b5171503ee1a08582800b00143e3800b1096166449980fb01521fe207dc5190f4a1f1c08740a58e1211bc39791c5014202948a6400b8016212c28494f7073e17540058187043e1adc284884b096e282c08580fa8017061c10f884b0a1216641d083af0fde1f9c1b985d5096e18a43e4800b039e0eca1d7c7c9109624ca0c3c1870743212c2d688ae873f16b4000c0010c65061e10f86b71096041407d85ad0baa1f2442592ad0b32087c1cf87e7030e142431493d3039f073c07b439f80a60154366421f8f92087a1cec3bd07722e821cdc71703fe0a9a1bdc5a300310de602991da857f41ec95785cc855f2914156d70b0b990a0e5d282831a1a0ea461382ad074a4c5c64542ad8506175c6864283875a2e9213ac00f0c5508d63e387a50a3205f20cbc23516c504b63df91ad0bc2145c842404f8bae1eac027881280c7036c5e887bb17f1013e211883f28f6175c2d6858b00c6013c5eb8bdd17b204b45ca9677114a2d4c1d18b80825b0e4413a8b80809f018c21186250c1651ec2eb85ad0b3a162c09680db0506013c5e581971736229414dc3a3170d065e2f083bb104626744cd88cb122e44c40a181e903ce0f34066937f05be4bea027c2830b5a1674211812d01b6018c312860b1016162c38d804f0536) (ReplayFast.packedGroup 6 0x14c47bd84a71355009600d8f4f003e01cc03b807500e2005c9b28021018e17547bd81a71ea607041cf401b803e01cc03b807500e2005c9b281ab033e3d647a981c124be006a00fc07300ee01d4038801726ca0a140068f6700aa3d7c0298f5100460df40a093dd1e9e007c7ad83270e8e0eb4535401f80e601dc03a8071002e4d940068f6706fa4f7414b91c9084642ec5098a06802f3c7c0398023003e0c7c0a08f4f002e014ca118f50803f00dc0068f6700ae3dc402a8f5f00a63d44011805b003e3d3c908832f00563d6c1209777116a22b4459892711d200947ac808502b22182012c0551ebe00347b3802324220cbc7ad824100ae3dc401580531ea200940ae8f770a66188c29b81ce804b00dc02b8f7100a63d4402d885f1376188c4b88f76803f005c02992d51ea1005e02b8f7100a63d440db81a91ef63d643038f7d0c3a5b2430c855f0e721604556400d80aa014c7a88365002e007c0128f4f10da223c441800d00623c7c0d4819d1eb20d647a94031803e00947a780531ea2005c02a886d1ebe2254459807300e201d403b9365050a4bcc7ad82990075009600b80531ea2056c01288950291009602c8071004200c4063807300ee01d49b29069050a007c02a8f5f004a22cc9798f5b25e200ee1f080088063005c02a80531ebe09147a880571ee2016c78f8037005600c401d89bb002e014c7a8815b0c46233c7bb403b82b644dc449814880630f8c7ac402b887610fc7b685371eed007e00f83231e9d007e18f8058802f014c7a880571ee2157c7be85591eee01547af824502b6016c00b8f75087a18043068f7b1eb226ac00f8f4f0a6e278c7b6401f822a06b4b39401780a63d4402b8f710abe3df42ac86091eed0056181800980123ecc00a80172036059c0b48fc7200a0d148058349038a3ff47b282d108460f6200bc015002e3f1c0b2900500123ecc0af8f991d4e0c9200bc01f1f7a00540328017203e00247d986230c1a406481185b9038a071c7b2900b25c6131427a88771136108c1dd818a803f00247d98017037a027c7e34015802e00ec7e381db002e00ec7e383cb00123ecc00f901b203e00c430490230b72005401e8f6503ba402c015804b03e6228444c88b703160eec2f5402b80763f1c00b83cb002a00f40158f6480973f1c07885cb1e7100f60758a351319005625e8015005700247d98017003e406c01d80310c12408c80f85b9005605c43a2810303ba014c753803d06820d241a6832104be19fc158820d0cc208046b5403d807605ba015c1dd0ae252ac015945b11d605ba00ac4bd002e407c00f901b0062182481185b902fe00ec7e383cb00123ecc7b281eb012a263426388a1202a2264434857113ca06243328353068a00547fe8757045500c600b803b1f8e0f2c00f901b203e00247d990190c5e03e4a12856f1142228c453917b1186243c01e84bd03c2077c8058f651232514ca5586d505560aec01883eb20223ff4240806b08860ffc12684f90d26409201ec01700763f1c1e59019284a22848bd80f90c5e00247d984f5047900ee00f901b0c1a408c311901900123ecc00b901f037a3ef42dc803b1f32068408b81c51eca103c04a84c522ce28c201dc017203e007c80d860d204600247d981bd1f7a16e4311901902e23a9c0e2805b1eca103c2118095098a28c41c38fdd10f20d341ab82670eae276c3c4401f802e407c0048fb3003e3e640b5803b037a3ef401e90230b724cd40e3842320163f745ee83bb077a2e549618196807b00247d981c900773f1c00b83cb00123ecc2c5862d03aa07840ef8fbd20163d9416a82bb1ffa0d240b7401f8b16005c0048fb30262007c7e3862d0bb20efca2b811710dd007e01d9023002e407c0048fb3037a3ef40d09519022e16e44408899038a007a01dc00903923eca00fc95b1ec9005e00b901b0c32180430a901900123ecc2998f99003e3d940e8812b1f8e03e405e8fbc803f3f1c811801f1f7a108c0048fb303a60f6c0b7401f82be06544d4401780123ecc0298ea70b16003c30e86072032408c22481bd1f7a005c29f805d038a0c3429e852b00b63d94207901102fa0cdc26284f5007a0d5c80288790eae544a00bc0091f6606f47de901920463e640b18117038a3d9420784c509ea21e44428135033e3e62004c0091f8e05b400b90190c2a007c0078021284e06bc79c401f801205b400b90190c2a406c30190230aaa003c1bc89d8802f005c80d8449003e3d94004816d001e015c80a855926a6388a00bc017001214cc0b6401f80a2005c004816d0a66003a00bc0091f8e03e40ac8f99002e0f744f881f2802f3e6400b901b001205b400f85d52949007e004816d0c02408c7e380f902b23d94262801f05b207ca00fc00903563f1a00bcf9900123f1c07c84e902da162c2248631002e3ef40ec800f1eca015c1d040179f32045407c819528ad002600b9019003e3ef408d80090c0e1864811901b0aaa4c1a004c017003e407c036901b0c52044c7cc8009203211240b04009a03211240ae8fbd0a9e156480a803b1e7203cc0d28093090e02dc435887322f6244c0a184f109f2404425e89b500120faca9e90248077156480a854f02e63ef408281cd1eca103c01d847b0902032c07490108077156480a855b0a9e11240ae8173009629d425e86d5202201f42c490250076)) (q (ReplayFast.packedGroup 6 0x25e5fc8bf5033e04dc5f3868f012e4e320cfcba1031a2e3498b9682812f1c7438f80971785066e5fc8bf52e5e2fbc38c938c807b00f45bf83911725052e0ce8bd10336052cafa8196833b550c2fb910c83370e4c8318b928297268442d899b127e065c17183bd02962dfc1d38bcf032a2f341b3937120ba0fa45e3858b03e2003c5224195934e211c0158b508297065c39f811d16a200ac04d8135044a0f0ca76931d0295064e40c881f2bea17740cb92db031e240c0c5c73d01c602ec2714189823a418c06dc99d16a2065c01595f501b60eac4238bce823b447401ec03d03f62f3a01ecb93101e0e4c5a84003807a2fec1cb8003174100f63e38805108e00f408e417b8bea02d2049c519006e017404941778c3a003a063c70b0b5e16ac31080c70ec105ce4b4829082e3147418e817c82df4b2c09a88a482db0c3c327416b88d208a20b2c5830f1e1af2030cb7900c22e4a0b1c959107e21040b2816300f905964ac96e7108220fc6798cd512b220fc0b18b9f0a9e02ca0b1d58f0f2a2564421873b0bba20ac2f985ef02d633440b28cc302c626420b5c5dd232a0eb45ca41338a8e04cc2a24165868e2e4a0b1c6f51282078c514959c80571cfc173802a82c30174897415f8cee20845f5415d826a5c2a0adc34304fd055e37a8981224e0a1c13840b181620a9a0a8c5a3022d05260a995a08207159c0819730828f1bcc3ca9633082e4314107896907c256020a1c077032d04ee3419319032d0216216808482730edc9344137948a41ec09ac6050263186c30f8617022d04ae3d98a38824700cc110400985c6002201ec5190f4a47440cd8354801b003401e4027801a009a000c00d0001046e0068212804b00340124117801a09d208ac00d03d902ee00680ba81a30034068400f801a003a084c00d0211044e0068a968207003447a40f9801a1daa07bc00d02ed00e6006803881e7003443e40f1801a5872076c00d147d03ae006882681d3003450840d9801a2862065c00d0665031e00689f8817b003441b40b7801a1432055c00d093d02a600688f6813f0034460409d801a089a04ac00d111102360068b6680f300343624077801a02aa03ac00d0d3501ce006868c80e3003432f4057801a195a02ac00d28f1014e006863480a300342ed4041801a0dd201ac00d0b6d00ce0068470806300342d84023801a4272010c00d00650056046800d884600341e68021002a281c0cb80230c3e211c424883f148a27fc4fb8a0d2aa627a2011c01528fa281a010c00d00420f0c4e44021802a281c011802100a2014c1bf8391072627044db87b3255e5c2c30291dc801b00c40118021001a064cb0d400d806a00c44e4805700a201cc30886130bea28344e983bb205e40c4261800c806b00c40118021117100c602080310c0e00d2018c04100e20054503805500a201d4018833105a203b41768305006a187c1c4403193c201040388073141a0054503805700a201d40cb83bd00ee21248da838913a626dc17e85e3006101de0388073141a065c1de805700a201d44fb830305c6402c80386270bc601e2039c015140e17dc98d40419ae6586c0bf89e1006a171c02085f7141901062ee804113a61c94a998859133e207c3df969f13b1010602a82090bf6065c27e89d8806b0054503803513fe1e8407b80d8806b005450394ed0fae0bda00ac035141a01044fb880b00ae014c4f08073032e005442680770bba1784a8d89d880ef010401a880b13ee28340398197002a21341de82e300ee05fc4f0871b0de6015c02896c5133a266419c894121e227643a4857509d211ac03cd6c913a501ce03b817f072e27244f0804113ee1bcc01a8a0d00e601c402b80550046014403a8209078e274c168846b11ba0c1405785c724be27640a081d680ef444c04a404180ae014403c91b513a600d402a8053008227bc1cb89c907865a7c18a836313b2240c4f087c900ee27fa03cc5dd006a28342f885f513b2274c4f0804113de01dc4ff800b21e6273a03bc035141a465442889cf0d061a1c8f289e88083015c02a872b192100d601a804113ed00d601a89ff0f2a55144f787b90d1601d439f80770d861c64379807100aa0144029809d032e0c0c1718015074e4e3403c882d13820d9409d409d875626dc02a80510e7609cc16d83c9012900d601a8095872e272200ac73f00e201d415582e30029024e99692730a8a15fc3d780a8810b4a9487e825b0fa21cd4a9792d72c5e14842d2812280fb27741d6839519e501be1c98b5880db0b7c5ac406b91ce07a2032c2e3032d0186186825c80b7246c862896901c6016cac082692d95016e31c87190d16246c4a790c512ba25a423290b880b30a2c02c8371173d01661b883a7072e2de2025c9e5265e1fc201ec607027100ee2118b88806f160424d85192c7248fa018c2df200d009e239802703da03041b0402b85fe0022012c7af0066101c10e401f88d202ba00dc2892205005e3b98a2c801b01cc03b807500e2005c9b282850042031c02b8f7100aa3d7c0298f511bbe007c18f9641001a281c1cb89c9061a5614334925f03823d640ac83e500120a647ad833b005614c44d5839b0932018416490be801b007c18f807300ee01d4038801726ca0a1401080c7001a3d9c02b8f7100aa3d7c0298f5100363d3c197802b1eb600947ac81590366) (q (ReplayFast.packedGroup 6 0x49443d285190346100206dc0c9008a11ec39f8bb50032210494080db0c5218b4086851308be3ba206dc1090c3a41148208555038e3ed2064c5dd008a2edc0248bc3019217bc5da40c9a28645b4497879d0f3623f45be8bb929fe0fe492083ab169d011627580db178617dc02284eb01b62f0c07a88bb0191011602284eb01b62f0c07a8841027501162758bb709d626444a980f7176a036c5e18989125203d48a185c908d201140bf80fd0cba032207ecbc3108203f45df40f789d6036c5e180f508f613a43e685ef0b3a0524098851901ee024a0a4c5ef022e1f3441a81c7225d036e03180f509d6036c09dcbbf0f2a5c1c5db40db89d603d406d83a716f9036e27580f501b62ed43e3851901ef0b1406440f589d62f0407a8bbf0eaa03dc5e1411d801e18ca07bc4eb178203d45df8847009a4fa45a740f589d62f0407b8b7d01ea043e3db804d00d22d3c4cd893f2d4e1a3c5dc87a902ba4aba07ac4eb178603d45be83a3169d03de2758bc101ee013c5e19641169e256401540f789d62f04407801f803e2d3a06dc4eb0e3602461608bb680c7262442b905b00c502165e090c117d901ce1e682ab00d226744a0871b0e7a01dc071827b00e609ccb1f953705ba0bc4112808525223f0c2a5874909d2567a042c03d0f7e01a44ce89530e361b5c373846508de0d7c0428b99171e2e5433595b3058248dc9c38b9d173e171c3ad4085809a0eec2fa80850bc20e5c1c88bdb101e2e02042cf6901223cea039c077007a038c39e83cd009a1cfc5a98b4b0bc201cc23286eb015e54dc16b817f14fd01ce1dd804d079a17d4071873d05563b147b4912101220ddc79d4069ad3e0214511969f2bea1efc1de8677009a2f345a8811d134e2dfc1d38bce80c701cc83188192d3e01a44b381972bea57543df80630de6043a044d69f120501ce38d8085011201cc1dd806912ce03dc06886f50de6036c4ca8ba701bf4ebc5ed40db97464ebc5e040d18e86575409d4073809a2d2c5c880db076e0ef40cb827300e603442f18b9480e71cdc11d8fd902920b6c21580df00e5036e4ca8b948113021438d814b104a1774b18882100d2259c0268b5700ee065caea86f30b2a2fb2042c71b011101a6464871b00d20214044c03d0f7e066a042c4e90e3602240a5882501b61774042414b877a050a06dc0d10bba0224274871b1042434c0af8b990f6a01dc0a9819705c6430c2d181512a3608940fb842100820592044c08901a2036c07bc821177626545ea40db8776206c5c8953117290346b62914706d90226274804d0cca034406d9615253e5b140cb83b7077605bc5a58b9d0d5602240a98041144d036e2ee85e317220eec0a98677177e168c0a8951b12be07dc11984250f1e010454040d189d21c6c5ca8bb7077619dc41285f117b213140a981510b4606d42c081f503ee08cc0cb80f72c55021604280d080d313a4026871b00d246b41e1969f2a822d42034c71b2d3e2f143df8192809b0eacb4f8285009a00f4034896912ce259406d90c521e2416c1e3809904fa05cc0a58bb5017617d4b324069ad3e01345e7801f179a00f438d90d109d253dc0ca8283013213ac5da85f5031501360c4969f00d2007c142871b033e065c01580db21a201345ec884717b5013638d83bd0f7e57d44ce88cb229e03bc462814f1336245c225809b048e013417385e10a2e0e8c0ac83e90a9a50aa0acd4c702ce0564898419fa0c6067c00f828500560e4c5ce8847173d067e0348683003e4c641c98b9d173e1fb49c3419bac1e0a8c8694189ad3e1c6c46d88d71282416c1c990d109d206243df960f03262e520c4c71b11b6250486884e911ae416cb4f801f0dee00f45e68bcf03260654282827d2b89043e0ca8bce80d31bdc173824b12ce43c44b2905b021e01a4b4f8173a1c612f438d8819007a4b6c0bf8903178a207c2358cec80d3043c37b82e70496259482d8969218a0e4c14281732d3e01a45da960f176d01a61db871b04f601a42ee881b03122e64431887f0cd5062638d873f0412433412b8d67032505ce08786f705ce092c4b2905b107220843df969f029700f45da828d1791043e14286f705ce092cb4f80db92ca416c0cb95f50f7e250406d401f8dee0b9c3db801f072620e41de814b032d007e3eb82850d06043c00f907b07e200aa00fc10f0d1e1f5c09a8a45003d043e0878285023105be98c836c821f0a140b9816f021d05ce142873f10321f5c42683c1005505be142873f10321f5c42695550055052e3db86f705ce092c9ae896912ca250449f905b2d4e58540a58b9f17165a7c5ed85e10311052e37b82e70496259482d96150bba1edc4b4893f2d4e20e486283b7100a052c5bc830d012e2e64431891b2b6610445c882250bca431c01e414b8dee0b9c3db8839076e555437b82e70f6e092c4b2905b2c2a25a449f96a717025a7c2f0814a812f23ec98c8fd9029209ec1fa953c803f007c1c98b96803f1bdc173801f07462e0a00fc7b70e3612a40b794ed0e2605fc1db8ba91072434c34189e7133a25048938bb9254a2f1c00f8bd2809f20fc09a8849108e2fd45fc859516be0b9c37b804f02e6025c3cb813717cd05ce423883f1092013c5fa859516be1bdc5fc8367171a066c5d0813720c62f9c0cb868f02da05ca0cdc83f0b2a5a0a04bc0970335013e027937900c5) (ReplayFast.packedGroup 6 0x5fc0c781910b8a15d40128515062e2dfa015c093171a0ef40028b7d170226544cc90f12a6605fc8894005805600145c3402b8056175c5c580c91332215c03182b48193024c0348b8c80c700ac2eb8b8b0b8e587c9308795170600ec12a814d01e60422015c093171a00145c380c916f200ac5c5804d16921c545228277134e5c2c5c1803b0ef604e4953402b970200ac03185c916f6035c1fc817a81af024c5c68005170e2e0406b8b7f2c1e26744a5802b00c617245bd911f170603245bc935f170a1cd417a82b481af2e0401580630b922dec27d880b01922de40028093003e2134b21402b81922de40028b8701262e3438d8b810f361e545c1803b223e2dec02482c10bba2dfc01588bc80c700145c38093171a018cb0f40c9800a2e1c0498b8d072e2e2c02683bb16921c540aa8a450191034603981968193024c5c6803b170e10e45c1400581921cbca3d8b8b000a2dec17a80d2800b024c5c68b810b92034401d86a9000a2e0c52a8b7e81a32e042e48093171a1edc3ca89632e0e2dfc4c4905b2bea050a064cb4928f60eac5c540938192024c420803a812703240498843170d024e064883f1716024c5bf85ff0bee2df40a396bd1709032640c95e1170e122c0018b7b01a22de440a828a8127024c4c586d1019242dc5c540c9812620641cb80d116f1024e2ff87cd103220fc42088430bde058409a8b870b3a146404985fd17060324069c28b16f103464198b8c8193418c5c6819701921ccc068896721e20c541e2910d0bba17bc2f9838b16fe2df45c0817f2b050346378803b0d1e575a064c6f100761a3c5c680c912d2575a064cb850f2e431449f876f2b6502fe1d38391008e205c5cf40bd86fa44fc12f82a081772ec40018bf28173210c89640b1908659ba036c6812a7a19ea032c19700ca01b2054c0770175004e009811881470ef406b40978ea20e0a048c30d012d021e3cb8a76810320240b8402d863200b4092835c80ff1c2c07440618e4208ba02ed2590145012e5c3803b171a4dc45c140378b3a00da014c081027e00a406240458c7a18ec903402b8f8e14641aa82c500b9007e3d288090f8e146411a859f06aa48fc0b882c503320174908840d0812021c2c286bf2b75003e05e82730e2e0ca415080c3042e0052006c00d01ce0ad44058119007e0f140299064801b202c001800d001e4474b30400f9016003c341868b0d1e19d45ef8ba90f961ccc38b820b0f66497c1169584801f1c74379874312d2202c1cb830d100e0c7c3e793b900c22e3c83487bb0c9e082a006c80b017e0a2c1d395a716f1000e37a8045003e1c7407a804b000600340078bf917ba1e542e49707065a264406d8bee801f43cc5ec935d074e00ac1cb868f170202e45ca400d8e3a1bd45fd8bf717b61edca98899d12821d0c34580d117d9000e0258045000616b40078135001a07dc03f89030121000e07a804b01522fec2d687a5003e119c38e80450006032491f854317a22f7448185150b92450c78480b081932fec1fc969f17a22f744818186800703d402580a9003e011400185dd17f616b43d286f50be22f745e885c9228624bc47e894129f60fe42a180d31435000e2ee80f5009602a45fd801f08ce1c74022860f00062f445ee85c92286145c77780b1925e24144a08157099502a607a801f08ce011405487c70a3202c487983a717020b1413040918122003409a9044816302c42f18bda81631c74034899d120a219c26440a981ea007c02280c901622f3c871937b133a2fb44a087c503c61cdc05440c98096240a058c01f008a1f248798bc521e6438c9bd899d17aa250409386830e3a119c48284c908224914054d6ad032d012e058837b003e17dc003c7a50f86001c77488410152003c9289281039618741a28739117a012a058c5f7008a007c07a80b12b1e065cb568969218a03245fb9633051d032637a86392d5a2594394890112ce25a449f90c505c62064233871d0ffa15041d3895d01920cb434587b90f2a0394b1995b30b924e3454d8413057205a426585930bd222dc48e40c9973a2d6c9dc90ee816302c49d68beb17da1e5406486530b922f52058c0fd019202c41cb8bec8163201c3e58733119a0edc171826f1006119c38e86f5224e259c4b288f912ba231c31b82bd04160a2c08c82250e22490410d868107f20fbc1248491022a02c207ecb9f173a058c3ca81970ca617245ca40f59396147c07a8bf90b2a03de0268b5a81eb007c2eb80f5148a1eac02680690f260ab207ac04f28f9024630a817680572d4c0268bdc803f007c5df8091178200ac3aa8bc28057011437a871b00d226744a0802b01a22eea015c0450dea1c6c0488bc1003e2efc034899d12821d0c341874905ba57540cb88fd009a2d3c38a87a12cc62ee483883f90e2a055494a85c7091d007e0158bc3003e00ac0488bc11786203c0878b7c805702445e080f5078a55045a7881920c6013c01540f581222f0440c8b9107222df41c98b4f009e5902064d58f032d02460488bbf07562d3c37a80c917860e5cad38b9081b7250406840c98e364d740268069074e0e5c3478b4f133a2df45c88bb904ee5bda048c0910b46036c5e180c9008a11ec0268069074e2d3c4ce8b7d12821ecc09386831e0e19d428c8251026a1492048c0db17861c6c0488bb481b7036c064884106f6)))) (q (q (ReplayFast.packedGroup 6 0x1ecc055403f82f200241b7800d076e00fc02e806700a22fd4a3d966080cf17d4071912109be07bc1a484d880bb00fc0bc800906de00343d983b7037e070c02e873d2242137ca8e86e709b20d2c1a7405d80a22fd48ab8b5f28f60eac5fd405180062eccb30804f0f5900fe00483b72aa9002601f90630011012e0549120801b015c04f807117ea000c5d94009832e0ef401f83b7009607dc0cb831502f20e2c0df800906fa44fc12c82b28013065c02085b5001a4ccc0048bf480975a7c5e88bdd0a2e07dc18a800502f204d4312804f17f60e2c3ce817f0af206f41fb8545265a2ecc07f8409008100fe01f839d032d00fe002818d000a0edc0bc83bb006e4a64313803f17360e9c0398003173e4ebc5c7403f90961cc41be913f04b206ea01bc047000a00dc5cd856d003900de02383a700e6000c5cf9145171d00d69b4922c80671e3c07d402f874e0012011c9e7277a2fc200fc579242204841c5400d801a05e400f8079043d007e0fb800d9096003408e40019096171c102801f0046000200fc01f075e16b42e3884b0a22143c3ac80f11436081a011c3af003e16b43d2884b021605e43e480d8803f0ebc2d687a50b8e212c2cc800b0046007c35787e3026615ac1cc401f875e16b42e3884b0b32002c00f876480470ebc2d685c7109616640058633003f1444287801f0f4a1c148ef946500464cb200fc0cb0f4a04cc0ba82c301d600bc00b400d8a22143c02040018b5a0002003c01f16be17540038b59006a00342068032806b17ccab0400d8baa007c5af800716b20034019c72d100e5aac058810700b900362ea801f16be001c5ac883d16ba1cb4204800b0a12210c9c280b101721b5413286c10f961a048a9909902b60ad2003c01f16be17544548a2b000e2d3c03d85f3016a447c5ad83f90b9a1a3c4b5893912d20464aeb9118800f007c5af88a916ba12f401b801916a200d40068b570bee001c0a38b5a801b1ebc00f8b5f0032175420685430a3a005c53e9067097a1ccc929806d16b607f400680332cad00d601b8b51003e2d7c00c80350b9a12f439f85f7000e2d6c34796c7107e2d740a38b570f961ccc8858118806f007c5af85190f9a17bc2c38b5d074e00fc0024035809600d45a785df005500d600f85ff16bd007e025801f0bc200aeb4f8b50803f00ac5ac85d5275e2d74515801f23ca1a0c0148b5b223e494c5a78b5710a248045a84029a3ca1a0c833840d0e361edcb0a8795133a266c4a0893f0e861f7492384e90b1614748ff84af0a8a00cc01482150281007e0158b59275e2d7451585d50b9a007c5ad87b72c2a0e0434792f500ce0fe42c5800511e612aa00fd3af16ba173431b802b16b228ac025801f08d6014401b819700d200d44ce826908ad01469d78118806f012c235802b16b209f401ac809074e00141878235006e2d4200fd3af169e0464831802b0baa17349d78b5d0f362d6402580351332046400f8b510f7e18dc400851712e60c1c4ce8941032e014423e8b5680a3065c01585d5003e2d44404804b16b24ebc01a899921e226743d28a2b0f8a1cd40be806500a20ef40bf841d062100d6b07914716a24a145ab402b80564ebc5ae402b8baa00ac2e6840d12ae2d3c9b98b5b0f6e59d45ab91e50d06012c01a8795084e21444cd8b51127e1464923402b8baa012c01a800b005500d62ee85e32ac22d3a015c02b16960e5ca3d8b5c805717540158b4f12ae102420283f909425774397846f16b61edc323870910120cfc0c08081014201740cb828100a6025c04187270042207c4fa831d133a1a0c3608671129605f491687ab0df22d72015cb5b0c8e18dc384804b10021754235872500561424a3d84b116ba0fe43808427133a252c4a4922d04d21a1c5ab872b0302202408c402b8dd600ac392804b08d62d6c3cb87b70c8e18dc400947b16ba1c04213899d133626644a490f1006a2d4428b857512ea0e14183838d169500d623986eb0dce17542ce8093006a0e32049c2eb055100ae025846b097a2d6c2ea817f012651ec5ae8427133243c42ba85c516a214542ce80a5006600ac1da40a5823e0ecc3d982b4812705fc025846b16b61e5c32385d50a1251ec25b8b5d2a1e1c04213899d1332252c87884db0aea0ad436e82eb16a1020605295dc80c71a1441c404b96a60eac06f403b8f6629f438b87b324ae00ec13c8115027a03e201dc71724ae0a8415282170182030c0188074800b001401d947b170e000c9d78b7a807700940694037a57602ba012ca23170200145be8093171a00945c5803708d61c9491b88dd16fe1be4b968b82806f00945c58b810b922dec2e38093171a00145be85e308d60ef44ca899d133225048788037170e53e4171868323ca2e0c02586850b5a1e945c287c501021fdc90882070a2a5b040284037800a2df45c08093171a0ef40128b8b132a266c49f85c916f6171c3ff800b00761edc3ca83ab169209dc08d8b830c6e00dc0bf85bb0ecd00de0028b7d1702024c5c683bd004a2e2c4ca899b127e17245bd85c7001600ec3db879513320eac5a4811b08d609dc284870921e2178c2ba8b7f0b3a00dc9a7838d1e06030401a40378b3a02b401a90cf005717c40e98036804b20240498b8d170200145be85e308d61ffc1de8995005626744cc85c721e21eacb3b8b49009a41cc5c38b832226) (q (ReplayFast.packedGroup 6 0xeec21c899d00ca250492087b126de54ec13c809c8163000c057c39700cd015e18f8056815b0b045ca40ab80ae0012003cb53011a172400340a98a020292053c5d5023502962fa811680cf019c1d68b8e802f1cacac491730cfa1b5400b40a18036581a02bc033074e0222009c01300ad01160098044810b004c042409f802602ea04dc0130a95025e00982cc812b004cb3040938026280202ec01300b902460098bf6811f004c5ed408d80262d72045c013179d02260098b9e8107004c5f6408180262f0203ec013176101e60098bf280ef004c5024071802632aa037c01317f501ae0098cee80cf004c65f406580262f9200ec013000a0a2c14a92dd0039018e2d084212d4207142c0405b8026046202cc01300b1001e0038b4c80a31ef4031404f8c721c84138402da47215d2009c01328f9008e1de81f88027004c211804e8027211c009884917e2016c21180f6802704d4b3b8013109204d452280230f6e211c2e6802d183e019460095f51336014460684a929da0c3c36886ef0c9e1a0c0338c4480a3008c009884900a101968318c1e805b21240168013826a291401180130776037402dc1352ced004e09a9677026a291401187b70ffe20142e688292aa61a3c00987b32a56205c368830d052628dc32781f9182658544b48091079a17742978b9900b63052009c423026a291401185cd2aa6288c0328135148a008c2e687970e361edc603836707ae004a032c135148a008c06e4051874a2d62011c065109200b4011806510920ea45cd402380ca212409a88470046418c149805107463152028c2930f6e0e8c04d8ca10fa6089418a8a4500d6564c02883c306b501ae3e9867b0dc242ea033c7d30cf65afc0ad402380ca1edc4248135108e19943908067148a12a4a7686ef076e434c4cd83a917c2008c0b6406788460a6a032c3a9009901867e181f880bb006c426402d805a00ce1ca805c805b1f5c00d884d101e0e54037401b8f9e06744218135107e21042fb85ff07a25c0c8a496e5003602cc0cb803d005a00cc5ce8b9b1732051c5c84033907e04d4421819d0bee17fcb8180b3032e0e5c016c03d17da02ec5e08b9f082e023c1dc8bdb0bbe40b200dc7cf2dca17dc8a483d12e0617fc0ce880702a600b431281f70b02102c24d803300360d74053969d03dd00b60a9802d221d015e034899d1762000c2a580772cf6065c1e98bec808b5a7c02b806117f62f6c01e806517e6583c4ce8b9f176211a40578185030602ec25e854b140228140688941119606d4aea964d01de0112032c05700c22fec5ed803d0bc2019c5d88469173e478400080d507764af44ce895300d62f041c9806480d717842e3850100d60b8413d8a6901e6065c31587270b1616bc09689f3002901ae39783bb176211a45f686390e4209b45ae81e5032e09bcb2883912c9a11fc5f28005090a19d479f86b1294a111a033c05700c22fec5ed8bb108d22e7c2ee85f50be202ec5e0803d21c626741c9895300cb2d7403281972da60e445f280050cea1a0c34f896d17d9019639882f3079a09cc32a957117d9018602b88430bfe02ea02bc2610b9204a2028c7eb293900b6016806a806f022c0418335002a02342c8401f84c61942009c68f13d500360bc81f10f6e1f5c40c8365003e002400982dd021644fc1f488d720b657bc4108197006e015c0064037900a203c0488b5707262e62009c0511032002400f8365026e004c09a884900c20e441c980050f66203c03282ae8027004c02888190012007c1b28067000a0e4401b4067826e1ecc40788110e0e01841c982bf00cb107c5ac4061972e107c5cd401380a22064004801f02f207c43db87d706ca065cafa89a110b60fa4030884902061c1c009880f017901860cb82e300ca2e6c407805d87220012028c01f02f201440068005023201c410d8105053d015e0388118803f2064004805702f207c43db87d706ca418c0cb95f51342216c1f482df05c601741be93fd07865a7c88b911d2226097c00f8b5316a203140e185e10b85017602e8065101e2fca02ec89f16ba018492f40579032015c004805c80af1e541d380050fb22064004817903e21edc1b2906306de065c23c95f51336268449f885b0fbe0fa4341806500ae291c85d405d86ca07c41d3800507561e540bc87b720c6065cafa899b134224fc42d87df07d21a0c88e805c80c30704ac2405d85ba0dbc83183650b9a019497b805716ae291c674909e801b014400288190fae0c34006811880a30e4400e400d80120d941b7880f00fa07c407987b7001a2e7c5f2841f17e64bdc5f687d30cf21cac3538a6914da19ec01e931917820b7411281970bca2612006c3970416107c37c8b9b001a0fa416e8a6d173212cc410400d8f6e236446b893f0c9e416c90e86832bde434c5cc819704f60182004c17906ca00240068051077a0dcc0fb819700ba203c03883bb173a2e7c5cb80671736556c4f3935c80e319d404a924080cf0ef40cb8273076e0bccb1e9571044a579c1b6405d801a014402e83bb009a2e6ca3d811880bb0eec5a5405180120edcaaa800d007f0ef40cb400d80120c341db817906de003401f819707722e8492f847916be0b7c18d90bb0dd60e2c370805d00a255da02ec197037e070c2718089056e3d82028d11710121f4c47d8051037a0d8c11c803080a3) (ReplayFast.packedGroup 6 0x4b0a00fc3c30006028403780190bea003481a801b007d0016001801d011a0e8c002401da23a000200dc5f5003500660018001014201bc88e8018803702640254019809a0232004c3010011005e1768008802b572c0044013abba0022008cf8b0011003e3828008801b1404004400b8bc624aa004c00300161f54006830d0012202412e400d80e20e9403c4009801201aa005c04300f100261ca8078800f49ec00e400380120eac1d68003000d00261d68009075602840018b5316b62d7c4b1802a80074474001400980060e9c1d68025101242ec029838e80070eb4000c0a10002000c004969f007a002c0378091001a020c00781971fb209ec05586d52482016a007c7b72bea0e4c4ce808d12820e4400286750d061a7c03c95d720d2026a006c00100060024b4f803d001601bc1dd8091104226744cc90f1001a065c13783930722023400286750d06214404085f5223e01f404780a30a2e178402790f900f2121402296b0801b000c037800107760024410899d12a61c8431c86652d3e00f40058091079a0034040808510a258cc112868300f258f404691e52b0e01f2006c003079a01bc03980e300f2455c02d400b80de0eec048806507220014186800b0106208434393032e02266c4288411044a24fc04080870b1617d424685f50722001404b83930a021cbc05491b52dae023423b81c5037e11d41088031025e0082005c09100de01941c88005061a1e5c1dd87d3001a232c0059319032e025c13787270e5645cc1c98225011a430c38582dd23625a34280807d2da60202006c7b713062674aab95ef032d002e0478683012601bc03b80650722001418687970c6e1edc1dd88030a2e178495e899b133224fc4ba90f1143e1f74185830906d20dac2c5858d2aae065c04b82e10d4e03cc0548081215224ac0c296d30ba624d444888530f12051420a80cf0021002600480030002006c425806f00f2002c03e800d007a023c2348012801b000c00d806f00fa0114458808e8017000c00d806f109601e4026808d0072000c0328003003601bc425807900d226744a0804d011a00041dd81350016020400682e300c1003686c84090e2e562c06185ad0f4a1bc412580510d06020c3e280410fed002e2d6801b026a017c001884b00f21bc431b806f009a0234034899d00020eec25e84bf032e1bc4019803b05ba0bbc178805100ea020c3c387810a32147439b806d046e048a004c0010cc600ca001c3970003002c0008ba10832002c0008ba10f86006cb4f8089001200345cd80030032019c08e850b0a0e044c017400180161f24b4f803d001a2e4400580470112438c4cc8857002a003c5cd8001109649843f986af172d003e00a800d17225a7c01e808921c626744a083a7009a00145a5830d001a000c03380890de65a7c01e800b008e16b449987f7002e1a0c5cc95d7212e1aac0cb813f001d0056044800b074e0dcc0024009801600543098009007a1f1c0a9912e8013002c00a801b1742212c5cd8069133a252c04483a7000a0c340268b4b002e2e645428b9700121a0c3f58a832a95002604480150016006c5d0884b173601a41d38005009a2d2c00b8b990f8a268442d800d0006019c312813503e2011c3fb836500120fa416e803a802f002c00d8ba110962e6c034899d12a601345a58089074e00140068b9110a25b0c34195aa802b0054005400d8016003400ac017255a0162006c023001601ec5d08089002a00f400681351096184c5cd83a7009a01a40028b4b133a0c3446581f5172a1784024806700c21c5c0bd928f077a0b8c20480550202007cb334023802e003405240178b5a002a00ac00b001a02242f685a3022e011c1d38005061a17b43e385a303ee07d403180cb002a00dc3fb400d801601ec5d08047011213a4280850309fe2e6c006803d0b461f1c1d38069000a267406589410fee1a0c093400d801601ec5d0850117361c6c04484fb015a2e3a005c0170bea002c5ce808900ba0e9c02d8b9b000a1404006811701422e840058b8f01122e743ca859d0045003618680170bea02845d0800b171e02245ce8795001a4e9410b80f300c6008e01e90751729005e0508ba100162e3c0448b9121e62e52005c00b01422e82005c00b17223f0c0cb8727173a1edc0448795138e270c2ea911f172a05ec5cb83f90df2005c5cd868f07021164a758223006a178412782e50221005e044800b1722447c5cb86f90baa05ec204840507f23f0c0cb85f5173a1edc3ca8f8b2ac203841d395f5000a267403f894b23e602da005cb9d0f6e02243ca84bd00522e54a98805b133624fc0538b970df22e6c38480470112028400585d517422e743db8023017e001418684b309562e64341872b2d1a031c17c82fb002e29f403a87870a3a009c11c80ec8047002c5ce87b701122e543ca8023172254c44cd893f00b6029c5cb86f9074e001418684b309562e64341962480475a14341800b173a1edc044879500b610cc0cb80230dbe26744cd894b127e1f7cb538365000a0c3413f920d0406552c5cb4029972a1bcc02e8057000a5caca9885e30b8e04ac5cb90690051017604e80b100ba02743ca809f2c3e262482d80690129027e04e809f0b92098204fc0af013901763eb873f00ba122a04ec057000a0c3439f809f0112026c3eb805d00b6122c037871b00d2))) (q (ReplayFast.packedGroup 2 0x2c0bf800680130f0c00180a100de1ffc00e80190bea007c7618009002204d479d807d08fe40ca006c0a1000a000c047806f0bc21efc187801d011a006431b86fd004202042fa800d003e002400d81350026065c0b5807c8043000c00e808d0dfa18dc050806f0bc21efc23590e3045226640cb90f1168e) (q (ReplayFast.packedGroup 1 0x1940078007032e4b0c00a801702fe020c232802c800f028400183c3011e145c03785e10f7e00740468727077a09acb79899d1196453c06680090102) (ReplayFast.packedGroup 0 0x42300025a7c001808b0006023c050806f0bc200141878019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37929 : (runProg 6 (evenMask 217) (s37929,get4 s37929 0) p37929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h79 h91 h96 h106 h109 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37929 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3122 53) 57),(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨Z859,(R Z4041 u78 78),Z859,Z859⟩,⟨(R Z1736 u42 42),Z5069,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u112 Z2481 112),Z6170,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3412,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4416,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R Z5332 u109 109),Z1935,Z1935⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z366 68),Z3680,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),Z4679,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2064 112),Z5659,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u53 Z2762 53),Z6682,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,⟨(R u30 Z1450 30),(R (R Z4791 u78 78) u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2237,Z5860,Z2237,Z2237⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3233 u64 64),Z7685,(R u65 Z24 65)⟩,⟨Z914,Z4169,Z914,Z914⟩,⟨Z1796,Z5112,Z1796,Z1796⟩,⟨(R u112 Z2497 112),(R Z6230 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3469,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1124 u94 94),Z4504,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1961,Z5408,Z1961,Z1961⟩,⟨Z2694,Z6478,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z421 65),Z3727,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1299 30),Z4699,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u121 Z2125 121),Z5700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z6733,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z659,Z3886,Z659,Z659⟩,⟨(R u30 Z1510 30),(R Z4825 u78 78),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 Z2273 112),Z5970,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z2973 121),(R Z7151 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u112 Z3296 112),(R Z7836 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4236,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z5181,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6290 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z264,Z3506,Z264,Z264⟩,⟨Z1158,Z4546,Z1158,Z1158⟩,⟨Z1982,Z5531,Z1982,Z1982⟩,⟨Z2716,Z6586,Z2716,Z2716⟩⟩,⟨⟨(R Z487 u78 78),Z3757,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1370 91),Z4729,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2182 106),Z5741,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2878,Z6878,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z734 79),(R Z3988 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 Z1590 91),(R Z4857 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2319,Z6034,Z2319,Z2319⟩,⟨(R u57 Z3013 57),Z7417,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3352,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),Z4298,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5231,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,Z6354,Z2610,Z2610⟩⟩,⟨⟨(R u79 Z322 79),Z3633,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1186,Z4613,Z1186,Z1186⟩,⟨Z2026,(R Z5565 u109 109),Z2026,Z2026⟩,⟨(R u117 Z2745 117),Z6638,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3808,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),(R Z4768 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2210,Z5811,Z2210,Z2210⟩,⟨Z2908,Z6979,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4020 u78 78) u109 109),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z4890 u78 78),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2413,Z6102,Z2413,Z2413⟩,⟨(R Z3075 u64 64),Z7477,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3149 117) 121),Z7658,(R u1 Z8 1)⟩,⟨Z885,(R Z4045 u78 78),Z885,Z885⟩,⟨(R u106 Z1749 106),Z5079,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u112 Z2485 112),Z6178,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3418,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1087 30),Z4472,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1942,Z5338,Z1942,Z1942⟩,⟨Z2670,Z6432,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z373 68),Z3689,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),Z4683,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2070 112),Z5675,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2782 117),Z6689,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z621 u15 15),Z3873,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1495 u94 94),(R Z4796 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R u121 Z2941 121),Z7075,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3242,(R Z7704 u64 64),(R u65 Z29 65)⟩,⟨Z940,Z4177,Z940,Z940⟩,⟨Z1803,Z5136,Z1803,Z1803⟩,⟨(R u112 Z2501 112),Z6242,(R u112 Z2501 112),(R u112 Z2501 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3475,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1128 u94 94),Z4510,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,Z5412,Z1966,Z1966⟩,⟨Z2699,Z6498,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z428 65),Z3733,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z4706,Z1316,Z1316⟩,⟨(R u106 Z2167 106),Z5720,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u53 Z2822 53),Z6787,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z663,Z3951,Z663,Z663⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z4843 u78 78),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2278,Z5986,Z2278,Z2278⟩,⟨(R u121 Z2977 121),Z7170,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u112 Z3304 112),(R Z7847 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4246,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z5186,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z6306,Z2576,Z2576⟩⟩,⟨⟨(R Z279 u78 78),Z3538,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1164,Z4552,Z1164,Z1164⟩,⟨Z1998,Z5540,Z1998,Z1998⟩,⟨(R u53 Z2724 53),(R Z6598 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3778,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1375 91),(R Z4752 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2186 106),Z5748,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2883 u64 64),(R Z6883 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z3996 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1594,(R Z4871 u78 78),Z1594,Z1594⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7441,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3359,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1023,Z4306,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z5256,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,Z6374,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3641,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),Z4620,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2030,Z5578,Z2030,Z2030⟩,⟨(R u117 Z2750 117),(R Z6652 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3828,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1412 32),(R Z4775 u78 78),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2219,Z5816,Z2219,Z2219⟩,⟨(R u57 Z2914 57),Z7006,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4028 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z4894 u78 78),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6118,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3095,Z7486,Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3206 u94 94),(R Z7666 u64 64),(R u1 Z13 1)⟩,⟨Z895,Z4126,Z895,Z895⟩,⟨Z1765,Z5087,Z1765,Z1765⟩,⟨(R u112 Z2489 112),Z6202,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3425,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1099,Z4489,Z1099,Z1099⟩,⟨Z1947,Z5385,Z1947,Z1947⟩,⟨Z2678,(R Z6446 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z384,Z3694,Z384,Z384⟩,⟨(R u121 Z1270 121),Z4689,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2076 112),(R Z5683 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2786 117),Z6702,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3877,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z4815 u78 78),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5869,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z2945 121),Z7080,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3258,(R Z7786 u64 64),(R u65 Z33 65)⟩,⟨Z950,Z4184,Z950,Z950⟩,⟨Z1814,Z5160,Z1814,Z1814⟩,⟨(R u112 Z2505 112),Z6262,(R u112 Z2505 112),(R u112 Z2505 112)⟩⟩,⟨⟨Z228,Z3493,Z228,Z228⟩,⟨Z1132,(R Z4524 u109 109),Z1132,Z1132⟩,⟨Z1971,Z5417,Z1971,Z1971⟩,⟨Z2704,Z6514,Z2704,Z2704⟩⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,⟨Z1329,Z4717,Z1329,Z1329⟩,⟨(R u106 Z2174 106),(R Z5726 u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2836 117),Z6821,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z667,Z3971,Z667,Z667⟩,⟨(R u30 Z1518 30),(R Z4847 u78 78),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u106 Z2282 106),Z6006,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2981 121),(R Z7201 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3319,(R Z7852 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4260,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z5190,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2583,Z6326,Z2583,Z2583⟩⟩,⟨⟨(R Z302 u15 15),Z3586,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1176,Z4598,Z1176,Z1176⟩,⟨Z2009,Z5555,Z2009,Z2009⟩,⟨(R u117 Z2737 117),Z6612,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3787,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1381 91),(R Z4759 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2191,(R Z5794 u109 109),Z2191,Z2191⟩,⟨Z2900,(R Z6916 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u79 Z742 79),(R Z4005 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z4875 u78 78),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6074,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u121 Z3039 121),(R Z7460 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3376,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1044,Z4386,Z1044,Z1044⟩,⟨(R u117 Z1903 117),Z5283,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z6386,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z345 4),Z3647,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R Z4638 u109 109),Z1211,Z1211⟩,⟨(R Z2052 u48 48),Z5583,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2754 53),Z6658,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3833,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R Z4780 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2224,(R Z5835 u109 109),Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z7021 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,(R Z4033 u78 78),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z4898 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6138,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3099,Z7536,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R Z7677 u64 64),(R u1 Z18 1)⟩,⟨Z903,Z4154,Z903,Z903⟩,⟨Z1787,(R Z5107 u109 109),Z1787,Z1787⟩,⟨(R u112 Z2493 112),Z6214,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u1 Z192 1),Z3441,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1114,Z4496,Z1114,Z1114⟩,⟨Z1954,Z5404,Z1954,Z1954⟩,⟨Z2684,Z6466,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z396 1),Z3721,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4695,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5695,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2807 53),(R Z6712 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u30 Z655 30),Z3882,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u30 Z1505 30),(R Z4821 u78 78),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2267 u48 48),Z5954,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z2950 57),(R Z7117 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3263,(R Z7817 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z958 91),Z4209,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1818,(R Z5170 u109 109),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6278,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3500,Z251,Z251⟩,⟨Z1141,Z4537,Z1141,Z1141⟩,⟨Z1975,Z5526,Z1975,Z1975⟩,⟨Z2710,(R Z6530 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R Z466 u42 42),Z3750,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1338,Z4722,Z1338,Z1338⟩,⟨(R u106 Z2178 106),(R Z5730 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2846 117),(R Z6828 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u30 Z671 30),(R Z3982 u78 78),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 Z1555 32),(R Z4853 u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2299,Z6022,Z2299,Z2299⟩,⟨(R u57 Z3001 57),Z7305,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3337,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),(R Z4282 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5223,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2602,Z6342,Z2602,Z2602⟩⟩,⟨⟨(R Z307 u15 15),Z3616,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1180,Z4606,Z1180,Z1180⟩,⟨Z2016,(R Z5560 u109 109),Z2016,Z2016⟩,⟨(R u117 Z2741 117),(R Z6626 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3799,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),(R Z4764 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,Z5806,Z2198,Z2198⟩,⟨Z2904,(R Z6945 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z746 79),(R Z4016 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z4880 u78 78) u109 109),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u112 Z2388 112),Z6090,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3066,Z7469,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3385,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z4404,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u109 109),Z5308,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2660,(R Z6400 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z352 4),Z3672,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1221,(R Z4648 u109 109),Z1221,Z1221⟩,⟨(R Z2056 u48 48),Z5654,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2758 53),(R Z6670 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3854,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,(R Z4785 u78 78),Z1435,Z1435⟩,⟨Z2232,Z5855,Z2232,Z2232⟩,⟨(R u121 Z2933 121),Z7032,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4037 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z4902 u78 78),Z1712,Z1712⟩,⟨Z2444,Z6154,Z2444,Z2444⟩,⟨Z3103,Z7575,Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u53 Z3123 53) 57),Z7640,(R u1 Z5 1)⟩,⟨Z864,(R Z4042 u78 78),Z864,Z864⟩,⟨(R Z1738 u42 42),Z5071,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u112 Z2482 112),Z6172,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3413,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4418,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5334,Z1937,Z1937⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z367 68),Z3683,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),Z4680,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2065 112),Z5660,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u53 Z2763 53),Z6684,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z618,Z3862,Z618,Z618⟩,⟨(R u30 Z1453 30),(R Z4793 u78 78),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2238,Z5861,Z2238,Z2238⟩,⟨(R u121 Z2938 121),Z7048,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3234 u64 64),(R Z7686 u64 64),(R u65 Z25 65)⟩,⟨Z915,Z4170,Z915,Z915⟩,⟨Z1797,Z5113,Z1797,Z1797⟩,⟨(R u112 Z2498 112),(R Z6232 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3470,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,Z4505,Z1125,Z1125⟩,⟨Z1962,Z5409,Z1962,Z1962⟩,⟨Z2696,Z6486,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z422 65),Z3729,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1300 30),Z4701,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2163 106),Z5705,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2818 53),Z6736,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u30 Z660 30),Z3911,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z4838 u78 78),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 Z2274 112),Z5974,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z2974 121),(R Z7157 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u112 Z3298 112),Z7838,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z4238,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5182,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6294,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z270,Z3522,Z270,Z270⟩,⟨Z1160,Z4548,Z1160,Z1160⟩,⟨Z1984,Z5533,Z1984,Z1984⟩,⟨Z2717,Z6589,Z2717,Z2717⟩⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,⟨(R u91 Z1372 91),Z4730,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2183 106),Z5742,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2880 u64 64),Z6879,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z3993 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z4858 u78 78),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2320,Z6038,Z2320,Z2320⟩,⟨(R u121 Z3026 121),Z7430,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3353,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1013 68),Z4302,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z5233,Z1865,Z1865⟩,⟨Z2611,Z6358,Z2611,Z2611⟩⟩,⟨⟨(R u79 Z327 79),Z3635,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1191 32),Z4614,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2027,Z5572,Z2027,Z2027⟩,⟨(R u117 Z2747 117),Z6642,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3823,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),(R Z4770 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2212,Z5812,Z2212,Z2212⟩,⟨Z2909,Z6980,Z2909,Z2909⟩⟩,⟨⟨(R u79 Z751 79),(R Z4025 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z4891 u78 78),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2415,Z6106,Z2415,Z2415⟩,⟨Z3087,(R Z7478 u64 64),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R Z7659 u64 64),(R u1 Z9 1)⟩,⟨Z887,(R Z4046 u78 78),Z887,Z887⟩,⟨(R u106 Z1752 106),Z5082,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u112 Z2486 112),Z6182,(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3420,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,Z4477,Z1088,Z1088⟩,⟨Z1944,Z5354,Z1944,Z1944⟩,⟨Z2671,Z6434,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z377 68),Z3690,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),Z4685,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2071 112),Z5676,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2783 117),Z6690,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z622 u15 15),Z3874,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R Z1496 u94 94),(R Z4797 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2242,Z5866,Z2242,Z2242⟩,⟨(R u121 Z2942 121),Z7076,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3243,Z7727,(R u65 Z30 65)⟩,⟨(R Z941 u27 27),Z4178,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,(R Z5140 u109 109),Z1805,Z1805⟩,⟨(R u112 Z2502 112),Z6246,(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3488,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,Z4518,Z1129,Z1129⟩,⟨Z1968,Z5413,Z1968,Z1968⟩,⟨Z2700,Z6502,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z430 65),Z3735,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,Z4708,Z1317,Z1317⟩,⟨(R u106 Z2169 106),Z5721,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u117 Z2833 117),Z6789,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u30 Z664 30),Z3954,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z4844 u78 78),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5994,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7171 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u112 Z3307 112),Z7849,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4248,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5187,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2580,Z6314,Z2580,Z2580⟩⟩,⟨⟨(R Z280 u78 78),Z3540,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1169,(R Z4590 u109 109),Z1169,Z1169⟩,⟨Z2001,Z5541,Z2001,Z2001⟩,⟨(R u53 Z2728 53),Z6602,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3780,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1376 91),(R Z4754 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2187 106),Z5751,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2893,Z6886,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z739 79),(R Z4001 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u79 Z1595 79),(R Z4872 u78 78),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2357,Z6054,Z2357,Z2357⟩,⟨(R u121 Z3036 121),(R Z7443 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3372,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),Z4308,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z5259,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2635,Z6378,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3642,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),(R Z4626 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,Z5579,Z2033,Z2033⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3829,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1413 32),(R (R Z4776 u78 78) u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2220,(R Z5823 u109 109),Z2220,Z2220⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4029 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,(R Z4895 u78 78),Z1659,Z1659⟩,⟨(R (R Z2425 u15 15) u48 48),Z6122,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3096,(R Z7487 u64 64),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3207 u94 94),Z7670,(R u1 Z14 1)⟩,⟨Z897,Z4136,Z897,Z897⟩,⟨Z1771,Z5103,Z1771,Z1771⟩,⟨(R u112 Z2490 112),Z6206,(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3427,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,Z4490,Z1103,Z1103⟩,⟨Z1948,Z5388,Z1948,Z1948⟩,⟨Z2679,(R Z6448 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z387,Z3696,Z387,Z387⟩,⟨(R u121 Z1271 121),Z4690,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,(R Z5684 u109 109),Z2079,Z2079⟩,⟨(R u117 Z2787 117),(R Z6706 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3878,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z4817 u78 78),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5871,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z2946,(R Z7081 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3259,Z7791,(R u65 Z34 65)⟩,⟨(R u91 Z952 91),Z4186,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R u112 Z2506 112),Z6266,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨Z248,Z3495,Z248,Z248⟩,⟨Z1134,Z4529,Z1134,Z1134⟩,⟨Z1972,Z5521,Z1972,Z1972⟩,⟨Z2706,Z6518,Z2706,Z2706⟩⟩,⟨⟨Z461,Z3743,Z461,Z461⟩,⟨(R Z1335 u94 94),Z4718,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2175 106),(R Z5727 u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u117 Z2843 117),Z6823,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u30 Z668 30),(R Z3977 u78 78),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u30 Z1519 30),(R Z4848 u78 78),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u106 Z2284 106),Z6010,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7237 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3321,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4266,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5192,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2584,Z6330,Z2584,Z2584⟩⟩,⟨⟨(R Z303 u15 15),Z3587,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1177,Z4600,Z1177,Z1177⟩,⟨Z2010,Z5556,Z2010,Z2010⟩,⟨(R u117 Z2738 117),Z6614,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3789,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1384 91),(R (R Z4760 u78 78) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2194,Z5802,Z2194,Z2194⟩,⟨Z2901,(R Z6931 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z743 79),(R Z4008 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1599 79),(R (R Z4877 u78 78) u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6078,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7466,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3380,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z4397,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z5290 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z6390,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z346 4),Z3649,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,(R Z4641 u109 109),Z1212,Z1212⟩,⟨Z2053,Z5584,Z2053,Z2053⟩,⟨(R u53 Z2755 53),Z6662,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3835,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1424 91),(R Z4781 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2225,(R Z5836 u109 109),Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z7023,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4034 u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1698 65),(R Z4899 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2435 112),Z6142,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3100,(R Z7545 u64 64),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3230,(R Z7681 u64 64),(R u65 Z20 65)⟩,⟨Z908,(R Z4158 u109 109),Z908,Z908⟩,⟨Z1788,Z5109,Z1788,Z1788⟩,⟨(R u112 Z2494 112),Z6218,(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3443,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1115,Z4498,Z1115,Z1115⟩,⟨Z1955,Z5405,Z1955,Z1955⟩,⟨Z2690,Z6470,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z398 1),Z3722,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4696,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5696,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2808 53),Z6716,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z656,Z3883,Z656,Z656⟩,⟨(R u30 Z1506 30),(R Z4822 u78 78),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5958,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z2951 57),Z7142,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3291,Z7819,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z961 91),Z4218,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),Z5178,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6282,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z253,Z3501,Z253,Z253⟩,⟨Z1146,Z4538,Z1146,Z1146⟩,⟨Z1976,Z5528,Z1976,Z1976⟩,⟨Z2713,(R Z6532 u64 64),Z2713,Z2713⟩⟩,⟨⟨(R u106 Z470 106),Z3753,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1339 u94 94),Z4723,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2179 106),Z5738,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u117 Z2847 117),Z6853,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u30 Z672 30),(R Z3984 u78 78),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u32 Z1557 32),(R Z4854 u78 78),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2302,(R Z6026 u64 64),Z2302,Z2302⟩,⟨(R u57 Z3002 57),Z7339,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3339,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4290,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5224,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R Z6346 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u79 Z315 79),Z3617,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1181,Z4608,Z1181,Z1181⟩,⟨Z2021,(R Z5562 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2742 117),(R Z6628 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3801,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1389 91),(R Z4765 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2199,Z5807,Z2199,Z2199⟩,⟨Z2905,(R Z6958 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4017 u78 78) u109 109),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1611 32),(R (R Z4881 u78 78) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u106 Z2391 106),Z6094,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3072,(R Z7473 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3386,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z4406,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5309,Z1924,Z1924⟩,⟨Z2661,Z6402,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z353 4),Z3674,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,Z4674,Z1224,Z1224⟩,⟨(R u112 Z2058 112),(R Z5655 u109 109),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2759 53),(R Z6672 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3858,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,(R Z4787 u78 78),Z1436,Z1436⟩,⟨Z2233,Z5856,Z2233,Z2233⟩,⟨(R u121 Z2934 121),(R Z7033 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4038 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1718,(R Z4903 u78 78),Z1718,Z1718⟩,⟨(R u79 Z2445 79),Z6158,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3104,Z7576,Z3104,Z3104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u117 Z3136 117) 121),(R Z7642 u64 64),(R u1 Z6 1)⟩,⟨Z877,(R Z4043 u78 78),Z877,Z877⟩,⟨(R u106 Z1743 106),Z5072,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u112 Z2483 112),Z6174,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3415,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,Z4469,Z1076,Z1076⟩,⟨Z1938,Z5336,Z1938,Z1938⟩,⟨Z2667,Z6426,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z371 68),Z3684,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),Z4681,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,Z5661,Z2066,Z2066⟩,⟨(R u117 Z2780 117),(R Z6686 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,⟨(R u30 Z1455 30),(R Z4794 u78 78),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2239,Z5862,Z2239,Z2239⟩,⟨(R u121 Z2939 121),Z7056,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3235 u64 64),(R Z7687 u64 64),(R u65 Z26 65)⟩,⟨Z917,Z4174,Z917,Z917⟩,⟨Z1799,Z5114,Z1799,Z1799⟩,⟨(R u112 Z2499 112),Z6234,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3471,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1126 u94 94),Z4506,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,Z5410,Z1963,Z1963⟩,⟨Z2697,(R Z6490 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z424 65),Z3730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z4702,Z1302,Z1302⟩,⟨(R u106 Z2164 106),(R Z5717 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2820 53),Z6744,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z661,Z3930,Z661,Z661⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z4840 u78 78),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 Z2275 112),Z5978,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7161,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3301,(R Z7841 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4243,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5183,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3531,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,Z4549,Z1161,Z1161⟩,⟨Z1986,(R Z5534 u109 109),Z1986,Z1986⟩,⟨Z2718,Z6592,Z2718,Z2718⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3775,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1373 91),Z4732,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2184 106),Z5745,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2881 u64 64),(R Z6880 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z3994 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 Z1592 91),(R (R Z4868 u78 78) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2321,Z6042,Z2321,Z2321⟩,⟨(R u121 Z3027 121),Z7431,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3355,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z4303,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5234,Z1871,Z1871⟩,⟨Z2613,Z6366,Z2613,Z2613⟩⟩,⟨⟨Z330,Z3637,Z330,Z330⟩,⟨Z1192,Z4617,Z1192,Z1192⟩,⟨Z2028,Z5575,Z2028,Z2028⟩,⟨(R u117 Z2748 117),Z6646,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3826,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z4772 u78 78),Z1394,Z1394⟩,⟨Z2215,Z5814,Z2215,Z2215⟩,⟨Z2910,(R Z6981 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z752 79),(R Z4026 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z4892 u78 78),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2418,Z6110,Z2418,Z2418⟩,⟨Z3088,(R Z7482 u64 64),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3179 u64 64),Z7661,(R u1 Z11 1)⟩,⟨Z888,(R Z4048 u78 78),Z888,Z888⟩,⟨(R u106 Z1755 106),Z5084,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u112 Z2487 112),Z6186,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3422,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 Z1090 30),Z4478,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1945,Z5361,Z1945,Z1945⟩,⟨Z2675,Z6438,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z378 68),Z3691,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4686,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2072,Z5678,Z2072,Z2072⟩,⟨(R u117 Z2784 117),Z6694,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z623 u15 15),Z3875,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1498 u94 94),(R Z4798 u78 78),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2250,Z5867,Z2250,Z2250⟩,⟨(R u121 Z2943 121),Z7077,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3244,Z7779,(R u65 Z31 65)⟩,⟨(R Z942 u27 27),Z4181,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1808,Z5146,Z1808,Z1808⟩,⟨(R u112 Z2503 112),Z6250,(R u112 Z2503 112),(R u112 Z2503 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3489,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1130,Z4520,Z1130,Z1130⟩,⟨Z1969,Z5414,Z1969,Z1969⟩,⟨Z2701,Z6506,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z431 65),Z3737,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z4713,Z1322,Z1322⟩,⟨(R u106 Z2171 106),Z5722,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2834 117),Z6791,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z665,Z3958,Z665,Z665⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z4845 u78 78),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5998,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z2979 121),(R Z7172 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3312 u96 96),(R Z7850 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4250,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5188,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6318,Z2581,Z2581⟩⟩,⟨⟨Z281,Z3550,Z281,Z281⟩,⟨Z1172,(R Z4592 u109 109),Z1172,Z1172⟩,⟨Z2003,(R Z5551 u109 109),Z2003,Z2003⟩,⟨(R u53 Z2735 53),Z6606,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3784,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1377 91),(R Z4756 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2188 106),Z5752,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2894,Z6899,Z2894,Z2894⟩⟩,⟨⟨(R u79 Z740 79),(R Z4002 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z4873 u78 78),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2358,Z6058,Z2358,Z2358⟩,⟨(R u121 Z3037 121),Z7455,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3373,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),Z4310,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z5263,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2639,Z6382,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z340 4),Z3644,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1205,(R Z4630 u109 109),Z1205,Z1205⟩,⟨Z2046,Z5581,Z2046,Z2046⟩,⟨(R u117 Z2752 117),Z6656,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3830,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u27 27),(R Z4778 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2221,(R Z5830 u109 109),Z2221,Z2221⟩,⟨(R u57 Z2921 57),(R Z7015 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4031 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u1 Z1663 1),(R Z4896 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2432 112),Z6126,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3097,(R Z7488 u64 64),Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3208 u94 94),(R Z7672 u64 64),(R u1 Z15 1)⟩,⟨Z899,Z4142,Z899,Z899⟩,⟨Z1776,Z5104,Z1776,Z1776⟩,⟨(R u112 Z2491 112),Z6210,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3428,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,Z4492,Z1105,Z1105⟩,⟨Z1949,(R Z5395 u109 109),Z1949,Z1949⟩,⟨Z2681,Z6450,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),Z3716,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4692,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R u117 Z2788 117),(R Z6708 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z653,Z3880,Z653,Z653⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R Z4818 u78 78) u109 109),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R Z2265 u42 42) u48 48),Z5872,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z2947 57),Z7114,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z35,Z3260,(R Z7795 u64 64),Z35⟩,⟨(R u91 Z954 91),Z4190,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1816,(R Z5166 u109 109),Z1816,Z1816⟩,⟨Z2507,Z6270,Z2507,Z2507⟩⟩,⟨⟨Z249,Z3496,Z249,Z249⟩,⟨Z1135,Z4530,Z1135,Z1135⟩,⟨Z1973,Z5523,Z1973,Z1973⟩,⟨Z2707,Z6522,Z2707,Z2707⟩⟩,⟨⟨(R Z462 u42 42),Z3745,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1336 u94 94),Z4720,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2176 106),(R Z5728 u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2844 117),Z6825,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u30 Z669 30),(R Z3978 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1520 30),(R Z4850 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 Z2285 112),Z6014,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z2999,(R Z7282 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3327,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4272,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5204,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2585,Z6334,Z2585,Z2585⟩⟩,⟨⟨Z304,Z3613,Z304,Z304⟩,⟨Z1178,Z4602,Z1178,Z1178⟩,⟨Z2012,Z5557,Z2012,Z2012⟩,⟨(R u117 Z2739 117),Z6618,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z546,Z3791,Z546,Z546⟩,⟨(R u91 Z1386 91),(R Z4762 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2196,Z5804,Z2196,Z2196⟩,⟨Z2902,Z6940,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z744 79),(R Z4013 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z4878 u78 78) u109 109),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6082,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7467 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3382,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4398,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z5303,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z6394,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3651,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,(R Z4642 u109 109),Z1215,Z1215⟩,⟨(R Z2054 u48 48),Z5585,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u53 Z2756 53),Z6664,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3837,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1429 91),(R Z4782 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2226,(R Z5837 u109 109),Z2226,Z2226⟩,⟨(R u121 Z2931 121),(R Z7026 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4035 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u65 Z1700 65),(R Z4900 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u79 Z2436 79) 112),Z6146,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3101,(R Z7565 u64 64),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,Z7683,(R u65 Z21 65)⟩,⟨Z911,Z4166,Z911,Z911⟩,⟨Z1789,Z5110,Z1789,Z1789⟩,⟨(R u112 Z2495 112),Z6222,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3445,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,Z4502,Z1118,Z1118⟩,⟨Z1957,Z5406,Z1957,Z1957⟩,⟨Z2691,Z6474,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z415 65),Z3725,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z4697,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5698,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2809 53),Z6725,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z657,Z3884,Z657,Z657⟩,⟨(R u30 Z1507 30),(R Z4823 u78 78),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5962,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u57 Z2953 57),(R Z7144 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3292,(R Z7822 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,Z4220,Z966,Z966⟩,⟨(R u4 Z1825 4),Z5179,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6284,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z254,Z3503,Z254,Z254⟩,⟨Z1151,Z4542,Z1151,Z1151⟩,⟨Z1977,Z5529,Z1977,Z1977⟩,⟨Z2714,Z6570,Z2714,Z2714⟩⟩,⟨⟨(R u106 Z476 106),Z3754,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1340 u94 94),Z4726,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2180 106),Z5739,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u117 Z2848 117),(R Z6862 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z732 79),(R Z3985 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1562 32),(R Z4855 u78 78),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2316,(R Z6028 u64 64),Z2316,Z2316⟩,⟨(R u57 Z3010 57),(R Z7342 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3341,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1008 68),Z4291,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z5226,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R Z6348 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u79 Z316 79),Z3619,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1182,Z4610,Z1182,Z1182⟩,⟨Z2024,(R Z5563 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2743 117),Z6630,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3803,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1390 91),(R Z4766 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2200,Z5808,Z2200,Z2200⟩,⟨Z2906,Z6966,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4018 u78 78) u109 109),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1612 32),(R (R Z4882 u78 78) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2401,(R Z6098 u64 64),Z2401,Z2401⟩,⟨(R Z3073 u64 64),Z7474,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3388,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),Z4410,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,Z5310,Z1925,Z1925⟩,⟨Z2662,Z6406,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z361 68),Z3675,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),Z4676,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,Z5657,Z2059,Z2059⟩,⟨(R u53 Z2760 53),Z6674,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3859,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1446 u96 96),(R Z4788 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨(R u121 Z2935 121),(R Z7035 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4039 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),(R Z5065 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u79 Z2446 79),Z6162,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u117 Z3142 117) 121),Z7657,(R u1 Z7 1)⟩,⟨Z882,(R Z4044 u78 78),Z882,Z882⟩,⟨(R u106 Z1746 106),Z5074,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u112 Z2484 112),Z6176,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3417,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1079,Z4470,Z1079,Z1079⟩,⟨Z1939,Z5337,Z1939,Z1939⟩,⟨Z2668,Z6430,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z372 68),Z3686,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,Z4682,Z1235,Z1235⟩,⟨(R u112 Z2067 112),(R Z5672 u109 109),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2781 117),(R Z6688 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z620 u15 15),Z3868,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1459,(R Z4795 u78 78),Z1459,Z1459⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨(R u121 Z2940 121),Z7070,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,Z7702,(R u65 Z28 65)⟩,⟨(R Z938 u27 27),Z4175,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z5129,Z1802,Z1802⟩,⟨(R u112 Z2500 112),Z6238,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3472,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1127 u94 94),Z4509,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1965,Z5411,Z1965,Z1965⟩,⟨Z2698,(R Z6492 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z427 65),Z3732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1305 30),Z4704,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u106 Z2166 106),Z5719,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2821 53),Z6746,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u30 Z662 30),Z3950,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z4841 u78 78) u109 109),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2276,Z5982,Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7162 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z88,(R u112 Z3302 112),(R Z7842 u64 64),Z88⟩,⟨(R u4 Z980 4),Z4245,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5185,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z6302,Z2560,Z2560⟩⟩,⟨⟨(R Z276 u78 78),Z3536,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1163,Z4550,Z1163,Z1163⟩,⟨Z1995,Z5538,Z1995,Z1995⟩,⟨(R u53 Z2721 53),Z6594,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3776,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1374 91),(R Z4751 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2185 106),Z5746,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2882,(R Z6882 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z737 79),(R Z3995 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1593 79),(R Z4870 u78 78),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2348,Z6046,Z2348,Z2348⟩,⟨(R u121 Z3028 121),(R Z7433 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3357,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),Z4305,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5254,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2623,Z6370,Z2623,Z2623⟩⟩,⟨⟨Z334,Z3639,Z334,Z334⟩,⟨(R u32 Z1197 32),Z4618,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2029,Z5576,Z2029,Z2029⟩,⟨(R u117 Z2749 117),(R Z6650 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3827,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1407 32),(R Z4773 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2216,Z5815,Z2216,Z2216⟩,⟨Z2911,(R Z6991 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z753 79),(R Z4027 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1623 32),(R Z4893 u78 78),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6114,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3093,Z7484,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3205,Z7663,(R u1 Z12 1)⟩,⟨Z890,Z4122,Z890,Z890⟩,⟨Z1761,Z5086,Z1761,Z1761⟩,⟨(R u112 Z2488 112),Z6190,(R u112 Z2488 112),(R u112 Z2488 112)⟩⟩,⟨⟨Z175,Z3424,Z175,Z175⟩,⟨(R u30 Z1093 30),(R Z4482 u109 109),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1946,Z5371,Z1946,Z1946⟩,⟨Z2677,Z6442,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z379 68),Z3692,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z4688,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2073 112),(R Z5681 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2785 117),(R Z6698 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3876,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1499,(R Z4814 u78 78),Z1499,Z1499⟩,⟨Z2252,Z5868,Z2252,Z2252⟩,⟨(R u121 Z2944 121),Z7078,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3246,(R Z7781 u64 64),(R u65 Z32 65)⟩,⟨(R u91 Z948 91),Z4182,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1813,Z5159,Z1813,Z1813⟩,⟨(R u112 Z2504 112),Z6258,(R u112 Z2504 112),(R u112 Z2504 112)⟩⟩,⟨⟨Z225,Z3491,Z225,Z225⟩,⟨Z1131,(R Z4522 u109 109),Z1131,Z1131⟩,⟨Z1970,Z5415,Z1970,Z1970⟩,⟨Z2703,Z6510,Z2703,Z2703⟩⟩,⟨⟨Z436,Z3738,Z436,Z436⟩,⟨Z1328,Z4714,Z1328,Z1328⟩,⟨(R u106 Z2173 106),Z5723,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2835 117),Z6804,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u30 Z666 30),Z3966,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u30 Z1517 30),(R Z4846 u78 78),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6002,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7197,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3317,(R Z7851 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4258,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5189,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z6322,Z2582,Z2582⟩⟩,⟨⟨Z291,Z3585,Z291,Z291⟩,⟨Z1175,Z4597,Z1175,Z1175⟩,⟨Z2008,Z5553,Z2008,Z2008⟩,⟨(R u53 Z2736 53),Z6610,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3786,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1379 91),(R Z4757 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2189,(R Z5793 u109 109),Z2189,Z2189⟩,⟨Z2895,(R Z6900 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z741 79),(R Z4004 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u91 Z1597 91),(R Z4874 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2368,Z6070,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7458,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3375,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z4312,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z5266,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2645,Z6384,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z341 4),Z3645,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R Z4634 u109 109),Z1209,Z1209⟩,⟨(R Z2051 u48 48),Z5582,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2753,Z6657,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z3831,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),(R Z4779 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2222,(R Z5833 u109 109),Z2222,Z2222⟩,⟨(R u57 Z2926 57),Z7018,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4032 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1689 65),(R Z4897 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2433 112),Z6134,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3098,(R Z7511 u64 64),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3209 u94 94),Z7674,(R u1 Z16 1)⟩,⟨Z901,Z4146,Z901,Z901⟩,⟨Z1782,Z5106,Z1782,Z1782⟩,⟨(R u112 Z2492 112),Z6212,(R u112 Z2492 112),(R u112 Z2492 112)⟩⟩,⟨⟨(R u1 Z187 1),Z3430,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1108,Z4494,Z1108,Z1108⟩,⟨Z1950,Z5403,Z1950,Z1950⟩,⟨Z2683,Z6462,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z3719,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4694,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),Z5694,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),(R Z6710 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z654,Z3881,Z654,Z654⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z4820 u78 78),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R Z2266 u42 42),Z5947,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2948 57),Z7116,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3261,(R Z7816 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,Z4198,Z956,Z956⟩,⟨Z1817,(R Z5167 u109 109),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6274,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z250,Z3498,Z250,Z250⟩,⟨Z1137,Z4532,Z1137,Z1137⟩,⟨Z1974,(R Z5524 u109 109),Z1974,Z1974⟩,⟨Z2709,Z6526,Z2709,Z2709⟩⟩,⟨⟨(R Z464 u42 42),Z3749,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1337 u94 94),Z4721,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2177 106),(R Z5729 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2845 117),Z6827,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z670,(R Z3980 u78 78),Z670,Z670⟩,⟨Z1553,(R (R Z4851 u78 78) u109 109),Z1553,Z1553⟩,⟨(R u112 Z2287 112),Z6018,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 Z3000 57),Z7295,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3331,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4278,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5206,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2598,Z6338,Z2598,Z2598⟩⟩,⟨⟨(R Z306 u15 15),Z3614,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1179,Z4604,Z1179,Z1179⟩,⟨Z2014,Z5558,Z2014,Z2014⟩,⟨(R u117 Z2740 117),Z6622,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3794,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),(R Z4763 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2197,Z5805,Z2197,Z2197⟩,⟨Z2903,Z6944,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z745 79),(R Z4014 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z4879 u78 78) u109 109),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6086,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3052,Z7468,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3384,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4400,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z5305,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2659,(R Z6398 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z351 4),Z3671,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,(R Z4646 u109 109),Z1218,Z1218⟩,⟨(R Z2055 u48 48),Z5586,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2757 53),Z6666,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3839,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1430 91),(R Z4783 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2230,Z5854,Z2230,Z2230⟩,⟨(R u121 Z2932 121),(R Z7030 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4036 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1706,(R Z4901 u78 78),Z1706,Z1706⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6150,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3102,(R Z7566 u64 64),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3232 u64 64),(R Z7684 u64 64),(R u65 Z23 65)⟩,⟨Z913,Z4168,Z913,Z913⟩,⟨Z1790,Z5111,Z1790,Z1790⟩,⟨(R u112 Z2496 112),Z6226,(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3446,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),Z4503,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1959,Z5407,Z1959,Z1959⟩,⟨Z2693,Z6476,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z418 65),Z3726,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z4698,Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5699,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),(R Z6730 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u30 Z658 30),Z3885,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1509 30),(R Z4824 u78 78),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u106 Z2271 106),Z5966,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2955 57),Z7150,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u112 Z3293 112),(R Z7831 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4222 u109 109),Z970,Z970⟩,⟨(R u4 Z1827 4),Z5180,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6286,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z258,Z3505,Z258,Z258⟩,⟨Z1153,Z4545,Z1153,Z1153⟩,⟨Z1981,Z5530,Z1981,Z1981⟩,⟨Z2715,Z6578,Z2715,Z2715⟩⟩,⟨⟨(R u106 Z482 106),Z3756,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1368 91),Z4727,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2181 106),Z5740,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2859,Z6871,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z733 79),(R Z3986 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1568,(R Z4856 u78 78),Z1568,Z1568⟩,⟨Z2318,Z6030,Z2318,Z2318⟩,⟨(R u57 Z3011 57),Z7367,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3351,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),Z4293,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z5227 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,Z6350,Z2609,Z2609⟩⟩,⟨⟨(R u79 Z321 79),Z3632,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1184 32),Z4612,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2025,(R Z5564 u109 109),Z2025,Z2025⟩,⟨(R u117 Z2744 117),Z6634,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3806,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),(R Z4767 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨Z2907,(R Z6970 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4019 u78 78) u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1614 32),(R Z4889 u78 78),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2412,(R Z6100 u64 64),Z2412,Z2412⟩,⟨(R Z3074 u64 64),Z7476,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3390,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),Z4414,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1933,Z5312,Z1933,Z1933⟩,⟨Z2663,Z6414,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z365 68),Z3677,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),Z4678,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2061 112),Z5658,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u53 Z2761 53),Z6678,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,Z3860,Z599,Z599⟩,⟨Z1447,(R Z4790 u78 78),Z1447,Z1447⟩,⟨Z2236,Z5859,Z2236,Z2236⟩,⟨(R u121 Z2936 121),(R Z7036 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4040 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5067,Z1735,Z1735⟩,⟨(R u79 Z2447 79),(R Z6166 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37929 ok37929)
