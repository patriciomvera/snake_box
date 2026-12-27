import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s19239 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1026915279751708700) (lf 155655) (lf 155655)) (node (lf 62125695688745) (lf 9298239990318203011150) (lf 62125695688745) (lf 62125695688745)) (node (lf 107598678076771388835266596) (lf 1044916484389994516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)) (node (node (lf 1155085) (lf 117656200593436) (lf 1155085) (lf 1155085)) (node (lf 98530627489893313900199942) (lf 124804099473422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 14898659360) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539327)) (node (node (lf 963853893275631750) (lf 8456454174) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 131406606491791) (lf 15235530784) (lf 131406606491791) (lf 131406606491791)) (lf 2056403) (lf 1080958477495304236)) (node (node (lf 10625756950164884619280) (lf 1135043453861691438) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9076798002144061571270) (lf 76969840738316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139) (lf 125353386082394))) (node (node (node (lf 172037) (lf 136347495284764) (lf 172037) (lf 172037)) (node (lf 31339638464533) (lf 8486529217773582450784) (lf 31339638464533) (lf 31339638464533)) (node (lf 66527500755045) (lf 8559982887014198624278) (lf 66527500755045) (lf 66527500755045)) (lf 3342681)) (node (node (lf 25840603750411) (lf 1117018059967332380) (lf 25840603750411) (lf 25840603750411)) (node (lf 7047094345) (lf 124804502257684) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 122060286918704) (lf 16980484325) (lf 16980484325)) (lf 9060171804)) (node (node (lf 32437673631771) (lf 810742494819418156) (lf 32437673631771) (lf 32437673631771)) (node (lf 101553310987325458780586000) (lf 15234170928) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16980549861) (lf 918833288956182580)) (node (node (lf 6641602578041397330052) (lf 1026919679543509044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 136903762043081) (lf 675618013457858574) (lf 136903762043081) (lf 136903762043081)) (lf 3293453) (lf 1035951068658057312))) (node (node (node (lf 204817) (lf 117653516009500) (lf 204817) (lf 204817)) (node (lf 11585104750433446281242) (lf 1135032458879664228) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 132506789388489) (lf 1044917583901818902) (lf 132506789388489) (lf 132506789388489)) (lf 3457383)) (node (node (lf 5435957261) (lf 1135001672419213342) (lf 5435957261) (lf 5435957261)) (node (lf 6107521091) (lf 1022425977131155478) (lf 6107521091) (lf 6107521091)) (lf 16175194343) (lf 126450682527751)) (node (node (lf 15944730714125) (lf 1026915281496997932) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855446076609906933904) (lf 124808529051708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023655) (lf 927853682484691020)) (node (node (lf 3825606697) (lf 1080987063388209210) (lf 3825606697) (lf 3825606697)) (node (lf 8389238813) (lf 78069352366094) (lf 8389238813) (lf 8389238813)) (lf 3211553) (lf 1135039056419192944))) (node (node (node (lf 1384601) (lf 1117004865827602460) (lf 1384601) (lf 1384601)) (node (lf 5033730115) (lf 1022407284762116108) (lf 5033730115) (lf 5033730115)) (node (lf 614443) (lf 122056125906970) (lf 614443) (lf 614443)) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 138546787074078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062963875027697860) (lf 1130522264061280282) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 958515) (lf 9060073502)) (node (node (lf 18144022454295) (lf 113255738097710) (lf 18144022454295) (lf 18144022454295)) (node (lf 1098997070428668052) (lf 138003609223256) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 139105000128748) (lf 113258758094926)) (node (node (lf 33538393350157) (lf 1135019264605634636) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101272273) (lf 675621310113693716) (lf 15101272273) (lf 15101272273)) (lf 3473717) (lf 113254932398108)))) (node (node (node (node (lf 286739) (lf 1135001672419213340) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 9298239994716249522262) (lf 1466419) (lf 1466419)) (node (lf 9003056068993060733092) (lf 936830091722719252) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457359)) (node (node (lf 81000834017453136196747268) (lf 131948912263196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8486430125394151096454) (lf 124804099604494) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 90163711967268) (lf 7584194637) (lf 7584194637)) (lf 126452897726469)) (node (node (lf 3825410071) (lf 1035953265466703902) (lf 3825410071) (lf 3825410071)) (node (lf 8781650092566125297806) (lf 124805576065060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056518695862450) (lf 1135001673158066220)) (node (node (lf 3422871587) (lf 1008905279020417076) (lf 3422871587) (lf 3422871587)) (node (lf 9076798002144061472918) (lf 999889286625263628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567) (lf 131950321729626))) (node (node (node (lf 1220741) (lf 918833285130780700) (lf 1220741) (lf 1220741)) (node (lf 99517749035156) (lf 8855473106447699329120) (lf 99517749035156) (lf 99517749035156)) (node (lf 66527500754985) (lf 882787994900365334) (lf 66527500754985) (lf 66527500754985)) (lf 3490139)) (node (node (lf 81605370723237347941498886) (lf 1117019159478976540) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 14564270279) (lf 1022425976996937748) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 127558247841848) (lf 16980484269) (lf 16980484269)) (lf 117653515763719)) (node (node (lf 50031738707987) (lf 810742499382820908) (lf 50031738707987) (lf 50031738707987)) (node (lf 101553901350691461164236816) (lf 124808529051696) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16443547829) (lf 1116991672560844852)) (node (node (lf 8412526040113757855876) (lf 9298276004821570879540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16711884953) (lf 999881590177972238) (lf 16711884953) (lf 16711884953)) (lf 3178773) (lf 123154363039840))) (node (node (node (lf 79791760605869320014184452) (lf 126450682773532) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33539064504365) (lf 1117019159881777254) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150666052579048063176) (lf 999913476552523798) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457387)) (node (node (lf 9731956877) (lf 138546786975774) (lf 9731956877) (lf 9731956877)) (node (lf 13758980235) (lf 1044959918186889238) (lf 13758980235) (lf 13758980235)) (lf 62129722499121) (lf 131950455947292)) (node (node (lf 1946378253) (lf 1135001672554086444) (lf 1946378253) (lf 1946378253)) (node (lf 6107586579) (lf 1022435875822960708) (lf 6107586579) (lf 6107586579)) (lf 13872496543863466164312) (lf 1008918475643289676)) (node (node (lf 15637749927) (lf 1135039055815114810) (lf 15637749927) (lf 15637749927)) (node (lf 15034212566) (lf 972855590743441422) (lf 15034212566) (lf 15034212566)) (lf 3309861) (lf 131949851967495))) (node (node (node (lf 1138699) (lf 1008919572671741980) (lf 1138699) (lf 1138699)) (node (lf 8338874188302428700867) (lf 124803965485068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056429) (lf 1044919782925107226) (lf 2056429) (lf 2056429)) (lf 3375485)) (node (node (lf 10182836929063844724740) (lf 113255738097694) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1062962225558880396) (lf 124805575901216) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 811091) (lf 123154362794014)) (node (node (lf 1288047087694594070) (lf 123151745499182) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 48934106587207) (lf 5682263784414951669772) (lf 48934106587207) (lf 48934106587207)) (lf 210015244730478) (lf 1117005966346223694)) (node (node (lf 95119232770189) (lf 1008918475173527628) (lf 95119232770189) (lf 95119232770189)) (node (lf 811075) (lf 693635708623208468) (lf 811075) (lf 811075)) (lf 3309881) (lf 131948911771676)))) (node (node (node (node (lf 1138823) (lf 112155286683676) (lf 1138823) (lf 1138823)) (node (lf 1482931) (lf 123153758814298) (lf 1482931) (lf 1482931)) (node (lf 108203214782563847118798918) (lf 693636808134836246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293521)) (node (node (lf 112711552835723) (lf 1026943867054456860) (lf 112711552835723) (lf 112711552835723)) (node (lf 4899528773) (lf 1022435872199081998) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 1044925280483213348) (lf 7315693613) (lf 7315693613)) (lf 8925855772)) (node (node (lf 5972893717) (lf 1135033558256893982) (lf 5972893717) (lf 5972893717)) (node (lf 53331750412365) (lf 1022431475628900388) (lf 53331750412365) (lf 53331750412365)) (lf 8121131061) (lf 113258623778862)) (node (node (lf 55528894341157) (lf 918833286070501428) (lf 55528894341157) (lf 55528894341157)) (node (lf 66526426882073) (lf 5534689832924518449166) (lf 66526426882073) (lf 66526426882073)) (lf 3227913) (lf 138547525812314))) (node (node (node (lf 122887) (lf 1008905279020367900) (lf 122887) (lf 122887)) (node (lf 134152566636692) (lf 9298276029010826690656) (lf 134152566636692) (lf 134152566636692)) (node (lf 66527500738601) (lf 122055857274902) (lf 66527500738601) (lf 66527500738601)) (lf 3318163)) (node (node (lf 113259295359110) (lf 1135039055815114780) (lf 113259295359110) (lf 113259295359110)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (lf 7584211023) (lf 123151744991237)) (node (node (lf 1269906) (lf 1135001672419328044) (lf 1269906) (lf 1269906)) (node (lf 123709085556937) (lf 15234203704) (lf 123709085556937) (lf 123709085556937)) (lf 8121147479) (lf 112159112134714)) (node (node (lf 1384489) (lf 123151745499194) (lf 1384489) (lf 1384489)) (node (lf 8389402715) (lf 693632411967373326) (lf 8389402715) (lf 8389402715)) (lf 3293461) (lf 1117018060839911524))) (node (node (node (lf 1646727) (lf 8456192028) (lf 1646727) (lf 1646727)) (node (lf 68723570860077) (lf 1135043453995942008) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150666052579047833768) (lf 882790193923620890) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408241)) (node (node (lf 1543675923) (lf 1008905279020367902) (lf 1543675923) (lf 1543675923)) (node (lf 42336231399437) (lf 124804905009178) (lf 42336231399437) (lf 42336231399437)) (lf 13577312605488510795824) (lf 138546786828293)) (node (node (lf 2214830101) (lf 112155286781998) (lf 2214830101) (lf 2214830101)) (node (lf 14430134467) (lf 1022435875957178438) (lf 14430134467) (lf 14430134467)) (lf 1121531563521933528) (lf 1035940073541779532)) (node (node (lf 3154468899) (lf 138546921832506) (lf 3154468899) (lf 3154468899)) (node (lf 1843297) (lf 936826793187737614) (lf 1843297) (lf 1843297)) (lf 3359023) (lf 136348368355448))) (node (node (node (lf 9597722763) (lf 1135020364117164060) (lf 9597722763) (lf 9597722763)) (node (lf 13758963909) (lf 1022435872064864268) (lf 13758963909) (lf 13758963909)) (node (lf 2056431) (lf 114354578391072) (lf 2056431) (lf 2056431)) (lf 3473789)) (node (node (lf 810731505810817156) (lf 1117010363385823262) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 44535523106831) (lf 15234203680) (lf 44535523106831) (lf 44535523106831)) (lf 2023669) (lf 138547525812254)) (node (node (lf 18144022470673) (lf 138546787336238) (lf 18144022470673) (lf 18144022470673)) (node (lf 122610110882003) (lf 6125012663782550487052) (lf 122610110882003) (lf 122610110882003)) (lf 2072817) (lf 1008923973201428566)) (node (node (lf 129753983303820) (lf 8855473095452583051340) (lf 129753983303820) (lf 129753983303820)) (node (lf 1859779) (lf 7969687075554907602964) (lf 1859779) (lf 1859779)) (lf 3506491) (lf 94561087356956)))) (node (node (node (node (lf 1597579) (lf 123151745138716) (lf 1597579) (lf 1597579)) (node (lf 1466515) (lf 131949851967578) (lf 1466515) (lf 1466515)) (node (lf 9076870068535266394278) (lf 7231817313704694988822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 918828891447050372) (lf 1135030259721961500) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 5436416069) (lf 1022399588717477908) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 1044926379994841126) (lf 16175177957) (lf 16175177957)) (lf 98959536390151)) (node (node (lf 10268893333) (lf 138546921832478) (lf 10268893333) (lf 10268893333)) (node (lf 62127843434513) (lf 1022425978204897318) (lf 62127843434513) (lf 62127843434513)) (lf 16980582645) (lf 131950321729582)) (node (node (lf 125906229436579) (lf 8855446060660679245876) (lf 125906229436579) (lf 125906229436579)) (node (lf 15101272279) (lf 999880490666328078) (lf 15101272279) (lf 15101272279)) (lf 3178765) (lf 1026943869269082208))) (node (node (node (lf 1171591) (lf 1135006070465789980) (lf 1171591) (lf 1171591)) (node (lf 1405189058262892568) (lf 9298240002412830916708) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 132506789404901) (lf 999889287296352278) (lf 132506789404901) (lf 132506789404901)) (lf 3424613)) (node (node (lf 3288473615) (lf 138546921832476) (lf 3288473615) (lf 3288473615)) (node (lf 1663051) (lf 137998775877654) (lf 1663051) (lf 1663051)) (lf 7449927727) (lf 125353251864604)) (node (node (lf 18143888236565) (lf 8412724198492798189612) (lf 18143888236565) (lf 18143888236565)) (node (lf 132505178579089) (lf 124809065988152) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791) (lf 131950321729594)) (node (node (lf 7046766631) (lf 138546787336250) (lf 7046766631) (lf 7046766631)) (node (lf 8389353501) (lf 999883789201260558) (lf 8389353501) (lf 8389353501)) (lf 3293463) (lf 125353252077668))) (node (node (node (lf 1646725) (lf 1008918473160097820) (lf 1646725) (lf 1646725)) (node (lf 68723570810909) (lf 1022401787203895308) (lf 68723570810909) (lf 68723570810909)) (node (lf 892971) (lf 122056125710362) (lf 892971) (lf 892971)) (lf 3424627)) (node (node (lf 10403094675) (lf 117653516009502) (lf 10403094675) (lf 10403094675)) (node (lf 114912724082829) (lf 1130512368456482842) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919587536) (lf 8455946245)) (node (node (lf 33537050976269) (lf 131948912001070) (lf 33537050976269) (lf 33537050976269)) (node (lf 16443449493) (lf 124809469624400) (lf 16443449493) (lf 16443449493)) (lf 1007675) (lf 1135019265209892940)) (node (node (lf 11611234443) (lf 8265105227498765598796) (lf 11611234443) (lf 11611234443)) (node (lf 53332287299617) (lf 972855590743670798) (lf 53332287299617) (lf 53332287299617)) (lf 3244337) (lf 138547525828732))) (node (node (node (lf 10403045515) (lf 1026938369496236060) (lf 10403045515) (lf 10403045515)) (node (lf 1630279) (lf 1022399588314824718) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 14898626592) (lf 1859755) (lf 1859755)) (lf 3408255)) (node (node (lf 10256524826167014998022) (lf 126450683035678) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 114912858267791) (lf 114355853721632) (lf 114912858267791) (lf 114912858267791)) (lf 2056439) (lf 94566925942828)) (node (node (lf 10625473221738958618640) (lf 1080990361923141678) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119311441649815) (lf 7674539165976971395084) (lf 119311441649815) (lf 119311441649815)) (lf 2040033) (lf 1135024762902249558)) (node (node (lf 11142328842871013457958) (lf 1135019264740130892) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 107598678076773038304280644) (lf 891794094777696276) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567) (lf 927836086473162780))))) (node (node (node (node (node (lf 548871) (lf 1035922479140667420) (lf 548871) (lf 548871)) (node (lf 62125695688721) (lf 9298276019115222040654) (lf 62125695688721) (lf 62125695688721)) (node (lf 128108474179749) (lf 999889287162134548) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 42334217805837) (lf 123151745499164) (lf 42334217805837) (lf 42334217805837)) (node (lf 98531217821732469624815622) (lf 137998239006734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 122059078811680) (lf 1941613) (lf 1941613)) (lf 9059926021)) (node (node (lf 1253401) (lf 1080987063388209182) (lf 1253401) (lf 1253401)) (node (lf 8781650092566125297862) (lf 16846143520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795) (lf 1080958476085460999)) (node (node (lf 10625756950164750401552) (lf 136347898544174) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8191327264458147414166) (lf 936825693675978764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227907) (lf 126450683035653))) (node (node (node (lf 303109) (lf 138546786975772) (lf 303109) (lf 303109)) (node (lf 33538661720085) (lf 8855464099248444571744) (lf 33538661720085) (lf 33538661720085)) (node (lf 57731273498697) (lf 82466593570838) (lf 57731273498697) (lf 57731273498697)) (lf 3391835)) (node (node (lf 43433863667727) (lf 1135032458745249820) (lf 43433863667727) (lf 43433863667727)) (node (lf 7047159881) (lf 124804502323220) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 127550328635448) (lf 15906676941) (lf 15906676941)) (lf 112159246352412)) (node (node (lf 50029859676187) (lf 8264952087519248678956) (lf 50029859676187) (lf 50029859676187)) (node (lf 101553901283135817486237712) (lf 15234203696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2072821) (lf 98964972716084)) (node (node (lf 8412490009117514285188) (lf 9298194940028278063156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 136903762043033) (lf 7231799294908138962958) (lf 136903762043033) (lf 136903762043033)) (lf 3326221) (lf 1080987064931844192))) (node (node (node (lf 598033) (lf 6040272924) (lf 598033) (lf 598033)) (node (lf 11585104750433446215706) (lf 9298240003512342544486) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 132506789388457) (lf 936831191234347030) (lf 132506789388457) (lf 132506789388457)) (lf 3309929)) (node (node (lf 3288604689) (lf 6040174622) (lf 3288604689) (lf 3288604689)) (node (lf 6107521035) (lf 1022431474689376278) (lf 6107521035) (lf 6107521035)) (lf 16175194319) (lf 126452897726492)) (node (node (lf 33537051025429) (lf 9298239971626505338924) (lf 33537051025429) (lf 33537051025429)) (node (lf 8855446076609772716176) (lf 127558583386172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2023639) (lf 963882479369502796)) (node (node (lf 7046832169) (lf 1135030259721961530) (lf 7046832169) (lf 7046832169)) (node (lf 1567320846488928284) (lf 882783596853854222) (lf 1567320846488928284) (lf 1567320846488928284)) (lf 3244321) (lf 1135039056553410672))) (node (node (node (lf 1646745) (lf 1135019264605519900) (lf 1646745) (lf 1646745)) (node (lf 5570617411) (lf 1022408384273760268) (lf 5570617411) (lf 5570617411)) (node (lf 109412288176133264657432618) (lf 936833390257602586) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 1220629) (lf 112156226453534) (lf 1220629) (lf 1220629)) (node (lf 936861435992506508) (lf 124809469181978) (lf 936861435992506508) (lf 936861435992506508)) (lf 974947) (lf 98965106622494)) (node (node (lf 18144022454287) (lf 1135020364117164078) (lf 18144022454287) (lf 18144022454287)) (node (lf 134154513055892) (lf 1044959922616074328) (lf 134154513055892) (lf 134154513055892)) (lf 1720444884832141422) (lf 1008919575289135182)) (node (node (lf 90673421238059478307651620) (lf 112158642487372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709958062288) (lf 675621311724306452) (lf 123709958062288) (lf 123709958062288)) (lf 3211577) (lf 6040043548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566456066076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 9298276023513268551766) (lf 3959857203) (lf 3959857203)) (node (lf 9003074083391570215076) (lf 1044916484390223892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833)) (node (node (lf 81000834017453136398098436) (lf 136347495645212) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8486466154191170060422) (lf 124804099670030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 90163980402724) (lf 7584194605) (lf 7584194605)) (lf 131950455947269)) (node (node (lf 5972893719) (lf 1117018059967332382) (lf 5972893719) (lf 5972893719)) (node (lf 8781650092566125265038) (lf 124805576097828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157) (lf 94566926499884)) (node (node (lf 11208532131) (lf 1080962874132086836) (lf 11208532131) (lf 11208532131)) (node (lf 1777753) (lf 936825693676208140) (lf 1777753) (lf 1777753)) (lf 3383707) (lf 131950455947354))) (node (node (node (lf 1351813) (lf 927840484519739420) (lf 1351813) (lf 1351813)) (node (lf 134152566751396) (lf 9298194964217533874272) (lf 134152566751396) (lf 134152566751396)) (node (lf 66528037642341) (lf 891795194289324054) (lf 66528037642341) (lf 66528037642341)) (lf 3539291)) (node (node (lf 79174434898054) (lf 1135033558256893980) (lf 79174434898054) (lf 79174434898054)) (node (lf 15638012103) (lf 1022431474555158548) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 972891874627551292) (lf 15906480301) (lf 15906480301)) (lf 6040027141)) (node (node (lf 50031738707979) (lf 1008900880973905964) (lf 50031738707979) (lf 50031738707979)) (node (lf 123709085573325) (lf 124809065988144) (lf 123709085573325) (lf 123709085573325)) (lf 2007221) (lf 1135006071070359604)) (node (node (lf 1368103) (lf 1135006070600597556) (lf 1368103) (lf 1368103)) (node (lf 9150593986187843141784) (lf 693632410088325134) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195157) (lf 1035953267681312868))) (node (node (node (lf 1187975) (lf 131948912001052) (lf 1187975) (lf 1187975)) (node (lf 33539064504349) (lf 1135033558391292006) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052579048063144) (lf 84665616826394) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539307)) (node (node (lf 14026940559) (lf 8456093726) (lf 14026940559) (lf 14026940559)) (node (lf 13893198019) (lf 124804904779802) (lf 13893198019) (lf 13893198019)) (lf 62129454063665) (lf 136348368306204)) (node (node (lf 4093878299) (lf 98959939239982) (lf 4093878299) (lf 4093878299)) (node (lf 1761491) (lf 124809469526084) (lf 1761491) (lf 1761491)) (lf 13872496543863466164280) (lf 1008918475777507404)) (node (node (lf 15637749925) (lf 131949851967546) (lf 15637749925) (lf 15637749925)) (node (lf 15034212558) (lf 122055320403982) (lf 15034212558) (lf 15034212558)) (lf 3227943) (lf 1135043453861691397))) (node (node (node (lf 1006739467) (lf 1026933971449659420) (lf 1006739467) (lf 1006739467)) (node (lf 1613893) (lf 1022424876948422668) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 999917874867535898) (lf 1941707) (lf 1941707)) (lf 3391869)) (node (node (lf 10182836931263069331460) (lf 1135020364117164062) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1062963875027648652) (lf 124805710135328) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 811059) (lf 126452897726494)) (node (node (lf 1288047087694594062) (lf 125351037190190) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 48934106488855) (lf 666609712812425228) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884832141422) (lf 1135020364855738446)) (node (node (lf 95119165653132) (lf 8486529206778466173004) (lf 95119165653132) (lf 95119165653132)) (node (lf 811043) (lf 693635710502256660) (lf 811043) (lf 811043)) (lf 3359035) (lf 136347495153692)))) (node (node (node (node (lf 1204359) (lf 113254932529180) (lf 1204359) (lf 1204359)) (node (lf 12148170915) (lf 125352782102618) (lf 12148170915) (lf 12148170915)) (node (lf 108203214782563847118798886) (lf 693636809208578070) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)) (node (node (lf 112711552868493) (lf 1035951066443415580) (lf 112711552868493) (lf 112711552868493)) (node (lf 5436416071) (lf 124809469083662) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 1044925280483246116) (lf 8389501005) (lf 8389501005)) (lf 9060073500)) (node (node (lf 3825475609) (lf 1135039055815114782) (lf 3825475609) (lf 3825475609)) (node (lf 62127843434573) (lf 1022435873675477028) (lf 62127843434573) (lf 62127843434573)) (lf 8389566565) (lf 8926216238)) (node (node (lf 88253503491431971867082756) (lf 9298077846437966217268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12691792317210438467608) (lf 5682263785514463297550) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260681) (lf 8456454149))) (node (node (node (lf 188423) (lf 1026919677798285340) (lf 188423) (lf 188423)) (node (lf 1368215) (lf 1135030259856408672) (lf 1368215) (lf 1368215)) (node (lf 66528037642313) (lf 1044917583901622294) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 1187857) (lf 131949851967516) (lf 1187857) (lf 1187857)) (node (lf 14564335817) (lf 1022401787874983958) (lf 14564335817) (lf 14564335817)) (lf 7584210991) (lf 123151744991239)) (node (node (lf 1269898) (lf 94566456180780) (lf 1269898) (lf 1269898)) (node (lf 132505178579145) (lf 124807723647032) (lf 132505178579145) (lf 132505178579145)) (lf 8523800679) (lf 113254932627461)) (node (node (lf 2751782949) (lf 126450683035706) (lf 2751782949) (lf 2751782949)) (node (lf 6510305309) (lf 7231817309306648477710) (lf 6510305309) (lf 6510305309)) (lf 3162391) (lf 1135032458745249797))) (node (node (node (lf 1187973) (lf 927853678659469340) (lf 1187973) (lf 1187973)) (node (lf 68723570860061) (lf 1022395190134030348) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052578913616040) (lf 891797393312579610) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3441009)) (node (node (lf 1812111379) (lf 1026919677798285342) (lf 1812111379) (lf 1812111379)) (node (lf 5436448837) (lf 137999044542490) (lf 5436448837) (lf 5436448837)) (lf 16175194345) (lf 138547391594524)) (node (node (lf 33537319477261) (lf 6040272942) (lf 33537319477261) (lf 33537319477261)) (node (lf 14430134419) (lf 124809469542470) (lf 14430134419) (lf 14430134419)) (lf 1024123) (lf 1080976069681348684)) (node (node (lf 3959808043) (lf 927853679464792140) (lf 3959808043) (lf 3959808043)) (node (lf 6510288977) (lf 972855590743572494) (lf 6510288977) (lf 6510288977)) (lf 3457327) (lf 138546921832453))) (node (node (node (lf 10403029131) (lf 113258154016796) (lf 10403029131) (lf 10403029131)) (node (lf 15369576645) (lf 124809469067276) (lf 15369576645) (lf 15369576645)) (node (lf 1958091) (lf 14898561056) (lf 1958091) (lf 1958091)) (lf 3539325)) (node (node (lf 1237015) (lf 1135024762163740702) (lf 1237015) (lf 1237015)) (node (lf 12322920481182758551566) (lf 16844816416) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007267) (lf 8926511134)) (node (node (lf 53328528793629) (lf 8456454190) (lf 53328528793629) (lf 53328528793629)) (node (lf 122610110881991) (lf 693631311650439180) (lf 122610110881991) (lf 122610110881991)) (lf 2072801) (lf 1008923973335646294)) (node (node (lf 1062944631225090188) (lf 9150621000632472748108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1859747) (lf 999883789603913748) (lf 1859747) (lf 1859747)) (lf 3522875) (lf 810742494416699420)))) (node (node (node (node (lf 1335443) (lf 125351036829724) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 1135043453861691482) (lf 1482805) (lf 1482805)) (node (lf 9076870067985174806694) (lf 7305604289999667413014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993)) (node (node (lf 918828891648401540) (lf 123153758814236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 5973286981) (lf 1022401787740766228) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 999917875672842278) (lf 16980517101) (lf 16980517101)) (lf 98965106622492)) (node (node (lf 14563877015) (lf 94561892679724) (lf 14563877015) (lf 14563877015)) (node (lf 62128917192781) (lf 1022431475763118118) (lf 62128917192781) (lf 62128917192781)) (lf 16712114405) (lf 138547391594542)) (node (node (lf 99517413531813) (lf 9150593965840568942644) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564384969) (lf 675618011578810382) (lf 14564384969) (lf 14564384969)) (lf 3195149) (lf 1026943869403299936))) (node (node (node (lf 1237127) (lf 98964502642716) (lf 1237127) (lf 1237127)) (node (lf 1405189058262794264) (lf 1080989263351119972) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904835916005) (lf 1044917583901753366) (lf 136904835916005) (lf 136904835916005)) (lf 3457381)) (node (node (lf 5435957263) (lf 94561087356958) (lf 5435957263) (lf 5435957263)) (node (lf 5302231115) (lf 1022407285433204758) (lf 5302231115) (lf 5302231115)) (lf 8523735119) (lf 125351036682247)) (node (node (lf 18143888236557) (lf 8855446056262632734764) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855446076609906966728) (lf 15235530808) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16712130775) (lf 138547391594554)) (node (node (lf 3288670245) (lf 8456454202) (lf 3288670245) (lf 3288670245)) (node (lf 8389402701) (lf 8559982882616152113166) (lf 8389402701) (lf 8389402701)) (lf 3408159) (lf 1080990361923141639))) (node (node (node (lf 1253521) (lf 1026932871938015260) (lf 1253521) (lf 1253521)) (node (lf 68723570745373) (lf 1130488178260787212) (lf 68723570745373) (lf 68723570745373)) (node (lf 909387) (lf 1044919782924877850) (lf 909387) (lf 909387)) (lf 3252619)) (node (node (lf 12013707411) (lf 6040272926) (lf 12013707411) (lf 12013707411)) (node (lf 130306155323589) (lf 1022431474957811738) (lf 130306155323589) (lf 130306155323589)) (lf 974965) (lf 8926511132)) (node (node (lf 1946329101) (lf 138546787074094) (lf 1946329101) (lf 1946329101)) (node (lf 134154915823812) (lf 138003609157712) (lf 134154915823812) (lf 134154915823812)) (lf 2072827) (lf 1135019265344110668)) (node (node (lf 1417261) (lf 9298122895628379537484) (lf 1417261) (lf 1417261)) (node (lf 123710025179345) (lf 999913476015652878) (lf 123710025179345) (lf 123710025179345)) (lf 3260721) (lf 3087253532))) (node (node (node (lf 11476787339) (lf 1080981565829988380) (lf 11476787339) (lf 11476787339)) (node (lf 56630151028807) (lf 1130485979371716622) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056395) (lf 127550328602656) (lf 2056395) (lf 2056395)) (lf 3441023)) (node (node (lf 84023517438318590189256710) (lf 131948912263198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 122609573945487) (lf 124808529051680) (lf 122609573945487) (lf 122609573945487)) (lf 2023651) (lf 94566926204972)) (node (node (lf 87046200935750735069642768) (lf 1135033558256893998) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 122609976631495) (lf 999883789067042828) (lf 122609976631495) (lf 122609976631495)) (lf 1974497) (lf 123154228576346)) (node (node (lf 11142328842871013457934) (lf 1026933971449757774) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 107598678076773038304280612) (lf 936830091722489876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821) (lf 963864884028997660))))) (node (node (node (node (node (lf 155659) (lf 1080958476085461020) (lf 155659) (lf 155659)) (node (lf 11215841098488869093392) (lf 1135020364251758670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003074085041039229124) (lf 8560027921910960783380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)) (node (node (lf 80999653353768227677749252) (lf 125351037190172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 118211393151171) (lf 1022407284896333838) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 122059749982240) (lf 7584194661) (lf 7584194661)) (lf 113258757996549)) (node (node (lf 1677910037) (lf 1135030259721961502) (lf 1677910037) (lf 1677910037)) (node (lf 8191291231262545068174) (lf 127558583386144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1859763) (lf 1116987274514333740)) (node (node (lf 2617548835) (lf 138546921832494) (lf 2617548835) (lf 2617548835)) (node (lf 9076798002144061571222) (lf 122055186186252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3416479) (lf 126452763508826))) (node (node (node (lf 565253) (lf 8456093724) (lf 565253) (lf 565253)) (node (lf 93091568025196665124454420) (lf 9298185957018279116896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 57731273498665) (lf 82467130441750) (lf 57731273498665) (lf 57731273498665)) (lf 3440987)) (node (node (lf 81604190059559036492267526) (lf 125352782102556) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 13490512069) (lf 124804502355988) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 122058944577592) (lf 15906676909) (lf 15906676909)) (lf 113258757996572)) (node (node (lf 50031738724379) (lf 8855247897879028072492) (lf 50031738724379) (lf 50031738724379)) (node (lf 101553901350691461298487312) (lf 124807723647024) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16980549813) (lf 1026919680013271092)) (node (node (lf 8412526037914533249156) (lf 9298239976024551850036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15101272265) (lf 7305586271203111387150) (lf 15101272265) (lf 15101272265)) (lf 3162383) (lf 1135030260326170720))) (node (node (node (lf 598041) (lf 123151745237020) (lf 598041) (lf 598041)) (node (lf 94905178115550791936065562) (lf 1080990362862747750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904835899593) (lf 1044917583901851670) (lf 136904835899593) (lf 136904835899593)) (lf 3359083)) (node (node (lf 5436088337) (lf 131948911902750) (lf 5436088337) (lf 5436088337)) (node (lf 13893214411) (lf 1022435872735952918) (lf 13893214411) (lf 13893214411)) (lf 16040911055) (lf 131950321729564)) (node (node (lf 1946378261) (lf 1080958477025542188) (lf 1946378261) (lf 1946378261)) (node (lf 6107619411) (lf 1022425980218163268) (lf 6107619411) (lf 6107619411)) (lf 2039929) (lf 112159112249420)) (node (node (lf 7046897705) (lf 125352782102586) (lf 7046897705) (lf 7046897705)) (node (lf 123710025162959) (lf 891790796242812942) (lf 123710025162959) (lf 123710025162959)) (lf 3277089) (lf 131949851967493))) (node (node (node (lf 1646761) (lf 112158642372636) (lf 1646761) (lf 1646761)) (node (lf 13356277955) (lf 124803965386764) (lf 13356277955) (lf 13356277955)) (node (lf 1958125) (lf 972862187813437466) (lf 1958125) (lf 1958125)) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 1008918473160097822) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707800064226900869260) (lf 138003608715290) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974931) (lf 9060171806)) (node (node (lf 18144022421519) (lf 117653784674350) (lf 18144022421519) (lf 18144022421519)) (node (lf 134154915709076) (lf 127558584352872) (lf 134154915709076) (lf 134154915709076)) (lf 1720444884832141422) (lf 1026933973798649934)) (node (node (lf 90673421238059478307651596) (lf 9150593979034708475980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 827491) (lf 675621311992741908) (lf 827491) (lf 827491)) (lf 3227961) (lf 123151745007644)))) (node (node (node (node (lf 1138821) (lf 98959536537628) (lf 1138821) (lf 1138821)) (node (lf 3959840803) (lf 1117015860944044122) (lf 3959840803) (lf 3959840803)) (node (lf 1892455) (lf 999906879348441108) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 95117487743115) (lf 138546787336220) (lf 95117487743115) (lf 95117487743115)) (node (lf 8486466157489704943750) (lf 1022424877082640398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 122056796930084) (lf 8389501029) (lf 8389501029)) (lf 9059942428)) (node (node (lf 2214797333) (lf 1135032458745249822) (lf 2214797333) (lf 2214797333)) (node (lf 8781650092016033906830) (lf 1022424878559035428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389599349) (lf 98964972404782)) (node (node (lf 12013838499) (lf 1135006070465839156) (lf 12013838499) (lf 12013838499)) (node (lf 66526963769431) (lf 999906878811570188) (lf 66526963769431) (lf 66526963769431)) (lf 3178761) (lf 136348368306266))) (node (node (node (lf 1613957) (lf 963869282075574300) (lf 1613957) (lf 1613957)) (node (lf 134152566751380) (lf 1035951068054077536) (lf 134152566751380) (lf 134152566751380)) (node (lf 62129454227529) (lf 936831191234117654) (lf 62129454227529) (lf 62129454227529)) (lf 3244381)) (node (node (lf 927820697673220230) (lf 126452293746716) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 14027399365) (lf 1022435872601735188) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 122060286918716) (lf 7584211047) (lf 7584211047)) (lf 8926216220)) (node (node (lf 10403070090) (lf 1080958476085575724) (lf 10403070090) (lf 10403070090)) (node (lf 132505178595533) (lf 15235530800) (lf 132505178595533) (lf 132505178595533)) (lf 8523817079) (lf 1135006071204577332)) (node (node (lf 10846892702916925472774) (lf 112156226453562) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12765696388194831515674) (lf 693632411162066958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227925) (lf 1080989263820882020))) (node (node (node (lf 1253511) (lf 136347495383068) (lf 1253511) (lf 1253511)) (node (lf 68723570860085) (lf 9298276037806919712880) (lf 68723570860085) (lf 68723570860085)) (node (lf 8855486620552901755048) (lf 84666153697306) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3285391)) (node (node (lf 14026940557) (lf 98959939239966) (lf 14026940557) (lf 14026940557)) (node (lf 13893197963) (lf 137999044313114) (lf 13893197963) (lf 13893197963)) (lf 13577312605488510992464) (lf 136347495137287)) (node (node (lf 18143888187405) (lf 98962086723630) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 1044959921273897028) (lf 1728707) (lf 1728707)) (lf 13872496543863466033208) (lf 1026932874152804428)) (node (node (lf 3154485291) (lf 1135043453861691450) (lf 3154485291) (lf 3154485291)) (node (lf 123160269340878) (lf 1044913185855111182) (lf 123160269340878) (lf 123160269340878)) (lf 3457325) (lf 1135043454465704056))) (node (node (node (lf 1812045835) (lf 1035941170838618140) (lf 1812045835) (lf 1812045835)) (node (lf 11953832472922519257092) (lf 1022425976460066828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941675) (lf 1044925280483049504) (lf 1941675) (lf 1941675)) (lf 3416479)) (node (node (lf 12147925139) (lf 117653784674334) (lf 12147925139) (lf 12147925139)) (node (lf 1695823) (lf 15234105376) (lf 1695823) (lf 1695823)) (lf 679987) (lf 138546786844677)) (node (node (lf 1288046537603203086) (lf 131948912263214) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12618104419557713788998) (lf 666609714691473420) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16980582625) (lf 117656670388310)) (node (node (lf 129753983303844) (lf 8855464088253328293964) (lf 129753983303844) (lf 129753983303844)) (node (lf 1876195) (lf 7305604288900155785236) (lf 1876195) (lf 1876195)) (lf 3391803) (lf 138546786844700)))) (node (node (node (node (lf 1204363) (lf 117653515911196) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 1117024657037197402) (lf 12148170899) (lf 12148170899)) (node (lf 128108608413863) (lf 693636809745448982) (lf 128108608413863) (lf 128108608413863)) (lf 3424599)) (node (node (lf 774698310208405636) (lf 1080987063388209180) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 5973286983) (lf 138003608616974) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 91263223595046) (lf 8389500973) (lf 8389500973)) (lf 98959536390149)) (node (node (lf 5972959257) (lf 131949851967518) (lf 5972959257) (lf 5972959257)) (node (lf 62127843434569) (lf 1044959919126413348) (lf 62127843434569) (lf 62127843434569)) (lf 8389566517) (lf 9060433966)) (node (node (lf 99517413499043) (lf 1116991671688183860) (lf 99517413499043) (lf 99517413499043)) (node (lf 12691900403601495359512) (lf 666610812324053006) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293449) (lf 8926511194))) (node (node (node (lf 319495) (lf 1080962874132037660) (lf 319495) (lf 319495)) (node (lf 135251876954262) (lf 9298194966416557129828) (lf 135251876954262) (lf 135251876954262)) (node (lf 66528037642281) (lf 738672806019235862) (lf 66528037642281) (lf 66528037642281)) (lf 3375461)) (node (node (lf 1140973581) (lf 1135043453861691420) (lf 1140973581) (lf 1140973581)) (node (lf 15638077641) (lf 1130488178931875862) (lf 15638077641) (lf 15638077641)) (lf 8523735143) (lf 123154362794012)) (node (node (lf 10403070090) (lf 1026915279752085548) (lf 10403070090) (lf 10403070090)) (node (lf 132506252353741) (lf 124807857881144) (lf 132506252353741) (lf 132506252353741)) (lf 8523800663) (lf 9060433978)) (node (node (lf 3288670247) (lf 131948912263226) (lf 3288670247) (lf 3288670247)) (node (lf 8389353549) (lf 7305604285601620901902) (lf 8389353549) (lf 8389353549)) (lf 3211543) (lf 1135032459349426276))) (node (node (node (lf 1253509) (lf 963882476215304220) (lf 1253509) (lf 1253509)) (node (lf 33538661785629) (lf 1022398488668962828) (lf 33538661785629) (lf 33538661785629)) (node (lf 909421) (lf 936833390257373210) (lf 909421) (lf 909421)) (lf 3457393)) (node (node (lf 1812127763) (lf 1135006070465789982) (lf 1812127763) (lf 1812127763)) (node (lf 5436448781) (lf 1022424877887946778) (lf 5436448781) (lf 5436448781)) (lf 16175177961) (lf 138546786828295)) (node (node (lf 2214830093) (lf 123151745237038) (lf 2214830093) (lf 2214830093)) (node (lf 14564352149) (lf 1044959921408114758) (lf 14564352149) (lf 14564352149)) (lf 1040507) (lf 1117004866700378188)) (node (node (lf 3154468875) (lf 9298086866831360507980) (lf 3154468875) (lf 3154468875)) (node (lf 6510288929) (lf 1044913185855242254) (lf 6510288929) (lf 6510288929)) (lf 3522863) (lf 138547391611004))) (node (node (node (lf 11476770955) (lf 117653784674332) (lf 11476770955) (lf 11476770955)) (node (lf 15369609413) (lf 1044959917515800588) (lf 15369609413) (lf 15369609413)) (node (lf 1958059) (lf 127550328537120) (lf 1958059) (lf 1958059)) (lf 3359103)) (node (node (lf 47830836387863) (lf 123151745499166) (lf 47830836387863) (lf 47830836387863)) (node (lf 12322920480632667160590) (lf 124807723647008) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007251) (lf 9060728862)) (node (node (lf 53328528793617) (lf 1080987063388209198) (lf 53328528793617) (lf 53328528793617)) (node (lf 135804653084887) (lf 693631312187310092) (lf 135804653084887) (lf 135804653084887)) (lf 16712081633) (lf 1026938371710943318)) (node (node (lf 129753983254668) (lf 9298239989218691383372) (lf 129753983254668) (lf 129753983254668)) (node (lf 1876069) (lf 81367618813972) (lf 1876069) (lf 1876069)) (lf 3309885) (lf 94561892663324)))) (node (node (node (node (lf 7158066364012550996100) (lf 126450682675228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286629) (lf 136347898544218) (lf 33538930286629) (lf 33538930286629)) (node (lf 1908841) (lf 7674539171474529533974) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 1171471) (lf 1035953265466703900) (lf 1171471) (lf 1171471)) (node (lf 7047028805) (lf 124804502126612) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 127550328602672) (lf 16175177933) (lf 16175177933)) (lf 3892543493)) (node (node (lf 14563877013) (lf 1135001672419229740) (lf 14563877013) (lf 14563877013)) (node (lf 62128917192777) (lf 1022435873809694758) (lf 62128917192777) (lf 62128917192777)) (lf 2040053) (lf 138547525812270)) (node (node (lf 125906229469349) (lf 9298167918430513791028) (lf 125906229469349) (lf 125906229469349)) (node (lf 16711885015) (lf 675618012652552206) (lf 16711885015) (lf 16711885015)) (lf 3244301) (lf 1035951066443415557))) (node (node (node (lf 1368199) (lf 112155286781980) (lf 1368199) (lf 1368199)) (node (lf 11511308765289616048152) (lf 9298276031209849946212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136905372803303) (lf 82467399073814) (lf 136905372803303) (lf 136905372803303)) (lf 3359079)) (node (node (lf 2214731789) (lf 810742494416699422) (lf 2214731789) (lf 2214731789)) (node (lf 6107537483) (lf 124804636540950) (lf 6107537483) (lf 6107537483)) (lf 8523735087) (lf 125353386082332)) (node (node (lf 33537319477275) (lf 9298167914032467279916) (lf 33537319477275) (lf 33537319477275)) (node (lf 8265082710607389065360) (lf 127558583386168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2040055) (lf 138547525812282)) (node (node (lf 3825541157) (lf 1026943867054456890) (lf 3825541157) (lf 3825541157)) (node (lf 6510190621) (lf 78068547059726) (lf 6510190621) (lf 6510190621)) (lf 3490079) (lf 1135033558256893957))) (node (node (node (lf 1384593) (lf 1035940071326973980) (lf 1384593) (lf 1384593)) (node (lf 11658617006051033448476) (lf 124803965255692) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 909355) (lf 8560036932408750424090) (lf 909355) (lf 909355)) (lf 3375481)) (node (node (lf 14161191059) (lf 123151745237022) (lf 14161191059) (lf 14161191059)) (node (lf 114912724033677) (lf 1130517866014703642) (lf 114912724033677) (lf 114912724033677)) (lf 958563) (lf 8455946247)) (node (node (lf 4093878293) (lf 112156226453550) (lf 4093878293) (lf 4093878293)) (node (lf 118761350267028) (lf 1044959922079203408) (lf 118761350267028) (lf 118761350267028)) (lf 2072701) (lf 112159112544332)) (node (node (lf 33538393350181) (lf 1008918473160212556) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101321433) (lf 999917874062229518) (lf 15101321433) (lf 15101321433)) (lf 3309873) (lf 98959536406556))) (node (node (node (lf 13624270987) (lf 1117010363385823260) (lf 13624270987) (lf 13624270987)) (node (lf 56630687899719) (lf 1022401787338113038) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056363) (lf 114354578489376) (lf 2056363) (lf 2056363)) (lf 3473791)) (node (node (lf 10256777027746147745798) (lf 136347495645214) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 122609439694991) (lf 138002668584992) (lf 122609439694991) (lf 122609439694991)) (lf 2023635) (lf 1008900883457245228)) (node (node (lf 10625756950164884652056) (lf 1135039055815114798) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 135804653068487) (lf 76969035431948) (lf 135804653068487) (lf 135804653068487)) (lf 138555110064352) (lf 123154362794074)) (node (node (lf 11142328842320922066958) (lf 1135020364117262414) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 107598382910851810972958756) (lf 972858889278324756) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227973) (lf 94564040146972))))) (node (node (node (node (node (lf 286731) (lf 1116987273641295900) (lf 286731) (lf 286731)) (node (lf 11216124826914660876304) (lf 1117010363385856086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003074085041039229092) (lf 1044916484390191124) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408207)) (node (node (lf 81000833945388945089052676) (lf 126450683035676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127008023109831) (lf 1022408384407977998) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 122060286918688) (lf 8389533805) (lf 8389533805)) (lf 125353386082309)) (node (node (lf 2214797335) (lf 123153758814238) (lf 2214797335) (lf 2214797335)) (node (lf 8781587041621250719886) (lf 1022408385884373028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1728691) (lf 1135001673023848492)) (node (node (lf 2886000675) (lf 98962086772788) (lf 2886000675) (lf 2886000675)) (node (lf 9076770979996205891734) (lf 1044912086343483404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795) (lf 126452897726554))) (node (node (node (lf 1155205) (lf 98959939239964) (lf 1155205) (lf 1155205)) (node (lf 99517816152213) (lf 1026943868799320160) (lf 99517816152213) (lf 99517816152213)) (node (lf 66528037642343) (lf 82467398877206) (lf 66528037642343) (lf 66528037642343)) (lf 3473755)) (node (node (lf 81605370651179753903570950) (lf 1080990361923141660) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 14027399367) (lf 1022424877485293588) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 122060286918712) (lf 16980484301) (lf 16980484301)) (lf 117653515763717)) (node (node (lf 50031738740763) (lf 9297969755648862617644) (lf 50031738740763) (lf 50031738740763)) (node (lf 101553901350691461298454544) (lf 124807857881136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007269) (lf 1080962875541815348)) (node (node (lf 8412526040113556504708) (lf 1080962875072053300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16711950553) (lf 7674521152677973508110) (lf 16711950553) (lf 16711950553)) (lf 3326223) (lf 123154228822112))) (node (node (node (lf 598057) (lf 125351036928028) (lf 598057) (lf 598057)) (node (lf 11585104749883086422042) (lf 9298276032309361573990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904835899561) (lf 999907978994302998) (lf 136904835899561) (lf 136904835899561)) (lf 3391851)) (node (node (lf 5436219409) (lf 136347495284766) (lf 5436219409) (lf 5436219409)) (node (lf 13758980291) (lf 124809469149206) (lf 13758980291) (lf 13758980291)) (lf 1974385) (lf 131948911755271)) (node (node (lf 33537051025421) (lf 9298276000423524368428) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107586627) (lf 1022431477776384068) (lf 6107586627) (lf 6107586627)) (lf 66527500640313) (lf 112159246467148)) (node (node (lf 11342766245) (lf 1135033558256894010) (lf 11342766245) (lf 11342766245)) (node (lf 123160269340878) (lf 936826793187606542) (lf 123160269340878) (lf 123160269340878)) (lf 3326241) (lf 131950321844336))) (node (node (node (lf 7379454317793767374980) (lf 113255738097692) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 14161633475) (lf 124803965452300) (lf 14161633475) (lf 14161633475)) (node (lf 1941731) (lf 122056125939738) (lf 1941731) (lf 1941731)) (lf 3219847)) (node (node (lf 10182728842672787832836) (lf 1135019264605519902) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1062963875027697804) (lf 1044959918455324698) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974899) (lf 9060433950)) (node (node (lf 17044242358287) (lf 1135024762163740718) (lf 17044242358287) (lf 17044242358287)) (node (lf 1761367) (lf 5682236762817187397644) (lf 1761367) (lf 1761367)) (lf 210015244730486) (lf 1080977169327194190)) (node (node (lf 90673421238057828838834188) (lf 9298167931624653324364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 843875) (lf 7969669061156398088212) (lf 843875) (lf 843875)) (lf 3277113) (lf 125351036698652)))) (node (node (node (node (lf 1204357) (lf 3892690972) (lf 1204357) (lf 1204357)) (node (lf 3959840787) (lf 1135030259721961562) (lf 3959840787) (lf 3959840787)) (node (lf 57731273252903) (lf 8560226080294565445652) (lf 57731273252903) (lf 57731273252903)) (lf 3260753)) (node (node (lf 112709673787531) (lf 8456454172) (lf 112709673787531) (lf 112709673787531)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1044925280483147812) (lf 7315693645) (lf 7315693645)) (lf 94560953008135)) (node (node (lf 3825410069) (lf 1117019159478976542) (lf 3825410069) (lf 3825410069)) (node (lf 1712209) (lf 1022425978070679588) (lf 1712209) (lf 1712209)) (lf 8121131109) (lf 112159112134702)) (node (node (lf 1351717) (lf 98964502691892) (lf 1351717) (lf 1351717)) (node (lf 66526426882121) (lf 999917873928011788) (lf 66526426882121) (lf 66526426882121)) (lf 3211529) (lf 136348502523994))) (node (node (node (lf 1105927) (lf 98962086723612) (lf 1105927) (lf 1105927)) (node (lf 1098977826827436180) (lf 9298240000213807661152) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62129454227497) (lf 972859988789952534) (lf 62129454227497) (lf 62129454227497)) (lf 3277149)) (node (node (lf 113259362508934) (lf 1117024657037197340) (lf 113259362508934) (lf 113259362508934)) (node (lf 14564270277) (lf 124809469132820) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 999917878491414608) (lf 8523751535) (lf 8523751535)) (lf 9060433948)) (node (node (lf 10403070090) (lf 1116987273641410604) (lf 10403070090) (lf 10403070090)) (node (lf 114912858316945) (lf 127558583386160) (lf 114912858316945) (lf 114912858316945)) (lf 8121147495) (lf 98964973010996)) (node (node (lf 1035920284480454790) (lf 1135019264605519930) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6510305357) (lf 693632411698937870) (lf 6510305357) (lf 6510305357)) (lf 3277077) (lf 1080989262411497479))) (node (node (node (lf 1384583) (lf 138546787074076) (lf 1384583) (lf 1384583)) (node (lf 33539064438813) (lf 1135039055949430896) (lf 33539064438813) (lf 33539064438813)) (node (lf 9150634525732254580904) (lf 84666422132762) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375473)) (node (node (lf 1204243) (lf 963869282075574302) (lf 1204243) (lf 1204243)) (node (lf 1679437) (lf 1022407285701640218) (lf 1679437) (lf 1679437)) (lf 13577312605488510992432) (lf 136348502523932)) (node (node (lf 33537319477269) (lf 1135006070465789998) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728659) (lf 1022431477910601798) (lf 1728659) (lf 1728659)) (lf 16712016089) (lf 1026932874287022156)) (node (node (lf 3959791659) (lf 136347898544186) (lf 3959791659) (lf 3959791659)) (node (lf 14967029966) (lf 999889286759481358) (lf 14967029966) (lf 14967029966)) (lf 3522861) (lf 1135043454599921784))) (node (node (node (lf 1812062219) (lf 1080977167783411740) (lf 1812062219) (lf 1812062219)) (node (lf 13758931139) (lf 1022431474018287628) (lf 13758931139) (lf 13758931139)) (node (lf 1958115) (lf 122056931065888) (lf 1958115) (lf 1958115)) (lf 3441021)) (node (node (lf 12147957909) (lf 1026938369496236062) (lf 12147957909) (lf 12147957909)) (node (lf 44535523139655) (lf 15234170912) (lf 44535523139655) (lf 44535523139655)) (lf 111830139851395718072385586) (lf 138546786844679)) (node (node (lf 18144022470681) (lf 136347495645230) (lf 18144022470681) (lf 18144022470681)) (node (lf 12618104419557713788950) (lf 693631310576697356) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072825) (lf 117656804606038)) (node (node (lf 1062944631225090188) (lf 9150611993433217990732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1892579) (lf 7674539170375017906196) (lf 1892579) (lf 1892579)) (lf 3473723) (lf 8455962652)))) (node (node (node (node (lf 1335435) (lf 6040174620) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1135039055815114842) (lf 1466531) (lf 1466531)) (node (lf 9076870068535266394310) (lf 693636810013884438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490135)) (node (node (lf 918813498284261508) (lf 1117015860944044060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 1044926379994775590) (lf 7315497005) (lf 7315497005)) (lf 98964972404764)) (node (node (lf 5973155865) (lf 1135043453861691422) (lf 5973155865) (lf 5973155865)) (node (lf 62128917192783) (lf 124805710217254) (lf 62128917192783) (lf 62128917192783)) (lf 7852564533) (lf 123154362794030)) (node (node (lf 125905692565667) (lf 1135006070466101300) (lf 125905692565667) (lf 125905692565667)) (node (lf 12691900407449987383320) (lf 666610814203101198) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326217) (lf 9060728922))) (node (node (node (lf 581639) (lf 1116991671687872540) (lf 581639) (lf 581639)) (node (lf 1405154423310975000) (lf 1035953267077333092) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 108807751488355205487591464) (lf 738672806287671318) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391845)) (node (node (lf 2214731791) (lf 136347898544156) (lf 2214731791) (lf 2214731791)) (node (lf 15638143177) (lf 124804636344342) (lf 15638143177) (lf 15638143177)) (lf 7449927759) (lf 125351036682245)) (node (node (lf 10403070090) (lf 1116987273641672748) (lf 10403070090) (lf 10403070090)) (node (lf 123709085556881) (lf 124808529051704) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679) (lf 125353251864634)) (node (node (lf 3825541159) (lf 136347495645242) (lf 3825541159) (lf 3825541159)) (node (lf 6107537437) (lf 7674539167076483022862) (lf 6107537437) (lf 6107537437)) (lf 3227927) (lf 1135032459483644004))) (node (node (node (lf 1384581) (lf 112156226453532) (lf 1384581) (lf 1384581)) (node (lf 68723570810925) (lf 1022399588180606988) (lf 68723570810925) (lf 68723570810925)) (node (lf 893003) (lf 972862187813208090) (lf 893003) (lf 893003)) (lf 3482023)) (node (node (lf 10134659219) (lf 98964502642718) (lf 10134659219) (lf 10134659219)) (node (lf 5167947789) (lf 1022425977399590938) (lf 5167947789) (lf 5167947789)) (lf 16175145169) (lf 138547525812252)) (node (node (lf 4093911069) (lf 125351036928046) (lf 4093911069) (lf 4093911069)) (node (lf 14564237461) (lf 1022435876628267088) (lf 14564237461) (lf 14564237461)) (lf 1007707) (lf 1117004866834595916)) (node (node (lf 11611234467) (lf 963882476483821644) (lf 11611234467) (lf 11611234467)) (node (lf 6510223393) (lf 936826793187835918) (lf 6510223393) (lf 6510223393)) (lf 3211569) (lf 138546921832455))) (node (node (node (lf 13624254603) (lf 1008923970718318620) (lf 13624254603) (lf 13624254603)) (node (lf 8412634141899923931268) (lf 1022398488803180558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 118753161838624) (lf 1859787) (lf 1859787)) (lf 3383707)) (node (node (lf 47830836371475) (lf 125351037190174) (lf 47830836371475) (lf 47830836371475)) (node (lf 122609573945543) (lf 124807857881120) (lf 122609573945543) (lf 122609573945543)) (lf 2007219) (lf 810742499852582956)) (node (node (lf 53328528777241) (lf 1135032458745249838) (lf 53328528777241) (lf 53328528777241)) (node (lf 122610110881943) (lf 693631312455745548) (lf 122610110881943) (lf 122610110881943)) (lf 2040049) (lf 1135024762768031830)) (node (node (lf 26941189316623) (lf 9298276018015710412876) (lf 26941189316623) (lf 26941189316623)) (node (lf 57731139018789) (lf 81367887249428) (lf 57731139018789) (lf 57731139018789)) (lf 3350935) (lf 918828887084204060)))) (node (node (node (node (lf 106501) (lf 131948911902748) (lf 106501) (lf 106501)) (node (lf 33538930286613) (lf 138546921832538) (lf 33538930286613) (lf 33538930286613)) (node (lf 62129454243941) (lf 999883789738131478) (lf 62129454243941) (lf 62129454243941)) (lf 3293529)) (node (node (lf 25840603766799) (lf 1080989262411497500) (lf 25840603766799) (lf 25840603766799)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 16175177901) (lf 122058944577584) (lf 16175177901) (lf 16175177901)) (lf 3892543495)) (node (node (lf 1269787) (lf 94566456082476) (lf 1269787) (lf 1269787)) (node (lf 101553901350691461298487368) (lf 1044959919260631078) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16712114357) (lf 8926511150)) (node (node (lf 125906229502117) (lf 1008905281033994292) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564384921) (lf 675618013189423118) (lf 14564384921) (lf 14564384921)) (lf 3260685) (lf 1035951068523839584))) (node (node (node (lf 1630343) (lf 113254932627484) (lf 1630343) (lf 1630343)) (node (lf 11585104750433446281258) (lf 1117018060370149476) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 132506789404873) (lf 972859988790149142) (lf 132506789404873) (lf 132506789404873)) (lf 3424615)) (node (node (lf 3288473613) (lf 1008900880973791262) (lf 3288473613) (lf 3288473613)) (node (lf 6107553867) (lf 1022424877619511318) (lf 6107553867) (lf 6107553867)) (lf 7449731119) (lf 126450682527749)) (node (node (lf 2214830107) (lf 9298185928430976794668) (lf 2214830107) (lf 2214830107)) (node (lf 8855446076609906966672) (lf 124807857881148) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577781975) (lf 8926511162)) (node (node (lf 7046766629) (lf 1035951066443415610) (lf 7046766629) (lf 7046766629)) (node (lf 8389402653) (lf 78069083930638) (lf 8389402653) (lf 8389402653)) (lf 3178785) (lf 1135033558995271782))) (node (node (node (lf 1646737) (lf 1080976068271767580) (lf 1646737) (lf 1646737)) (node (lf 4765294659) (lf 137998104789004) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 1044919782925008922) (lf 811051) (lf 811051)) (lf 3408249)) (node (node (lf 10403111059) (lf 131948912001054) (lf 10403111059) (lf 10403111059)) (node (lf 130306155323533) (lf 1022435873004388378) (lf 130306155323533) (lf 130306155323533)) (lf 958547) (lf 9060728860)) (node (node (lf 4093878285) (lf 1135019264605519918) (lf 4093878285) (lf 4093878285)) (node (lf 134154915823764) (lf 124809469689944) (lf 134154915823764) (lf 134154915823764)) (lf 14020088513050675347516) (lf 963883579015348302)) (node (node (lf 26941055082509) (lf 1117004865827717196) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101321425) (lf 5682272796012252938260) (lf 15101321425) (lf 15101321425)) (lf 3424565) (lf 112155286552604))) (node (node (node (lf 7453250302387237781643) (lf 1135024762163740700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56630687948871) (lf 1130488178395004942) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 118753161871392) (lf 1663147) (lf 1663147)) (lf 3506559)) (node (node (lf 10256777031044749778950) (lf 138546787336222) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 122609439662223) (lf 124809065988128) (lf 122609439662223) (lf 122609439662223)) (lf 2056419) (lf 1026915281966759980)) (node (node (lf 10625756950164884652048) (lf 131949851967534) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 122609976533143) (lf 76969572302860) (lf 122609976533143) (lf 122609976533143)) (lf 3162371) (lf 125353251864666)) (node (node (lf 62125695688749) (lf 113258154115150) (lf 62125695688749) (lf 62125695688749)) (node (lf 107598678058756990325784612) (lf 122055723057172) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260741) (lf 1008900880973791260))))))
set_option maxRecDepth 524288 in
private def p19239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d2325c559196d19261f38d2e8c87127c0fa463d8ab2345a31bc4b319d5090e2ac824287f30f941fc40e580420392208c3e70821064e011819284db00941364089803e0222042c01f0109021e00f80868117007c04540fd806603f207dc03301f503fe01980fe81f300cc07c40e9804203a2052c031014902a601880a8814f00c405341ad806a06b2075c02101d5039e01080e6850700dc1414281806e0a022b3c5550acd104e1f384128c6719b431b460f8cee18f22ffc64d0bfd167e326859e8bb719342ed45fd8c9a183a005c65b001517e632d85fc8b97196c2e545ad8cb616b22e7c5f90b9d185e31986168b7b18cc2de46398cae1922318c6570ca9188633186608bbf198c2ef46018cc618e22fbc5f70c01184e2fb86208c0b17dc30945f58bee18122eec6310c85172631885f48b2f18c42ee45958c6217222c0c6670b0115fe332857e88c7192c23140498b2e01222c7c595009116362c780488b071634024400b8b06002a2c0c581001517ce2f985f90d02158a6a3c127048213b42aa824308c2139c22e85630c4719e43368623075934162aa8d04847f156411f42478ab2091a120c559048109162ac8244875b155c1d643fb87ca0fea1ffc3e507fd0ff61f283fc88030f942004d398a3e08ba614c32d185133f624e8d388897156c2254ce1807e338266ec4bb19e933560e38cdc996700a466a41af807a06ba145c03f05150a3601f828c851300fc14441a38056068a04cc0270131025e013809684d30fc413440f1805203c2058c0390161106e1f7841a820300ec08040af807202ba055c039015502b601c80ac8137009c04d440787da101a204c3ed081110661f78418882f0fbc20b41a1805606820d4c02b0351069601581a4834f00ac0d34277805a09da2a9c5531965102e1f6840a98a300f467e457f8afe002a099c293026501f6055807b00fa12021a9c35106a6007232cc4b5082515ae248819103c50b3625c85330ad5006600c82cd0cb130a626182c506112fe65fd8b9505e22fe25e1cbc31852059c6284d458022004c097463b8be617e431d4d43805200b41b14d41996218d269fc4bd0bd7154c2f54d3b805200b469d4d3d8a2612342afc5530abd173632b85cc9a770e9c1ae4d39804e00b419a82ea99d305045654cb783a632da2f5c55f19d217aa304c6570c1134de69a8b810282313a69ac139029a2dda117c029005608ba31dc6811a01178631d86570bc106ce0d98b1e9a5334a40244d33809234a40454d318cae18ea2d2c0310cca16940534d2f896a104255cc3270302183c32685c48b23196c2c8804882670c9c0998048956b08c411a4a7f8c72198c3374a7b956a2a5453f837f02c229ea55ac16502c62ad41bf8ae495072c0c5668a8306fe059c55c4d2d8c3216ce33285b29a570bc41b5875e9a4705ec2dbcd230b6d16ae33385aa9a5334842c7459b8b86060a06ec0dd0b351966145830c89df198c32c84ee8c37196c30d4d278b7e349633285a49a47196c2e14d218cce166a68fc03b007a08d23c0c7810efe019a68ec7990f36019a2c9c0490b261872099c1330b21346e14f811507b20e5c1948d198c3604ce32d860c826304cc00a81309a2f073c128824299df042408b836e86cb090c67783ac86bb0d7427a836499df17cc2fc862a8c2b198c30a464588c6133467786448c8f12bc29a86468ceb17e42f946418cae19022f5c6750bd615962aa856509ce08fa68accc70cd1344e13f84109a230cb41834d0f858a0b82686c2b100cd342e2e28d098b2601224cdc5c30bcb196c2f249958396114230fc61f0bd318c42f446498c92118a335c99b132916162c2866a9a0f0c4c26849a984ea0b824cdc99b0ae626a22b4c5550ad1341625d8568933726544cd83b3106d0e261a6834f00390e0e1c484fd0705340e16682cb003934062aa8533096a159267fc3ef098a0a1c29f841a99fb0fbc1f981ae8c8f191c2b1462988c619a433b86448b0f161c3144cfb8cda188a163c2c9058e007219fc33f0c4533e631f867a99ef0fc41f9801c99eb14d42b14cf38cd619b43284cf19962193a2e8c48b19d6133c2e88cef8cee193a676c4af0ac5175667486748b1316242ea463f8cc618fa675c1cd03fe07e24d4c9a9077220da2b1c5550ac533a633b86688ba7195c2e94ce78aaa074c0fe856b0ba6195c33e4ce58a7a1542671c23b0092179c2c9c64d0b2533861328288846300ac0e3818b034908a611484f70461037633385c081b7037406d850899bf00a4108821901e10dc61b883750a1133760c581a299b714ac1164cd9838e07b266bc2a5054e0b8266ac0d901e1334e0e0823699a30a9c17b8340999f00fc1558066999b025404b84ab03d9025601380948c07199430143318662019a665c0a302d533262aa8cc5197a15aa663c6770bd50cfe2c2867886770cec02f833e996b0f9428b8491196910161f68404998b1554090824f039e090a661c127048d33060cd8066997f067c65cc3ed04ea102a659c515092a095c2af45ed8aaa32fa2c5c5551972162c3348cb30bda161433c8cbf8ace15a426d84550abd32ce12084e1196532f633c8cbb8cda17b265cc5550bd619d412084e70acd32de105823e8ac3156c2b04cb583221002659c24308b2157a323c4630cf219b43234cb18cee19d2225c5230ac1112622480650895) (ReplayFast.packedGroup 6 0x6e45834e21804a008c5864e1f85420a745a34e1d9446225a70dc85d0842216a70cc0110096025a70bc8a715cd385601a8031150d384e7098b2f036a2c7a709c1c303722c5a34dc2a90d3536f60fb8a9695c704fc5714d2d890a36f2453c3ed07de229a454cd2d0725229e45488a7113b109c215889c9c2332cc0268df29bdf04646f74a298b7e16cc07c4a2387da0fbc4498421112128865118a21085628a2511c421084e288a707c015012d38361fb8af49c17041c07d4e09806e00cc560438589f6140c1f783f1070e0e1417b82889c0f0adc22748a787da0fbc4538421113d38161eb83d516ad380e1f683f3039606922eec5dd0b1d1a6e1f783f106e60a2a34bc6970d36019a700c6910d26019a68fc4fb0a0a347a6f9c0291be537fe58a8ab104422cf2454c3ed07de228645088af083e22a26fec2ad019a0b741a142418cf232ec120464b87da0fbc028804f089918ee31d864a9bf705440aa8a549bd337ec52e813f02a229646f48a549bf705540a4815b159637a454e4df99126107c44a4df5827e37d26a5cd4b04090c36153830c9bef2bbc5748221153937d6573815102aa2ac453a8df381b237c60398cf69abf0fb41f7806300c21132294c5291abd164e2c983929bdb163c2f48cd2894b08c46f684a5080937be06b80f08bff17fc30e4ded831606826ccc3451b3137ae20581cb080937a608e8cb29b93143c6e44de7868a0eb26f2c48d0842246a6bcc34b1af135466a885629bc715c4411453787ce14da6f0c3b11031377e1d888229bbb0a1c29f83808b3716442cd4ddb885615226eac21d07f5374e29085609b7f19ec31085489973149c65c465f8cbe0fea2ebc5731045021605f8205010a34842eb49698c9e15b66588dd08a17362c2b144459b7e2064222881b0a26143c411856d104111166df88190a161a4434989691022128c6e988230a1a1454410880d074e09d41ad840b06ba0d3c0cc844492d325a46ea4dd9895e122418d84cc9baf073c11f4dbf9b7e37564118dd38ade208428688230a1e206c250850b0ac137462578dc58a5a158a6dec4af0a5a10ac65fcdbd0ac525a61da881692bb0cac6874957895632fa38ac7151a7a094c4a8c3b912a5246e33e8d3107f6063c11547158e2a096c12c82531296255c48d852b033e129420582750782254238acdbf090e157c1dc83c10e2925366e2867c8e2b142c2868515129a25ac4ae82750946102c015819912d21c544b783a706b60d741a7844581de0b1c2224dcf8c6619426cdcd9b0cf5373621583fb0cbe152a6e5c34b0755372621583f88cbf18cc32f4447883a3392222c4a305c20ba420280cd088e11140334dc783ea07c40ca81d90039371631884ce9b871454126855e9b8333c42b14dbf877e0ec440b4d5f894a357a6deccf1099936ee03882eb819202aa171c2eb08d60b8a072c0e5046e36e62f485b09b6f0314306832105da02b26dac14d01cd36ce069813901cd0c2e12f826c860b0c141854db180b60eaa6d7c2d9068511ce232847305cd36b6032805d0681169603785a49b570a5c2c8452588d611fc0f642df8a4a158216cc2d905be12022cac3e10685064e1f083aa808f0344073404584221422021c40308a500260228043008e064c2ca85b10b4203940028084800f01140218007001202146bf80e68283034c0a080e69b5301cc04b4219843200726d3c4d70681369603580a8815b01c406480ac8acb32c466385649b47141427d82349b43158c6cfccbd047d36761da83b910b134360168d0c9b3718842a54d998a620e341b64d9794fe0fe26cac4e7047d31c605c80b718e1364e03780a6864b031405d8bbc863f0c7c02183249b23150420d4d8f853e2d726c6c5331a0233e43244583854a160a6c5c6210cf53626016802705c9361e039812e9b0b01e40974d838192026a6c0c4bd0ac535fe2cf85ae9afb14b42b34d7b81be04026bcc52b0a1135c631585870cea19fc6b84d77898a14fc14384169aeb064428b83fa88c311841234d739976195a6b8c5690ace117427382469adf084466d4d6d849a192a6b5c4bd0ad135a629784ee9acf074c32b4d03842208aa17ac2bf097e0bd22c4cd030901118e2c484629a5f14a46974d6584a622ca661c32b058a13146614d638a5210126b0c071003925e625e89789abf067c2034d5d883a106265fc527197d07ee05184bf03f5342e68581789317262c4d2824b1391262e12c82531315356e1a5835e9ab309bc1ad4d57841609126aac19503d9330e1438302887710ec6614d53871615226a8c5d50abd353e2af8d15048135361a5835a8bef09b42fb80488c1f1524307865c9a97165c2c74d498be6351a69ac20b048102c603c80b09987128c6614d3381b603c2697c19f045519560e281b70ca9346e13a834b0732149c1ad4d1786560b144d4c4a31351344e03c80ac99d70cac162830299cf082c1234ccd8946149c661c275080932de06580ae950707046714a7b8b1e165c1034677871a1522336c1d3048d199e30a836c860b11cc182458384ca0a2a07bc4210a9103d607a80f70afe160a099c0370265199600f8d3286cb15641b246478aaa191a03ec03900f9006600880188cc729ec54145d183fe1742330c0271999196e0628d1a8a6f14dc6894659897a339a32bc559198519561f38658859b1554166464d829e)) (q (ReplayFast.packedGroup 6 0x26ca203c527080d3b5e1d988489dab362c67a4ed3858a0cb41704ed1802a016c0784ecf84d6038c1b14ecd81a238ba10cc505043137761e28ddc84d333f413442e5893a0b926bac4911ae937962898de49237143c48d4ecb80ba114a21cc43919990c0e19683029d93122c20e8ec29d8f129c16f4ec589423a52761c4b1062e1332760c42b11493afe488842712253af60e9823e9a0f1224683462589620c5c3124ebb883a0cda132c26504ed118665d8cfb08c1354e25784cc9a5b149c6668275083a354c1ad458989861622492cdd10cf6188469683d31bb509c6295835b06be09c449243a586be0d8c1d2827688c311841d64eb98ab212f40e986389d6f048447d4eb58a6e376c135838b06b5376e2878dda850b143c142492581de019a340c50f091e0fea2c3c587124a092c40245878492093c41a43659a8e32f41b2445b8cea1a042f88587068a158c22d83ac9bbb0d2c1cc8ddc9d67092c4a74eb1849e208a661c3c519853a462a484cd07163a4217ac0a305e93aa622a8d509b13049447a4285885639c2134c49d005a009c1728d8882ff0a14134417d9d523742020c17d008205fa19fc33f19e93abe2578cf49d5b335411a45e1832235d42f082249b4312f40e98da08483048412085629d57331c31a4ea98cf232ec6eb4e8b857e3a2a333c6670cf53a9e23a81f09d4b12f4728440589321012751c4951ca13a8625d85629d3f127c0f84d3f84a2073c24a8d3e9cd7082c22a8e6b1b8537b60e08dec9d3b121431c421989e60fb466a822a842f085c10c4e9b89860cb426c4e93865a3a4c74b4e99838e06ba614c32d1851362602c802d004e014c5b48d889d2f1274196849685cb0cb416282e482b305645b74e95805a00ac2054d6987ce35a2749ce39060d3a4618783e28a3f14f428f85509d1f146c0d04d299a523922746c539082d3a2e25f86388317062c0d74d279a4e05ea2e8c1ab0ba13a2625884ce9b9f147c6814d5d896213ba315c0c501f51896242842b099913be18984cc88ff373c26641f98ba618c40fc84cf0356357222fc5590c4a18ac277867508be091a0f9c46b08fe07ca73fc2c51cfd3a1e015802703d53a16090812711193a0e1958497858a0b9a0f2c083092e0792740c2bf0759341e2588d069cff0cac1844e7d949a28e42108a42948f10ac5234dcd890a373273dc26b0a6d39e625984ce9cef14e420c4e75809218141904e73883e292a51bc427146d06862058deb034130a6162849d185238e41734d5583ae3552738cd310c620fec0ee84ce9cdf10742674337891a144c1fd4331866e0cc2736c485085634c4318853705a61332231c2bf08c607ea6cdcd9b1ba1253625784851ba210ac4a64e6b9aa2395e334845d1cd50d9609385690ace117422d84e506c919ce25e80a31cae158a00dc017003604ba2b5c257039a07fc2a9856b0b9f173c3394e3f9b8634546b64dd7841609246eb40f5806603d2000c10d000136be0838e3e8c3f045c30f45ff819a36ba14dc29b0bfd399e0de8e329c7b0a4471e4e2388ce388a072c10f01c939861518e6681f7035407d4e518a5a39422e8c4b30ba1002615180089c9f043c73041f5817607d2053c0bb014d2c260138b089b6b04346da4d9d87623672201c1cb0805372617d8cb685930b247274ccf8232333a021c1cb008514de2428dc8896f12dc29b4da5816a3692638c0bb18e10c9606383248cab14cc32a443b8a3610ea324c5330c9138e60388e389cbf129c2254ce1854a338266ac02b19a9085610a8e5e9cd7331c11f445588aa11646d04d2f842234ba734c5270811100e15884029ac706846b181a29a27032c17d8d129ccf0714732c1170b21398e24f84d88013045c2a38396800700942fc8591000609b2003c0070011398611080ea81bb03740c140a582c60292047c08f0039397e109801c867b0bec065833c8bff17fc1364db180be36c26e9c4a11ba5397634085689c9b39341704e5b8a860e1a72cc2511089395e0b585bd0cfd395603980949ca7121c6e14e518a1a3542727c09103b201fa726c4ab012a0b8a725c4c1082d011e08280469c9301ac7244cb9894632e2724c0b5010d391e154806683eb01bc05341eb83d611b40fa44038806113a2ffc5ff0725348e036808685030a4c14040fb820e058469180fa9c8b17040c14e4380e2032404b4ccf81ae040237ac1cb199d1bce37a86f300cd36ae01b8daa801b003400880669c83043c10f8cd31b7336e40754e3f806605846854e3d806e097c2fb4db3821a36ca03bc07500ee120271dc3771c75000601081830b82170c2d585910002039a30fc3970c3e08f2053c2f1014d38be0108e2e9c77046c6bd4e39819202522cac2b30b29010e15880429c6f046c1bb81009c6b163c719c5e9046d0d861a5839d0a3a0d825b4c341067a1274174464d804a0a6c68440a580de029209ec64d16d204f45b64e299c52054c09e8a589c630dac5644df980f233da6f8cdf911212c2670c8df0954b2a945848b3104462a8a70fc4cb15f527ce20f89f2960f387c5a6829916b906ce58381b3162938be68485af01cd38b610d821f1bde2ac2514ca2902f138ae254844a9c532b4409d8a689c4711e428283ed07e613cc0f881ed1be6388a713c4a91c4b13cc2b04e23845a0692552ce23154a087454f4e23843e08845854b07837e) (ReplayFast.packedGroup 6 0x38fa10cc42302ea131c27d850507da0fcc10c81a5034e08c470181b103b608d459e8b2f16862c1444b81130bb2179471682368433108c2f3850509e608b410c80d7167a2cbc0e08b4304362c14061815713360f543078b628bcf13cc2f3850307de100c0e58d9f056e0d6a4cfc4fb09e6135c2a848978382030c103442382ea15dc211437985ba09da145c3ef07e20de41454423912e108c1f681750af6289c1df88a4912f108c0ba857b112e10841f78a2d07da267a44bc3ed07de225c4cfc3bf1df1023667b846707e2371c0468cc084330fb46d182190461179e2bb8174884705d41f68a4107de292c210857714a110667068ae882eb0fb41f7842302ea10642f3856f1ce6290220cc3ed07e6106410d899f167a269c71381a7162a08745a149a782ea27440ba899f08322d0c12588b8933f106410d89cb1c0637bc552491584922c2a20cc915133e141420c89cb07de0fb42248d1f02ea108c23c846707e613cc116822b01ae2f940e58cf70af2389c0f88e23089a024451989d1123222e415a89f902e6048418d8c54933f0fbc1f6844902ea15bc4d5491582ea14142798413135608b41158915033605d423c87d51a3e13ec282846707de0fcc59781f1035e261411a8dbd01ae01c467b491582ea108c4a48b2f03fe2612209c4671c490c765208191129105d64d38413138e272c0ba85790a9e0c746f78a4512890c7659c850509e608b45568e03133e08845894175938e104c2a78423146e271c20e84130a8a269c24383ef16722bfc08983bf115a1b7436c87ef095a05d448a84cd099e0c745414a3787da229451b85790825271e2118413138e2c8c2bc83ed146e108c20989c7164615e41f7841f077e28b2591c3ed07de22b420f88a4938f15e44e38a3191360ec444749c7960a055c5a144139a3e108c1f683ef0892179c209850309e62c146a18df48827157421185e70afa0f444d383ef07da11245b18b3d116e22b445284ad1462104c1f08efd036e2c145ae80c51335269e1c5850309e6269c4e38ce5139637bc1af49c7934e0e2c4e3850307da0fbc279844906be37bc6d18ac918a201740308cb301e22b9c00a80ab152e059c524c7ef14770ee448049a7934e0e2c51d8a459a3e13cc6728d5f0f8a34340e58dce9477269c2ae838b138e15f41e883ef07da112459e821b1a3e00b42118b05090e0fb41f78df5115a22942568915099a133c06281c11335086623c846707de0fcc6d1821919b206ba51bc3bf144d28c61f683ef0a8a11245a149cb8f92368a4e3c42309e6107467285e6934f0e2c4a2c50309e60d6a48ac6530c02140c2798513138e0fe23e4c1c918a11f161f683ef00be017422645e787de179c215841f1491179e1f683ef146e28fa2f0cb051c3e2bb22edc2af06bd00160028db48847272c2f083ed14761f143e483ef148a176c5988af116462d0c0e28113018610842118ce28bb7176c4d38249049a25147138a4e8bb70fb451d83ef148a176c21088af0ade35922edc21b160a2cf459781130382030c66985e70bb6081c12788b28bc30fbc1f68449147611e44e585e11c4e293c246841d08ce25fc48a81d303da063c19b8d31146222ca6fcc0df1bf1183e71b8b64882714bc28784210c1e104a2f0c41d07da28ec1f9894517ca12446e789a70a2e2a94105824901c617826b2cd65149d36f66de8b1e9dfb09344284efb856a367a77cc8b7114a10844564ef7915a22dc21388b28da71b4c12a872a9d1b095c12d86968f4f0ec43d34d11898600fc01c82c51a2103de29780f69b8b12ec6e2443d887a3a3277ac2591dd51bd601586f49de7032c62a46498c922122778c4ab12b90b0616083ac9c8f025c04d849f00ed293601f8e46942b0b14137817e895312a42b048af942a29341d988ae949b29342724eef84a2073c776c4bd0bd5116e29a845a949b22bc776857314993bb61dc8a149dc70484740c2530b1511861a2845b08c2091c33c845d0ac528361a28e8089cb13945064a3184a617bc3388ee313cb13842af44e593ca13945184d57849604946ab4d0783fe341a74ec3e51d3918a61f2848d0c5234f2121c1d30485367e1f783ed089d17ae2f58eed09c2367a776c56309b617aa775c4870abd2f960e581a2972f2f940b28b96912f225c1dc8a0c9dd314d46a84e5780e600724f2c3b9112d139672f89e5076e225a22ac4ed09ca17cc336441b88aa3aa472b855e883314ac11742ab88360aac20c4303858a0c0a313c5590c4d3b9e21084b69dbb0d1409383ac8c7b094431e8d151a79189e09382bf1dba17bc3138d6709da0eb2665c127057e332c2dd8cfb19760eb4276866c8cef14c433b44ef896213ba772c0c71ce93b8e09082449c6715ec45949b39366133a661c4210c912ae655c823689df10ac2774ab9886206f419b45b99c6616e24bdc115018a2ae24b3c96312ce330c4bd499b8226060c4cd82368a4b149425582e09dc314b46e88d8b1bb53b7e29a887c8bab17542b44d958ad2159c22e8d949dbb074c745445f88be0eb276dc67d1ad5353e12981211aa2139c6a7490f883e243a76cc4af0ad13b5e20f84b685570aac0e584529bdb14b46cd49b3818e37b22eec427083e28f221bc5dd086d0aa6154828a909321244d94cbf895e32fa4e3c26b06b526fe1ce83c69093212476b89be909321242b989c70772))) (q (q (ReplayFast.packedGroup 6 0x22c2ce85ad01d6086c7018df6884b0fb41f981db17ca108a191c2f919c102d632a84e480d702dc4f380b500d502160fb808482832d741788b54816b0fbc1768ce107da0fc457b82f115f62c04156837904ee29741678e490b3a16b40a0835715fe297405a801f00620c8c58287c915da2bac0da80a915dd050628184f3153a0d7c0238ab71c762b2c0a080a7821e2bba035c0b700d62bdc05383ed07e20a9413b82cf07de338401f809d08de11dc28184f315f60c2434d8aff053e10941af8df307a61694565442588ee119c17340a795ee0fbc67082f7160101ae4f380b7014e01aa209c1051d9902a614a8e6480d70fb41f88afb055a0de413b8a5d059e007c03580b5010e16742cc8d250152104c3e48aeb03ee2bb2209c031160a0a5c1918aff06ae2a74577810f038a1642191c0311cc22bba053c2790526279c05b80a706450c9e28183ed07e213cc2ed8276864711dc237809d061e0c1c05d803107da0fbc1f88acb064e29ac55b886b10da1a946f98a83153a033c0828a25055e09dc16780471c5e16bc0d884250bfa2c1419184c708990c9e05d830f08ee0fb423383f105ce297413b806b05aa021c15785a315fe18141e98320814f11dc13c846f013a0c3c18380a7064e0ec4433432788ee09e4237809d061e0c1c2098870814f11dc037827908de02741878307052602ec1f683ef07e22a3416782d504ee017c1588a7d014e169c302832710ce0ed4435886d10e2107c713809b14e92a9e1da8866951b11dc13c846f013a0c3c183829301760c843058d2503ea29f641f812710cd279e4f389d59596052c57845a581760274237847707de33842c182ed06120c841bf860b134e16924e9ca7d13aa0ee44e94a7d876e0f044fe437987da0fc4156837894d700ec06f8a8294430fb41f882ad04ee0b7451049e793ce2a74522c15d15e128ae2a78448944b140c279835e9443056c52e49e7816e0d5c5108a251be6279a512cafb15fe02742378477007600fc3c38ab7060e34ac57b4a2187da0fc4156827705ba279e52e815f15e102de05b894507ba2d2a4f0c36b01f51e1e27d8503007600fc1c347338f0e1e841d887be84f700e46b04175823a0acc1d540b787da0fbc0ba8545016e11245a6827b0cab0fb41f78a2084f705d42a280b707de0fb42248b4d04f6229a05bc655016e15c423b8467051a135c170465582ea02dc1f683ef169a15c432a8a230762228c21088aa8cab0fb41f783b3077228ac2108a24851b367414686548deb0fb41f78e1a8d570f5c0aa8858851b0ecc1db89e682eb05d42bb828c8cab367444c83af10c50a362728175016e15c414683b111690a36272827b876602da0bac0b707da0fbc0ba84e508922d341d988a682eb0a340ba856f0caa09ec57a4655816e0fb41f78b4d1be20ec445188ab083e22c213dc3ef0a9e2d24599811704f62d1c14f80c507b21acc358859b1126195467c8d00851b0a345a6856f016e0fb41f783b3077228ac512841f145d0a366af87c50c96153c5a48b33022e09ec5a3829f164a2d1c05b8b4b07de0fc40e080c70d562a3437a8ce3006e00cc5a2828d157d1bd65228aa70052007c7108a6b1c0601c40768cf68d572d1c06381c1148a2a9c2378477013a00c4671801f1c4229ac37a8df3168a0c1c56a82f1024a1cca13dc1170f8a2d2c1f683ef056a334453e8341089a2d1459282fb039600dc14a8a8d1c4202e467140b7948a2a9c05b888304f6389c57a813f02aa2b544998a6a84f702dc3be8883148a2a9c23b8467141e0f044ee827b05d102de23b8467155a02dc04082e904fa16de44683bb10ad09f61de83bf13c102de5228aa7155a29ac05b83bf0f2209ee6f98ad5027e2bd205bcb4b09e6140c556835b0d362d1457a84f30a060d6c2338477111a0eec42b82e105661abc5228aa70052047453580cd00ce06c46f98ad507de221c35583f307e202dc048801d019e035c55f8161020e2c940618daf02f209f42db40b7836229ac5228aa70d5e37cc56a83ef110e1aac01b8e39151a02dc0b18b33022605e468585bf04f61692556ca45154e119c7138af5161629ac4998ad5027e2ab2585caf508ce389c0aa8aad85be1ff41f6888507e620bc0d3819116192a962b8888c934300e44d045b78b6e382a541c3f307e2009c72b4a7d83822c92525c1c31b5529160718a378a0613cc1b1428d85fe0dfc1464a33806a06e42c64a2d816e030c5444a2783923bea4e5c421083e22ba4d3c9a702c2058c53c49c7899e33cc77549c587da0fbc2bc857b0891269e55b81671501268601483f307e201e406c801c929325044d5898f04a620ea4a0c94104b2092c4e849419dfa22e2499cdf30096395210cc2191015235e46b8b4e8c7b18f457b492985da338248fc91f05460a845ab491f9b1e2d8a48ac297052a2d8a46bcb5d081e2c6a31ecaeb081e2c12307c4191609179e10c89491016094c49942198432274412d88508433094412788b882eb05d42b88218845b003404a414d845a053409d8a9a83bb2bb40ee8af08847297457681df15d10c760fb8aea84632acc53e8165159508b66748a9c843311e427982190a0a08ac1f6846703da08b411889ab1342263c46b863d024220ea118c3ed0462274418e891484630fb42a982570cd22c2c66381911bae2712116c941129224a448f8933091a) (ReplayFast.packedGroup 6 0x11dc1738e051a12163430e8d21072e07d41908e290a8a03147028a23114e0f8c263813305da0f3a190ca6d02aa0b5437a41f593420c8453681f5151d0c861b3836b1af6295c53c81f582aa0f1a0e5c0b707da0fc4233803508ee0b9c13b82a505620a3c19380091c0a2d5c5378b5d169e045400f80bd006e07d40e5859283eb071459b41cb86ce0dac6678ac2806b002405b8379006a06ce06280c3165100d628184f3006a0d7a030c151155500d601a80b706f20024237847700c226845358df3007e1e1c70c8307059e06cc54b80e502821d7a0d9c03f14d610dc48f8e050366072c0fa86050c260ca45ab8b4f15860dac1c941f5805e0fb40fa842108521a1c02441f5805e0fb41f787ab0d1210c402441cb87da0fbc21584270f5506ce01f8a6b086e247c70281b30c0a184c1cb8b5715222d441788320836711dc237803f060e00f40178a6b086e247c23383ef09b2384c02486850d161a2421288d681f704fc0e54061816e0de401a891f0012381401684fb07de0fcc1f884f30aa20e5407480fb00c2229c01d80d715ce00740388a97029a06cc5978e991b7903ee07d80b681d3002407481cb82ae2b42030c0611c2d03ee1bc846f08ce1362074c13f001101864538009016e0fbc56480e901f60d9c2c14035816e0ac401a80611abe15dc6cf403587da0fc405b82b104ee0b3c512800906f238141f785bf022a00d401f8ce10b0637cc1768367011e2b6c09f80fb15860dfc5ac408f853e0c8468c8392806b00242df811507da0fc405b82b104ee0b3c51283791c0a023c5a7829f03ea013c0d881c9039637cc58c8b0f15ae00d4011813f0b35023e2df83ed07e202dc1588277059e289400483791c0a13ec28183ef011e169c6cf844d03ea2b6c5358df3070e2b0c1b585750ee5169e14a8037022a013c0d881cb1be62b3c011859306ce0dac6678ab2811f16fc00480b7144a0de4702813f011d07d61f683ef1b3e11342a284c70cb5023e08f8295006e002408a83ed07e202dc1588277059e0de401683ef07e607d42e28d9f089a151426385a70076035c0478d0c8b8b06c40e585e1162107d614a8037001204541f683f1016e0ac413b82cf07de07d426383290cb618342a2861b089e100c1c981b106ce0dac2c88ccf00462aea0fac295006e04541f683ef089a11240d881cb0a8a0e5c30c861d0c3634946848db703ea008c54245bf87da0fc405b82b104ee289400483791c0a0fbc5ab85bf1be62b7c09f85db16a200dc14985c5089a06c40e5839516261786011859a8bb7002409f80b707de160c1b380fb158a0dfc5af45c5898e02dc512800906f2381415883ed07e209dc2df8df315be2d5c16782930652182c3088d250b2e07d454880c91c7234340ed81b1040e2caa0fac16303e916fe5ab804f007200fc3258d111b3e2a445a882f10aea1d8a2d3c65b15b62d3c4f08ac284770fb41f78b1303be2ce444b823b098e151422445a5818602f4532417b886e05ec2c68d21010e0f5453845a3922a2d441518b54886f04540838ac482f734242c685c51a4205ec0438a5702c22962212c4cb15120bc45934423806e00d458c43c785aa39221cac11502262ce20f7c023003e29820d9c031001202dc1f7816302f616fc2e28d251b260bb467081b31a12008c58881f5161d06ce0d88c51036505360b18d27014903a65738b5d159218ac072cb631c622d52060c1c101c9029e5648297158102261d8882e80d70ee44eb400980d602dc28184f31502002404480a70b460d7a053c0b700d62a0404480090562140c27980a71b3e153c1af40a795de2a7408783f107da0ac413b8039005a11dc23383f303962ba46fb82e700e2007406780e91cce16c2044c3ed07e20024158827708ee119c0448dbb05cd02261f883ed00122684565835715fe0ac413b82cf07de0de426b832314ba113457b8aef15da10940a481b1006e0a5408b80888013029c1568379072a2ba428184f30846002454e835f14421692004c379072a108c582835700122bba053c0a706ae169c57f40a795f6029c52e80c1153a2c14150839515d206fc0118039005a11bc23c846715da178426c842303de1c0c0a68df9156e041453d414d94ba053440240a7953a029c57d83c7018e2bb21e3cb05072a2ba40df802315f60a841e3858d0b5600e41f883f3005a01c400e80cf153a37dc07443c78a0613cc01b803315ee2adc152828b06bd0e565828039005a11bc23b83ed08ce0fbc1f983f1072a2bec1508aef038a176c54e83270042043c57685e109b20b9c06380c900e2007406785a715fe0f1c2a28a451c5e1eec4e587ae878f0abc57d8aed018e178458282a1005a0fbc1e3839d0752160c0338af7038e00dc31e84368b4f2bbc58284fb09e60e2c2d345db95de2c141ca84fb09e60d5c57f85a78aa2151c1e3c46f08ce178426c88ae872b0de452e839515da0784578439595de07141f7832315ee0a5c01b83ed07e20ab413b82cf06f229740048357153a28840878aed011302fc332400987da0fc41568277059e0de452e850309e62bfc1af82a3022e151c4d08acb029201b4044859d0c3600241ca83d106ce2c0417d83c68b4b0d5c1f683f104ee0b3c52e85a50b5e167c04580bf15d9169654e8e4f15dd168e1bc82ad084a297457680bf07da0fc413b82cf06ae2a745778a21021e)) (q (ReplayFast.packedGroup 6 0x2c82020c0b707de0a8414b806d169e170c01f804119c100060328069003e000400440658012054400f4063803e00240328151006e0a4c004801f021a018c2098ae714d62b22032c03516aa1a6c5b24061806a0fb41f78a2b00d2002400f810d004202dc01a82af06ae0fb41f784c70a9e100c227804f036207240328ce1084601c42d6859100e60a4c0308b371c9e2c42039c01f00122c3c59a81511c9d01c60348009003e04342e18151030501b60348009003e043405b803506ae01840c1406983660022032c009003e043405b803506ae0c9c16782ed00ca170c306831f00c22ca4061818280cb119c05b803506ae0c9c23b82e70012007c086802d08de16b4020830700e233dc067806d01cd01062d68467016e00d41ab832708ee0b9c004801f021a00b4237869b061201c467b80cf02a2039a00fc0b7006a0d5c00f869b155d007e00480b7006a0d5c233832708ee2aa400f82e7008203a45358a99020e01cc1678aa101862aac14983d700ca0ca430285c7030205941758a76808302dc01a8357064e0b3c0048aa101862aa400f8aab05260f5c03283290c0a171c233847705ce01040c18107153229ac54d81631b7629da032c0b7006a0d5c55083ed07de131c2658a2b1561007e00480b7006a0d5c55080c3064e0b3c1f683f306f237ec52a801f15622a8c089806503061704690808b03b6077c5f28a9e80cb02dc01a835700120de46fd8a551546044c0348a77064e019415783d1155e0bec6d34069801202dc01a83571542030c19382cf1c9234842e0817902ca058c0438aae803f02dc01a8357154602dc01a83571542070c1bc8a55003e00246fd80c3064e0b3c0898dab0b3a39240348aaf14ee344c54d40ab806a02dc1f780bd064602ac56b40bd951e1a6c54940ab87de0c8c6898b52814b2b9c54b8d1316c9023605e8db31afe01a2043ca991c762a6a036c15100110016002808680d304ec69140638272034c717403580c600240aa8063006a0394004406586721f12031c065016e018c15683ed07e209dc004806d00d205340bd8b2e80d301b40048065022a0fb41f880b700c60ab413b82cf09e600d427d83ef0186035c04680cb0646168c052842300d215440c24069803e16442ce808700d202aa052c06d07de02dc031808d0646168c28184f3055a0d7c4d080d70012030c032811507da0fc413b82cf006a05340c280a5006e1aec36086cd08422d52052c01f07da19942c881db03be167466a8d23159d023605b8063055a01b406b80090186019408a83ed07e209dc1678035011a04640a68185014a03720c2ca7502f70f5445383351c39053627d84f30aa104661f683f1055a09dc1f7803700621aec3608a8f152e107c670832d0d8d037600f83ed0b2219942ce81db03be392466a8a8481af070c054c1c11679029605b83ef0b460a8c67082f716c9023600480c300da019408a83ed07e202dc03182ad04ee0b3c01a8e131c2a023400f80a5163e2a1c1518d28814b002401a806307da0fc405b82ad04ee0194036808d003e385470980c3022a0b3c0528a9705460f542cd40a5803e0fbc72481f70b3a16642c88d250b4624a46d2408d87da0fbc53a8a5314c60f540fb881b103a206420f8335103d01b60048065022a140c27980b700c60d7c01a85a502f602340368a6314a629940fb83d5029a04c452c406d9c2a02dc15683ed07e209dc16783ef003e01b458b8a891c92167459081b701522c9c59682f719c102360bd850309e60d7c27d850507de0c8c11a8ccf1b920e02036c009022a0fb41f880b7055a09dc167806d150e0f5406e8e4880db02dc156841d07da0fc413b82cf001206d40368e4903ee16742cc881b101e11142e58d25035a02940c281870312091c75583fe80db002427d850507aa2a2c11a8def0436266a032c3ed07e202dc03182ad04ee0b3c28184f306be00d40048a71017a01b42ce85a10bca165c0328b2b01ae2a44046803d0d2607dc58e40d780c602dc15680650a0613cc1af83ed07e209dc167803514e2002405e806d0b42165c2ce85e50072023603180b7055a2cac0bd8b1d036a002401a8a710a0613cc1af802d09f614141f683f3072a08d411d8def01ae04640468be482f70ab41f683ef144e07244cf844c80cb140c27980b700c60ab41af83ed07e209dc167803514e2002405e806d1a42019400f8b6302f6168c58e8395146501b60438e4900da2a444d08ade82f7018c01a8a7100ca168c5b18b51006e002405e801f07da0fc405b82ad04ee0b3c28184f306be00b401e81ef1522032c4d08adf165601b40e1808702f616746f781cb04e107be05e801f07de0fcc724859d035e072e0d883951b55019605b83ef19c20bdc5af4063806a002405b847707da119c1f783f105ce09dc15881cb00c62d8c53882d50d56055442e885b0dea107c430857510bd018e00481cb016e0fb41f88467006a11dc1738277051e381408a80630726186c2e1806502670554072c15714d10196062818280c700240e580b707da0fc4233803508ee0b9c13b82a505620a3c0328063064e0d9c0998ccf01c904ce233847705ce13ec2798133038a299c2a8815505aa1bd4430413388ce11dc17381f51c0a0fb41f98133003e07bc0d28a670436151c30f41f5806e382453683211bde055428f86cc82670d9c08a80c508ce) (q (ReplayFast.packedGroup 6 0x1d62067c02b005a39a474a841d0906060a02ac577001e15c40298055014a1cac3e6852d017a1cea02ac00f0ae2015406e800f019d0376052872a819f086c36940bd8416368202ac00f0ae2009c01586430e0d014e007871b0e260154029805700b238041db870f0ade0382036c21d00d902ae12681ac801f003c05583b507761dea007c0ab001e1d241d88744801f033c26380ab0aba003c28e857c801f00b401382e3061e02ac0678487005203741b080bd1aa6107400740bd819e193c6588eaf0ee20ec43b6400f805a00a41b18507015603741b08053019e131c013805905c60d0416282e9095611940158cb9017a015400780e701ca10b420f842f01d2105c66882f9171232346018bcf02b602fc0188413020230e2073c0e701ca033c2638053004e00b420f83f701d22e34668841681cf033c2638053005200b4072841f07ee03a420b8cd1181a00b464f81df1a72329411086f681cb04643cc40ab8052009c016835d01ca00a4016835d0716039c69d80cf095e00ac3aa850d01563b8420e8e690e99039e1da8178819f033c07383b50f11033e06780e7036607cc073813b014a072c0738493005200b40f381ef04ae081429685350f620d843ba4205897a35420f3c05500a6015c02c8e8d039a12f4073855500aa014c02b80591a7a18a43388d3103ce020c1688cb50d2d079e69e86710b9a039c0e684bd0aaa18a415e849303ce064439141f3804e00ac32141cb8a2614540f741b387821a42073c0e7014a06cc0e58721019e1d34246870f1c7e1cc20e5c1f319fa072a0f9c027005607cc13441f5898210f20d9c0a501ce1d4c3938701005632e43d6848d07ca06ca0e5c6fb07621bf20d6c1d31dd9039e05280e6830b09442f540e7830a072c0d681f504ae12540738cfd0409039e12b849501ce08163aa8ea50e1d039e2a986691962009c01682e501ce371412b84951d4a1c420fac49500aa014c02b80590e1a1ca425e8e8d1ca1072e28685150e5106160e585130a2a06140f7c0cf0e49072e2bb81ac83671c6425e8555004e00b4255873903a635b42f7863905720ba20d6c7191a7e1ce20c2c7ad0ea6146c0c24193998e32c46ca41898cfa18c46a941878e0e02a437f4185805600b4251840a830712bc26741818066104a0bdc2550d9505e61e086ac829b1ed421587c082770ed437d40ab8a5a00a4016835d01560e2c3a18ed50a9104e624784af08560c6c08dc969099904661d8877e81d31e7c1d8878481cf03843e684e507621e32072c3e105c5037602a8029005a016406e40e180aa00a4013802d00b2148c1ae836305c60d2c0c940d78faa038406b875c81c333f43d3879481bb0d746e5836281af0ed43ca40cf805600b42938499081503160b38c30817b00a401684f109fa0d8a05bcb6d17ee04ec5f540b58e6e02a439d40ab805200b41cc835c8153148476240a78416093475440a58a560844117408d854a0992045c1f70409021e0b08107145101ce1aa83590a1101c61d8884280db088460540699aee2122032c42b095e12342968ced0cfa39446f68d311ba900260048065000209ac28184f300d203641b14069800a01a2032c009000a0194034c063150202e457640658a06005428280e109f60fb40768ab5001202cc23c866080c7009c1f983f104f5008627d850300420e1a004c009017e0014576404188ee119c1744035800209ac4a24021854e0e1200fc00104d628da004ca5d000b030c2d28a2d018a2ca405682fb1659000605b8009000216941bc80688003002405b803506ae00046fd8467064e11dc173801f021a0fb41f98005004206c403280630b3a16b4075821b034a01846ff40058002007c05b803506ae0c9c1678009000a0234539869b14d9001600480b7006a0d5c0008dfb000a16d4233832708ee0b9c00f82cf07de02ac02080d1008e05942d78e0b0b3e0d9c724858314d9010605b8035055e01045a9828b158d010634d8ac11c762b5a010c009016e00d41ab80011bf60014233832708ee0b9c00f810d00420b3c01b82790b1a0a5c020808d00c616742d6804700c22b9c5b28e3b014d018e00480b7006a0d5c19382cf003e119c23b82e7008202346fd8e49014a01861f683ef00c501061f683ef00c629d2000c00107a2002400f810d016e00d415783790082046c53580e9000a178c1eb8b2916b20ddc1d58b370a8a0704030823c808302dc1bc80410b6217a40008009003e04341eb8b29166e070411b8061843e2d02020c001003e00240a883d7008e2b0a002c0b7006a007c00485ab1b6600041ab8327059e0014023804106f2018453583d715850186000800907ae2b6a020c03514b2295c71d8a728003002400f810d004202dc01a8357064e0b3c00083790b4a37ec020806100da17042e1800514ca292c536406d801202dc01a835700020de46fd85a5003e04340c140618082000405b803506ae0c9c1f78ce10b060cb4195839d0169010600480b7006a0d5c00083791bf6169400f810d00820184722406389ae28aa030c009016e00d41ab8dfb0b4a007c0868327059e16ac00280eb14ce086c1108e0314c1010600480b7006a0d5c00083791bf6169400f810d064e0b3c53a8e45000b34842d58004800302dc01a8357064e11dc23382e700d201840008b5d165e02a4031400180820004032c1c50386) (ReplayFast.packedGroup 6 0x31ec63a8c010442001a075c0eb1216109c4844307858a0c1a075c42b121d011e02380ea84472ecc0b28c188187030c1c040fd81fa0e02075c22301d50e16086838481fb031c07e4395838606ec0e081b7192106f60de81b7836212940db41bd837a071464741df843e077a019c033072d088e1ca8c35044630f21cac21f044230da0c0c39503010e5e0188b9a821f043c086810518490e561ca816302c22e421cacbe102ce2e521c4c3d7181d0e16089810717c50e06638832517a10de615b83aa86d7121c28689c6847b34f42898d968223043408841df821e36e411e418197262fa40b28bde81fb02e45e340bf82ca3072003cb87017e001a068c0d101f9001e6368c33170e06ec0ef8007030104460888105185d0da6083811517cd0d86066834286ab0ec41df888e86a71274769422796060f5c5ad4085804a17da037ccad1942329c64d8bdd171e31ac0f081c100de02120dcc52b044e14220dbc1b70372070c0da8c98837306dc64a81b9193906de0db81c50382325a1a8cc79036e31ba09ec0b702a604f21a0c53f070d051e5e08c4f02ce309a0a1c143028e2daa05bcd37016d031619880c502c22ea2198cc59018a2f2a11fc251039e12544f2823e864f0ee41da885a830b073c0c24323892a3bba190c0d91b0d0c7e27b850706b50c6e238847b060d0c4623b846f060d09fe13f8cce818b058c0624305975a312c0b28c128603049446f42fd85f61f946c488dc85f70bec422812313610bee09081271105072616284c5060d069e01e81c900cd06360c681a685d70c6c188886e85cb225442c831310d10b5660f816517710b4612580bc859b200416688010ae624e41d989348427084c0d142cd926a0ee449f42c78a6218fc3108d6908220da42a442c18a1e18041fd818f03cd0ac625a84af12f109fe0298dee80af0a344ee82cf00ae0f0413f4137849a04da157c4af19ea0ab6736867c854b19fc2b3867f0ad219fc76c82a5097a117427385f1118a195c4ac42a58aee15c433f8d7d076215a425e89808547045c71a418b838e062a150c1ff1cf10a5e68a8eea80471214011428f896e33e466e428b84a60462011c023004a107c1fe42858f061afc14287bd076615cc3ce42858f060ee435f427f851a08bc507400f801e2932138c00f04e109f60078588842f003c10b427b801e0cc210ac00f042909de0078dc684d3003c1a94265801e0b1a123c00f07110076007801c80cf003c03342458baa3baa121c29f12f503562488284811702e4045408781aa021a11dc53508c108de24284ee82f3130c0bc422f876609f2115c5151de9087625e8454840b0d1c160417f86a205fa0f9c351142907be2958d0283cf14ac11540cf8696033a0e5c55708c506ce2958de4830f14ac48d417b890a39c20bcc2c51d25056e2ab8e8a829b143c6e6413b804a38f209bc5851976082c6e18459047d02d60078275069e0e24163809105d1029601c803f016a0c1405283c88233048412140e799be01ca072c3bf0d85029607280a501ce1d1c1de86ae81d314642b040e781ca02941d783b30d450396052877d0e960edc35a40e19ba2350429b40a5816a00fc01c82c5060e131406e82e104d6344405280e10f461c5c3d082cd0cfa34c4026804b009e01441a589a9019e347429b84e481c302d401f8039058a0c1c2628d11014a03843998533069626a4067804d0096013c02880e507621e2c3c089250f1d03963db87c3124a1f3a070c0b5007200fc22580dd88ca11ac18340d789e213d41c340cf807e00ec1ce853b070d02d61e580a5019e1ba43b180b501ae00fc01d8165188e0bc462440d78dd2004c008803900762ea40b081371771033e06780d701ba02d401c803b07ae2f6c0b28c4881bb1b9c1d886f081af1d841d8876a819f15c42b780cf1ba61da42968767124a1d92067c0b5007200ec1eb8bdb1892059437383b30d1902d601f8039190a2f2c1788c8281530f4c64240a58f521e5c1d986de80db0cac67583051b7611ca02cc30105fa1202029c21100a5015e146888280a7150c6bc4027804e22d450d83b713ed009e01383c1076a222a016c27f1b3100ae298838d1bb5009e43083b913bd003e052800f0e3e1cfc0e980270faa014c126820b005a1f1c24386db0056370a02ac4871c7d014e007872e805b009c00780d6805719a46638245024a1e52013c0a9001e1ee42b787d10ae21f1c215871f00ae016422980a50e5e009c743870a805301b46518223180d009e01581ff0322323a007ce87001e009c016805300aa00a4013800f03fe15bc4574029804e029400780290ade1ca2014c00f004e00a4016c56f0e0900a6013800f005200ac0c8856f02f6322a014c0a90ade1ec2007c05700aa016401380a90a8a114c29680a500a6003c014802b016a00b40ff8e87030e1be437b850f085602f46cd821d043e301205ac52d00aa014c39c8727017a092c362402d804e02a429680a500a6003c4a680b50e4a02f412586b8804f003c02a87c100a6009c0ff80ce804f003c02a87c1004e1f344b480dd001e01543e08053097a133c016814c81bb003c02a87c10916033e7438706805b149c0164027801e15e401387a4805b00ac0168e950812120c7374027801e01543e08053097a00a4013802d06c214743bb8eaf0cfa18c406787b5090a1344187831b05c6))))) (q (q (q (ReplayFast.packedGroup 6 0x312c0a48b7c8b0316040aa813f16e91606626814916fd12761dc8a06866b0cd424e82e68a8b0ee43bc439788560e5a1c0c3811cf9146e125824f124d12464c2898112ee3b844be41978772287205accb91a5a065c05a4475877226da05ac4ab0169110e1dc89fe8883094c4c341a18946068221fc4c51ced0d361a68d58834309d429381a0886310ac6ba44098ae227021e3c20b04750c360928a0c854f13042a0843f1cc60a9c72542dd884e0daa05dc0bb1ce90b6e6c082c3997a19b210fcd111c3107ae086811117f906e620481b903d5034e221844100cd0306069821f01810abe236847509b108ce0b18161174101be01a806f04660f242b784e50ae2374c72f813108c6226c43b8891112a0abc42c4239878e2412119c131079201bc11982fd18cd08ce03781310792118c44d846310ee211444c824d02be077c29a86b10d66159c33e86791a6233ec44182fd00ae0d1462c8c6b047608141d68957022a083410782c31122160463085e30471081e33d86210cfa34c421581870a0e3ad20f0c42b030d057e0af81e104b6094c49541e1927a093c4e141df88621244218825304b226220ebcb810292313a0e1c19503dd057e44c8e590ffd032e12981ac80df0f2428d806f0ae215bc6e9815f1c56032a0afc30d0151032e2d285ad02be07840a180ca834b05745fe40b9821602e2065c0cb100d050e403838d0ff5032e402880b1dc20b3205cc117184901f60898107187d01be03781310792118c0658ccf0152146c02b85ad059e01f41ae82750b560b7416d826f017216940f08e49082216840f582c903e2165c0a181d7038636b40d2406f82620f240658463199e02a428d805700fa0cb41ae857d05ba151411981df00dd032e1e4813100ae081c03ec0a90196146c23185ad0b4e36ec2d281e1082212ac201807c882320241d887fc840f031423184108387131c26b81c3040d16b665083d518e516ae5e583d517b9169e5b083d5160516965c283d5171d168e4278839049220222cfc84b1162094440242a1883a0a822c3c58710951676243848b1011166e19187fa8b3325044c78253135516464c5883511620934425418983123b621a8c05f1d950116295804483bf0f541a88c7903be2ffa2c6c109185d0ac615885688b13096c490425784a2095c4134583852638d22abc52d0a16152a225c50f0a950d864118eb312b50cee257833f07590c36225849b1cbe0cec2358465047a0c341b045518422373c29e8eac87af12346a843399976161411f433386720ccc03343d387a60f541eb8caa8a8f075c00e40a98a8e02a4643454787aa0f5c657453f857e188c75043d398fe0f4c63e451b99020f5465644ef90520ebc41744bf875e222a211c9e9076e2842112c00105ae0b4c53741918cf6177c33e8d31032232d47678224882f30545d781651899070e0e181c119510cf6159833c8523000414e829116a90f6633a8e5c86d3127474d400d87360e7c006433185aa2f14184cc2b02ce314a16ac2d5176a059460d42d582c605845d240c5818a0b54198430396062b940b18a9485d73afc48b42a1882e0baa06fc0df1b0d0916257824484870f64121423d8a4613ba062c11f018906de246823c836b122c150408b836a022a082c423036d034608280d0821b04341b442cb89860c0a0bfc2cb02fd07e625981f884732ae411c41cb897e072a053c515014d01962888064836f11dc2378308827b06dc09e447f88fe0fea24cc05d03450e161c284988a3333b4678818289ef36ec27b44fd9896316c2658c5489ef13dc09f815516f513de62c81491709118e231814b02ae3162231cc81027e319a0dec4f708c606f40a58be889ef118c0de8bf689eb13d462c814517fd13d609f815117e513c65718b0089df397c2548d8288ab055c09f8ad285c30b8422a44d1876220e225acdc109a106fe242848b059906a60df81a8894b2eec0fb8c5c893327cc4f7413581b204d2248c9c304962672247c4870912218a239cc75187605945ea447197ae0594621446382ba06f40a28c4e863b0d5c1714231934e08c207ec31d1501030e06180fc88a7114c05fc46302c602fa231cbb702c22e9a230cbcd18b6059c619445d90c60c4c4384395872a0f041ca83b711fd11565c1815f18f911363f287e3075e1f7a111cbc30446058c0b08ba282b311340ac8bfa860b0c1422a816302c22e7222acbbd02ce308a229cc2d178e059c62a444d82a204fc5f741bd82a2055c09f8bea80af015c0de441188221f8a20ac4150469104e02b8412845f055c117443d8296057c5b7439591ce0ee447142e182ae05545c5428d905e0ed441c4229876a20ba109c46708ee0b820dfccdb042608a20dec28d0b6e220a0acc14518a9050e10a8cda827b06f41ca8c89037e327205bc13d016e050c0ac8be8886f044c09d422f82aa04fc5bb4057845e015a218c831113209344224429916a21341268836884b38a44ea44238d360c42209c7e30fca10461d887ec88170ec4442440988ce11e40f8440388ca3a9a1c2c42b084e27aa175c4c70805043e1c2810e85cb131c17282eb062e214a201c89d11410ff608e8d3287ef24143f283c7877223d21d5c4ab05cd0e5e242850f0cbe376a110c54f04410e062ee8a4714690ade083813a84430adc4ca410f821e2f840848bf4837b0e540de400798da) (ReplayFast.packedGroup 6 0x1a20bbc12306010506091812511c100060008306827b000469940e78002039a022c001008904ee000827e80a70004029405980020162039c00100e501de0008076826700046bc4113800217fa088c00105b1036e00080da821300041b8410780021202082c0010a1104062438d5281fb074c67340fb890e124c42f40e984a6096c49740e584a6353c26d84e1048103260918e851371022e24a84930fed021e12b87f5049a1fca031c841049a20b2030c9cd049e251a020c211046900de2968ede806b14b429a88f0803f12f41ec400981260442002c3db0679000e24a81848003000c000826b07da0fbc1f98063000a013c01e803f0226002431e8b050f421eac20c81a31c4e03943df4009800a000c1f683ef003e002435e86cf08421b0a004c005007a000c089800100c6007c1f783ed05ee00d470982cf0076002401f815702ee095201ac04b007e00f4008800107de03a404b83bd05ae298c536840f0d85007e002803b0012000c089803f007a00045648b55020e007c1678e130275007e00280030226012c0088001012e29d409982d70d450016000826b0116084c02080cd006a0acc1678063000611dc23383ef07e200140308b05053a007c08e81751be6019c1b3832f114e0d4c0648af704be09b42fd8603050618f40e38036800b0004135808b04260104066803505660b3c031800308ee119c1f783f101fa007c08e81751be6019c0d880fb114e0d4c064800506ee021a002c3ef0116119c23b83f1000209ac00180fd0082007c6f9803504260acc08e80cd00ce06c407d88a706a6032414e8005059e0094084813b158236bc56b40fd800a0004135808b04260104066803505660b3c0318003003e04740ba8067036201845b2869b06ee2d5415b8ac880c30004135808b0426018401a408b80c6119c279856100ad018e03183e10069018e031800104d6084c04580e91c320892074c00307da0fbc3ab875108421d3a045c039007e0c44000826b0426000c0898b5d152e0b4c0a0874080c700d41f08062810f00140008b53086e2cea031c03507de0fc4043803500c60f745804063938a0004135821307a2140c1f683f109e6022c1d2857b000a000c0008063044a0b4c6f98b5d15b604fc4534063800209ac583821316b2000c1f683ef00c60e145b2408b87ba00d2031c00300020fb41f782d300c627b44f8860d139617e41858b54810f0e64154406385a60ca201bc47908ce07b4000826b07da00da00cc1c10545000e01a8003000209ac28283ef07e203a41098041056603340438cdb03ce0474080839d01da0aa40318d1f00ce071c00c80fd0c7a207200cc0e9000209ac1098041019a00d4282808719b6047415980030202347c03381b101da018c1ce8a8301160fbc1f882a900320a4401280051a16333c0844101800209ac0308212810f000413580e900820b3c01a800307de0fc4279854f027a007c7088def073a0024084813b05522b5c560808715ed03a62bc846701d2015a045c101046100de574860f03ba0b3200cc03700622a3a001c0350af2000413584fb08de11dc281850509fe0fb423383ef07e60fc408282b3003e000c6f4842501b226841ce854f03ce06e46b1804f00ba00745b480191c761542001c01f065e37cc067801f006a041419789a1019a36a41678a6b001224cc0ed8df3007a00041f783f10552153c08482911c26000c09d85d9151e2c640458b26865f03ec4ea4105806a0e74082813108490416082801f09e2000413580d906b1041601a801f065e15e421289a1020a0f321acc21316110cbe01a8579000209ac4df82131c860412183c131002a0f2402982ff88aa2b340a58af282cf059c62742f789ca1e6c21087a0822701440278d9e8213044c5778109156d044e0838113157909f6089827c8513091c1af427d8212045c6174161882e05845df8167184905860b18161173d095609d8b3e8487232445d88cb1d46231a0b2cc1702ca2ec205cc25904a6233203ec0b900fa163463b42398a8608d2088c4ab065e125a064ccd7051100561e48075002a04c412a81bc802b005403ac13103ad008611c83b3077e23fa00ac131002a0e7c1b983cb0afa008406480cd020a0c6c0de8359022100860de835701e20d4c707401582620f2c2be85ad0696005402f805d00b60334010841d1b3e06f42a1838704f20a1c03a844f07a6149c17e8ad31a65008626183691cc616840de4015879615f426382ed069604c400a841d09ae00841c3827905fe0a1c03a83d305fa313c6328bb1182e318c0b2824280eb16646c6884904a6092c4d14021898613e427d837d1b760c1c7234015843e130c1b4809b012e127c7318017002a01d401082f704fa13e41c3443d8a5a142c2a64423894e3a0a20ac93703fe25ba07ec0fd15d905160a28c5287fb1694211411186ea0ff2086c10d02210e8e20a8ce4845f031c2c941d7845e10f40eb42559cbe38ac2d041eb82a204fc5f64111822207ac0858be0822b146c12a85888173045405c43a187460e8403345ad9bde06f22c9c29f0b2516ae1d989d68b4f0ef44ef41918a2e06421ecc3d91d79162612985888b4b0ef41d989e286c30d8412c82531295146e12a851b1319095612a824b04b224c223fc48508fd0cee1a2833a8b430264768809a8343005c0d045978b2e055409f8b728b2f)) (q (ReplayFast.packedGroup 6 0x1946e887dd016b14ac10340a980420ec43f14005800a02d2041c005034501ce002828880df00141d04067800a034a028c00500dd013e0028332809b0014138404b800a085a01fc00504f500f60028276807700141344039800a0992017c005048d0076002801c804700140334013822202a2008c2c10ca500160098005002204b2002c0231c56001402686f0804703740258011012a075a002c023002600440968073007a00bc2be8005079100be0118073019e0f22011c57300e60f74028804f0a6a01cc1ef836707a200f406e804b007e00bc0098011007200ec09783cf01a2114c0eb82ed052638642b38161060a030c16782c51c9a072433e827d038209d46988e750d160a14011868680a303743ec83b90f2d013e6a28573017200e401d80730ae6030401e80dd007e013c02883990696033c1a0845107be114c18284cb08c2020c0ab8c68818300f406e87c307721e2a05cc0dd0a8a1dba041c0dd0246048439a407380260044084404180e6336a01ecd4501ba00e401d8041007a03142bd8000807b00f4026c0dd07721b9a020c0c1007a0374026804b007200ec02780510082020c06286f30dd61b9437180b90c761b82041c0dd009a004c07880b70aea087c1e5403d807a15bc38e803f03ea1efc25c87d90a661bc43ec873d01ba0104396824b1a921e4201ec0dd007a004c0088039009e01442b8873d0f9e1c740418709025a1bc409080c10f7e04643968d2f0f6e113c21084a518bd04663e787d90a5a0b4406e40838ae21c7406e80110e7a093c0e98013007204b43788121023217bc2e680830eb634443b580a31761020e06e804b0022076c04a803d0072020c0f28b6703ee2dc2089c4af0969043e296841a808300f401d853d0081037606e86d70ae61a3401c803b021e3514062410f81ba1b5c2b786cf0dbe35f433c8cbb0d1a00f401d86a101d21abc1e48d67041208e206ec68d0026004406e8109825a00e401d80c481bb037436f81090d9212bc2b486790d4204dc0098011025a1a34341802f007200ec06883dd07be0c14061816108a6070413e8582821315ec06ec6b507621aba068c03f007200ec19840c1807e00f4052c4c11b21023624a807f835a06c203dc52d1b7e374202ec2110265016625d80a304bd011e0b9812118b100a60e081c5099d007e00f80e8800f01ec02c4005879602341b9839b000a148c2b0849b08da11942ad823d01b900162918561093602341ce8dd307960e6c1cf80470892156c084820906e60dd41bb8e5f014a11b4235846509520d2c0eb8163000e00142ca807f00ba03041ab81a900a6064422684ef08e605840c080291c82324a060c34b06c605fc10a813c800f374c291856109360e741cd839f008e001c089404799fe35dc1a881a6800f0d5c0eb81630412148c1ce8561093611946e984a906960d9c2ad844900a606340878191000e0e2402385a90b6603446228c3b1842030462041919dee0a841588835100a227c2c3819082270e7c1a585230ab6039c1b1408d8a46374c72f834b0ab635346ad808d0276396a06ec11301b9058e2b7852309ca220c2ad889b1cbe216415e82fd108a35c46f38d7d10ee19e402984a9197620c46eb87fe82a7031409d8162829f3164633814f02a62fcc5bd813b1b760312010c3f71c562374010856f09ca241c29684af0fca22fc0e7827f11ea3b1c46885f31aad09fe3f288e5076e23d2010c9030fca15c401040a5809601441a180a484df0a7c08b858e822b215c41e81270fbd03fe45480fe810f0454043426d982e08cc61341e3892a090c2e781e284bf0bcc3048eda84af12246ae4213895a0b72035c06b13b615cc109406b80d62152122c1e11ba1084e42a85ab13b1064e1268193026e19a433c85ec820b14ec28e834b0209071e1f2842b0c8903a60d888231c5603a440c8817038e20842b78dde838f071c40f81b11bc5071e0748819102e377c4128dd10cfa34c43f8848b1ba6206c218842b101a08440c341b1902e3784074c81701d2209440781c70bae205410983b5067620440d882bf1025071e41280e9101e205c2eb8445048a0ed476c824d102219f4406834b0732346c698852b0af2206c0e3835a81d315ec40f406181d2018212ac3af111d090e24a855e847714d467a83450ccd08c644488b30fd20d944254037806e220429888b6844b254440741dd877225ba0dcc55314fe10c20d8c2ed036206e42bd857312e223244be8985024e12bc7588d471a92116c2998966837306c40ee857b0371077619582c50756108c48e41b9836206e472f891c837306c468b8ef1012209bc0dc8e2b130906e60dc8e2b12e106e62eb81b91c5623220dcc3650496397c4a789770e3a25f42bc8215090a3b640f08980836306c40ee857b037107760d881dd077220920eec1b10aba12bc0ee81db04a20d942bc824283bb06c40ee8213824a049c3ed41dd9a2e3b64740867d0fe2206c69885791de2071e73d8820837325fc46281271d02207a0d8c9731186345c4b58513091a06e44b684c3058a0cd46dd8e7f078a259429a835304d6159c33e8d310802063c0d841b9895e353c40b41b1836225cc4618ee3102d06c61dc88250fb62054093823b041607bc40641a383b2151a043c0870b45058e5ff8b9902c62fca0c2c8e911da12dc47c400b87d6002a034c41d084e) (q (ReplayFast.packedGroup 6 0x107465c8275095e14b46e8850d0cfa19ec3188621099a1524696830f07160d3c4d482e306ba00e4027819901e105ee0b18805008220242ce82cd02f6201c6e880e108563b84032826b0716016418f818682f70634020880902870ec4044404180820b340a185170341050e0b18805008205ec0df82cd0a461574257868f059e15bc4038dd101c210ac7708ded0cfa09ac08b86311a9a133426780290286031c326862f078505ee166838b1dc215bc40340418082200c21d880702f614440d0cec700b105ee0b188050082200c21d88071ba219ec310852d199a107469685490696050c0d34041999a107465c82750a46058c206804104421fe46a6828f0ff5058e0bb8089076215c44044089911e05ec445816311121ff40d188750112223428684af0a5a122c0d08d5081133b1c2b98059001a14447578d8b0111068e0d18e5f1119068e444888b0aba15f468d8399110a10ac0dc80590a563534421826b04a206da0c6c579001905ee3fe81631112122c0bd8867111e15bc2bc888d001a063444281a10ade223428984b10a3a34f4774867110ea18c41ce84471d85063621d8ccd110e10740c6417b911e07940b18889034622143fe856f111a144c257867d0cf216142a98d3d00b205ec10881e7083a107c66a843f110d068e76c888882c7223c0d18163065a0b144d4888502f209e40dd8287110e340467c8cc28377058c2bd83c91851058e5528163034715dc445416390ce223c25d87fd092a058a0d0c2511085058e0fa8842811319dc015841d199a2212041c41d0a1e19da017c52b069a12ac2958d55005e076404180ed00e500be2558d5503da07c40cd8091012600bc026405980b2068c035c0891072068441a848702c620a441d806b105612ec34a86990a5a37142868e510cfa19ec0438d310c62188400288330856038477083370aae04047448299022e06ec18c8e3482c70a34044c57300b30164044800c80b3003441784d100d620d402c8829001a20ac41d856f0cd637140b18e2b0cfa20cc3f986311d9233320fbc3af0019079621d804080d7209c0f2806b1071079641783b103c901ae41d856f0cd6068441a882f1ba219f42578e2b0fe602a41b280d500d5079600681e5105202a441d85790cd614b40d08835105e0d946e8867d0cf615cc69886211072021c2868ef1000a09ac29b883283cb003411485731071071e1d8800c834302240bbc57b0019022604485711071058e6e28cf10c49057e29684af055a33b2003c4ab000d025604a859e80cf149c03340f78a1e03da073c11d01cd050629c83a280cf09cc033840481933b0445b4095812a094c1278942812b24b412d89c880b7032402d406382ee3adc4da405b828223fa027c05b01de068404a40418946149c13a8deb199a0b141748d0f06a6033404a82b5045a005c22883a91d1e03bc1ae400d81d2008417d889b009e22542578845001a21dc67a867d1a62018c2438163035a057c0e3812d041207bc697818f1122078419b84e5083a14f428f804102620f24572400d80422114031804f112a121c44d8163035a057c0e38d6f0386042444181e310d2015c0f9834b01da002400e800d0099071e4228063009e2254243816303be03a40d6889a836710742e8404f913621142bb84e51afa15dc03184e50a1a14b40e3821102c619f433c8d311976161411f87ff03de34bc0848d6f031e224407783370366107444984c100ae013c73141c782c6018c41881df1cd502ae31086010a563ad428382c080b307940fb81c700b202ac103c3b5111d02ae07481f703ca071c1038059076a222c055864f19623712055c3b5091208dc0808d07110a10743fe8529105e02ac4214059857622e407480590151081e2bc81c7059e015a0e3c56f038e15cc2ae84bf00c5071e2b98dd303ca07dc2ae8063075e38ac44282bb09621224736867d1b8a202c42881cf0ab2071a0fbcaa710e215cc43483af10cd07960f28313154d07961898871059e15cc17241a98c6e03a2035cdd31065018e0b1889880232204008887b0af60792008c06b10ee07dc00880e91082121c03181ac802303a442081a90022166c43f41f78ae621fa0fac2511ca10796035887683c70afc093862709d2137427184eb08bd06c624281e08023078c43e82111a5e21e424281b1085600420f1c06b0af221da0d8c1a910fe121c10d84af0d4e1aa443e8037085607bc08084cf031e031c1cb814d053e00620d4c06b034f15cc0b1406b834e397c03583af10e9069e43f83b110e9068e2bc866a832310ac1b5418d862e14cc65f418181d2254c09e83b312a905fe13580e0827b08942b9895a826709e4324412f849634d201ec091007904b61618d6a823313dc27a80e302a5001e00382c88223374c42d4109833607ba06ec5430089034e12881cf03c5034624280cf885608440c38dd0818719dc6c58d008173219441e87f70646218a054c0b901521fb2060c249017902e62b980b91cbe1f7a05cc7e3075e0082054c0a9018603043f3857901721faa060c5790fd603043f180cf076a1f8468b87de819f1f8c3f7852d0a1a12bc24383b51d421f7c33e867b199a18c4310841d1d21030606087df076a1f8a060c0c10152033c68b83ce819f1f8c1da8d1b0fbd030605487e70182030e2bd87e8818302e43f58579015102e63f7848d0a5a) (ReplayFast.packedGroup 6 0x5401340139ade004c1e48ccf080636ec190846300d5004e6b7857700263a7c01182af023a0de402840239ade15dc02240139ade02640cf819b0aee127c0f483211b760f240628021004613e42a0807700261364022c17500a1004e2278e0700be004c04b4023893e07a41e48d6f013206540cd82110a5608d40c582a70046398c1138107008a036c03b82670039008e06680ef004501e603c8134803704c41ef8085011e006c0408c54811f0f74042808118ad006e1e88367003602140de808f053e0204608810b01fd02060a58080811f0bfc09d408582ae02062bc801500360e5468d83c502be23ac0be8919121a37142bd867d0cf6244c31886210856121409c8e8880eb01d4566814914bd01d609f808e803700541e283670036020403a811f010a25c41db895f1a3600544bb898507a215e42bd8981092225f42878dc5085637b40708679022e0a6c67d8204810b0f1400d8081077225cc68286790b0a1c542bd896c810300544b083b912c501d600d83df078a01d40a5815703ae0bfc0de8c55015a04ec5d582f101020dec00a80dd06c101d603a8084811f055452d4085878a075c17f81bd015a04ec0578bc080eb027403a81d704da02bc0b34081813a0b54184407580360f7c1bf8075027604f40908ad905e22b7203ac09d02b20bc40f5814517f1006e00a83df07ba0f141b383d1003635ac33f85bd0102021403a80b1023e037c190816b021a028c04f89d3059e023c0d28c7e816300541e28075015a02141ef801b1ad619fc2de80810cf216141ee836707a202c4051809f13a60b3c68d80bf0246052c05940bf82d2315c085808e816700544fe8d3d13f502c65d5814b1781021603a801502ae05440b78171027e0f141ef801b1ad619fc2de808107ba0d9c1e880ad010a02bc079816d0146274c167808f15c204ec5f840af82a2055c1e280ad010a04fc0b2408581be0c845cb4081810204fc0aa8157010a02fc17080df08e1020657e80af01022e0c05881590276114a058c32118fa05745fd408181020b82057c09d015a05ac0a48b8280370f7c1e2801b0166035c5e380ad015e02c45c181491de5035e00a80a308860362059c3df078a04fc0a8815502ae021405980bf0642302205fc159017e2b7409d40b382aa04fc1ef813116f1021605680b116f1006e00a83dd078a02cc0cc8a05143e03641db8123057e061c00d8cfb075a02140b78bc90162315a00dc015143e048c2dd860702d605b417a815701e609e406b8bd900363192042c015143e0d1c26f83c507ba03640c689f91a3629043eb8a05016618cc042857b149d021610084c909960c5404283f8830f005450f83b713f2346c52083e5078a281415f81230fae061c1b383d1053e06742c983930c3218742fe8329040210bc2428e89039619440e881d519f608141d683490afd067600a83c5140a287c0b78ccb13a106661dc83c113c6346c50985130af6286405389ba831b2f4c05680b10b2d02ce05980af0649061e00a879307721f4a0bec0150af2245a0afc015078a0ee41ca88fd120223a468d852d0a1a12ec1eb88f68273005429686ef0dda0d9c1e8825711ce346c48684851bb6112c6a98117038208ba00ac573002904be02087f6824f33fc0d98d76823712bc08d411184b202a2023c11109ca011c0788916822304442b98916822302a41dc88fc81f7049c1e340d1867e3b72053c253052e0a2a013c0271172223443182bd109e02a40938d71075a0874074402780ae15e405383b501a2217c07d8865107a009c25783b51ca2094412687f700b234bc067832681a315ec02b40a790ae210c02b85790af6009c4478889095e14b4053800300b2026e0af87fd1a5e221204ccccf1add01ae06280a8802f15f400ac099002a0ecc03540158ae201ac04c8e5f002a0ef44d640158132005c0358e5f013604c42b78015049603440318c6681a3011c0c38099002e01ac72f809b0496082c29684af04820ef4471409b877a264204cc0170132102404c8187008e14b471585711276266406089748133061c71580471ba601ac00b8099004204846e88679197633140978922813326244de892b086215b431a40179ba614ac25481ef1cbe034404c809b002e1262068c07500d7397c2b8806b008e217c088842b10b6148406884a90fed0346035885f008e061c41e817d01a220a2088c047030e01ac42f80e90a5a38ac3fb81ff09161462068c571008e061c035885f01a20442035c047030e04e42b9800d031a0664250852d05be01ac71587fd018203a20ccc57303ed06361d78842827304e42b9800d075e15c44444139808e061c2b9800d027215cc00683af1109061e2b9818d001a09540c3418d8ae6061c16783fc830f397c4f185731cbe21941d989e8808f061c023856f1cbe21820c3c56f0ae613941d7856f1116011e2b7857309ca0ecc023856f0ae6169c27240478ade011c763866a808f15bc2b984e5076615cc2b7821b002a13940988187008e23f20c3c56f136d009601282a2820f134c26a810680cf06740338022823b0474028417b876600820b1c3b9015103c61df80a881b326140518a0480e702a409880c48037361403c801b01b201ca027c1e301d101064058163100a022402088090b3a05ec666841d0072201c0f2843b0ff2200c1d8828f001a346c3fd4039999a)))) (q (q (ReplayFast.packedGroup 6 0x54006401f80da05b400c800d06ce15dc01b805100da047c0ca801f071a05ac1a2836501d212f40608da1042a0a9421e820f0cba185c677867706de03e40e285b8803f138400f406d80a2003400c81eb07620224045807e80a3003400c805104a20052028c051068a05b2028c08700a2079a033c50f0842030a028c00d0aee06541c68d6f01de07bc1b380370ace19ec30a862106da09e403680671b620142036c04519aa03dc052815e80d30ec444540418762222200cc03f001a15e40b3804110962134286803f001a01a400c8eeb0cd232c441f8dc510a101a6020884b109a00fc006816710a201c40088069078a210c1da8dd1010a19f46ee806d0c8204ca038c04110962144257884d0a5a059c243850d007e00347578d510136019402c821103c2345c423404182ee00fe03881668033019402c8211090e00640f4852d007e20fc75081e1108e121c01c809a807f026c12880408033019402c8211090e34bc00c8873048a21aa00cc06500b234bc0ed81ef031e084428684870962006434e869f10a2211c12e852d085611fc2e48397029a0b0418c826f0ca600a200cc06500b234bc05588a51ba219f407485d303a600640fd80a88033019402c8d2f0d6e1aec00c8435086603a4258810907a21434243809b0406132c03d843d133638d4081803f110a2be40ad407b80b20e2c01740198a5a1434243811b1bda146403d8319062a0062055c06500b207bc0c784c708560cdc31a8cb11ba2013a04dc0ab0136081c432409b8156019402c80c7076a210c128809a818f02ac0ef806500b2021412887f71a5e033c42d40ab80ca016410881df023e01240558dd102d607846978044817334bc45240658172093403280d31079019610d8087017209340d984ab00ca20fc42183b1001a0cac68b8d0f02fe211a032c21b010e02e412681b30a5a1444038800d018e004466e867b00ca18840028846818f019468d8846817306cc0b3820b1ba219e405480e91976359c0b6404982be02e402481668173057c213850f008a144402c8d2f02d602e40744049884e0f9c0a8819f0a5a12bc2aa80cb0a3233b46c68ded023601ec0e0867d0cf619e414a80c7022e32ec15180491bae082c2fa8d4b1ad20b1c75c826305de0a02065c52d08b212140e580451a5e01640548ced0cf232ec0d38ce6815703a4055841d017325a40da40ab8a8214b407481ff0916044c296848b03b6032c0b380e501723334423856b0856209c0da80ab0ca503960b380d3876a210a065c1ff091607341918dd10cfa07e44a684c5008a33340f240a783fe122c0e681db096607a408f885103221434109836b01a6229412188ad083a063c3388541080e11940fc40a18ffa05ac1da812e80c30184072804701ea0284085866b1a5e032c4e78a3f0a26029a065c04701ca018407a80a1019611d2050c4c7002e011c07a8203040212cc0838171024206043358d2f03de06340c78149030e05f467a812d0cfa138469883fb03aa055c0504187803604c423141818496052207ac487090a041c0b8818d024234bc335818105a102860c7818d03a615540d084b3098e15040c08d810ce619f433c867f030e34c42e98e9d197616f4262866d0556138410681ab07f610040fe841d085a09840508d7702fa03d40b4418189ce04b2085c22b1c7e19a44e78cb11db103960858487008e0604072898280c30184403818b07721052030c21700c2065c0834061842e07740ed848b00c2087c0d6804702930d940a4421f842e11d40b84219898e005a10bc1dd116e0654191884c83bb042c0ee80e882fb05f443e421583a612f42b2417d893a05f2072c4af01c90816054817b0289050e4448155076a217a02bc14300ad013e02781f78af203260f5800c809f047c24688b7002e2144064852f006e22b46ee888f10e6013c05440c9916603a41fa80c9116e086c08f848d0a261b7436c84b303de08440c782c1072e053423f8653022e0a7c4d941f580b2047c24688511c7e03a2042c9ad010a0ee441e41ed863a0f8a0f5c355023d053e572814e8287050c006413f827e055c0b240bb9bde14ac6a68010806300c405d4015802a10420f4c0150431079e00a85e680b7005402d40b9802a02e2030c01500c1021e00a808683cb005422e41e3802a25220efc015091d076600a836083ab00541c041d1802a164204ac0150129072e00a859c837f00541754057802a015a0ddc015085106e600a8412836f00540ef41b3802a25020d3c0151d09069600a86ee8347005437641a1802a1f2a0cfc0150da1067600a88f2833700544754199802a23220cac0151169063600a8a3c831700544a34187802a280a0bec015141505d600a891682e300544e6416f802a28ba0b6c015111905ae00a880882cf0054427415f802a22aa0aec01510e1056600a886282ab00544584151802a1b520a4c0151435051600a88fe827b00544dc4139802a269209ac0151231047e00a88b8823b0054470410d802a2442085c0151301041e00a8a5081ff005448940df802a282206ec0151471036e00a8a0081b300544be40d7802a293a062c015139102fe00a8a168167005452140b1802a2352057c015132d027e00a89f4812f0054473408f802a264a042c015135d020600a88c080ef00544a1405f802a2432022c0151145009e00a87b28047) (ReplayFast.packedGroup 6 0x94c125808e802b006402c820b002a014400f8515049a00a401081c68053222c087888e80430054024401f802a014400c8059041600140d38195023e14b416d80e8802b006402c800501d2082c02a81a7025a047a009c04900190016054801314760012009c005002a004c01b4015809200da002c135002a05d429680210ac6047433c8cbb0cfa18c409a801502ea14b402081450052066433680fd09da0824058853f0362007c02f80051a5e0202002c005002a06d4093806680530514054804902f500860108134800b04d40028021897a0662002c029000a012409a819d0052007c66e867b0c42185400a817500420e340a2823b005a06e413c810d000a1504035802f0106017a014c03505da067409a801502ea14b40d281a3059e01b402f850f0ac619f433d86310c2a18840328ddb085600ac2428391071e152c6a9818300523b92032c145033a00540ba804900420f246cc827900c901b60ce8135002a05d468b814500420f241c6823b04f20864032404f809e0cac10c4045898e0112009c4c7002500be725802e80d710e4017406986d200ba033c4c7037d0196165802e80c705e401740579d2e00ba021c4c7008501462bb802e809f0cb401740498af600ba01ec3b107720032017c049007a0ee40a18049007a08c41d8800d0012074404a8399005d0126444803d136a094c50c80630b1500f60aa803d00a205ba01ec0bf007a03140aa801b024a03fc098814e807b037c06c803d0356035c29a80ff0092036c0518659018901260aa80d901ae12f406f80ff0a6a158c33c8cbb0cfa34c4027816f009204e40628cc5024219b403b84e103de34bc0c780dd017e03441db8457013e10041358ef08093055406c80d701be14d4024404f809e02fa01ec0d701be14d406c8155007a04e4024c2d1018900f60aa803d081a036425e80df0a6a03fc2b380c50cfa048466482db1a62190403b84e103de34bc024818f01ba075445783fb0d02019c77383ff0906027c0b780db04d6257201ec0b30a82015c108803c80af031406c80df0a6a04e4168815480a30ecc05f404f87660552023cdbb016e36ec03c81d6808b3b646be88ae8083016c05440399d7219f46c04035812e02a41db8144800b001400a8047033a007c09a8dc50cf233ec0548145061a047200ac579006d001601b801f096201145248041006a3abc29a867d0cf619e431085850af2011c0028015090e39443188d3111a610ac07080d5066e040413588bd031e0c3c29240058a1a121c0028038806b121c467804f0af200d2027c51502223542020ca49006e007c02780410cd232c42bc8dd1008d0106054848700a214d466e83b911ee02d4020405180a223ba027c04f14920114243843b12ae00e40234051815234f412988d8809f013c0b188ec809f2924022801f19ba19f4320804f199a10740b18184809f292400f8cdd0cf2161433e8641006e013c484828f083a03ac1d380a90456147c469404f9dae34f405482531091011605483b90782238a020c579008d00de01080f10409007e054819b077223a2009c5790025005611580a88027004c0b188fa8027011c25784870152058c46d82531ca100460a3823302c900260048010801f15dc007800b1165003e2bb80a90032003c00983650ffa073c444816d039612bc2f54013801200442bc8577001e003400c8095026200540548579001a3b6433f85bd0cfa174c6b7825100e2069c079813b02d20e741ea8ae0801f003c2bc800d0aee0102007c0090022131c0298009002215e409880a91ade042429d846908fa14040f88dbb0cc60c0c1e5831b1bfa033403780bb070d002e08f800b001e22da005c00b003e202a005c4c700890026004800b0af60322005c0090016011400488b30012047c00c80591ca619bc3108013116e14341b38037001607d444788a5076a00144324045809e02e2009c00903ed003e2bc8a3080130d9c00980190012064c02c8049035614d404c80e90cb202742bc83c900e5002600c800900b202a407d816c8013004c005801906ce01240d58d2f008a35bc08481c30a5615dc0aa84af0a7a14d4054809919ea19f431880e9035e196404e80a302ba15e40068009083a3394073813107920c0a004c485042214ac0c48dd9061e05640e480ef0012003c0a04049842214f401ec099046900762558d55007a0072009c3670092002c0098131004602646b784ab00a225741ab802e80a30f3c03580ad196e07b2024c0130a6a006407484bd0ac619e465d8059017a35b40dd80650af60552009c00d002601240348194809314d400c80e9097a158c33d86210016012402c8193017a01940aa40499a5e0124020c04102a90126015840b0089004e29a801901d212f42b1867900160d9c0248137002501260548535003203a425e85630cf232ec0058367034e074c673801380b2004c0f7401780920652005c00b0af6005a005c051002e0f4400c80a1039e015c0cf815102aa072c0368159011201ec0ae82bf07860cec323862d025204ac1f4800a80f73abc33e84af1a2e0114054836501aa15e40ca406d859e008a02bc051014201b400c4051802e38cc00b8579101622dc00fc0a701d1005e00f801700ae047c00f815500a200647578679197619f42e983671bae016404c8071842214f411a81ab035101b6128808c80a3)) (q (ReplayFast.packedGroup 4 0x6410c8005026200541ef80e9002e121c003800b03a6011433c8cbb095e000c10880230cae1ff44458d2f048a2212011c007002e121c00584af000608641cc84eb09ce00e405080230572070c255810905ce0244049803b0099005e00c8009001e15e40ca811f02da14b400b80051bba069c074815d043a14fa010c131002b00140108015060611a4013847b1b763a0c65b82e6804f0c0c721807500450086002802702a6038c0104027804e011c0044027804204ec00a802707c60e0c17c8cb6804f0e6400a40219ade001a00ac021002a04640024021802a0082007c007001e0862010c00900a6001a00ac0050606008465b800500422c0c57282fd02e600fc00a81a7009e0eec08a4021844e0bf4572401f800a05846dd8580802b003c003c131000e0054002801f1bde011c008401f837a0052003c007002a012401581b6800f00540028021000e053c1e5801b079d001e00a80290042021c002814f076e007c01381b7079208640b98acd000e04140f9804a804f0054002802903c600841db801f029e0ee4176808707a20cac0eb81bd1de236ec6f7826b060a114c0ec857907ba055c030820100fa315c5d584fd01c20a7c01880431972009a015c3b3005300a422080ae80530964125813c80430014090812300b609644c3401f810a) (q (ReplayFast.packedGroup 3 0x1240f7821b00360f7c1ee8099026200140eb8dbb003e04fc229801100660c940a584fd060a315c02181c1053e00941114001800e0004010813107920bfc29e805c800300040104003800a002c08f800f02d6000c0038051003200240988195039e069c0b680150a5a004c0ae83c5001a0ebc0ac805700c6014c71c866280273a8429f867909da35ca007c0030092001c004800b026200546b7816d001a0f2c1d7815901da07cc00e400b8016000c009800300a2003c1e88007003204c444580151afa0f2c33e86791a620ce41dd87fd10ae07bc6978069031e3aec442400f911e002e00180490079000e004800f0af2) (ReplayFast.packedGroup 0 0x6001c01080010af2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19239 : (runProg 6 (evenMask 217) (s19239,get4 s19239 0) p19239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19239 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4762 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1189,Z5748,Z1189,Z1189⟩,⟨Z2585,(R Z7080 u80 80),Z2585,Z2585⟩,Z3641⟩,⟨⟨Z228,(R (R Z4875 u78 78) u127 127),Z228,Z228⟩,⟨Z1787,(R Z6042 u80 80),Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R (R (R Z7450 u47 47) u80 80) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3886⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5035 u79 79) u109 109) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z2023,(R (R Z6338 u47 47) u80 80),Z2023,Z2023⟩,(R u121 Z2940 121),Z4174⟩,⟨⟨(R Z783 u32 32),(R Z5310 u87 87),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2236,(R (R Z6783 u80 80) u94 94),Z2236,Z2236⟩,Z3319,(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4781 u78 78) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1302,Z5838,Z1302,Z1302⟩,⟨Z2668,Z7186,Z2668,Z2668⟩,Z3732⟩,⟨⟨Z295,(R Z4891 u78 78),Z295,Z295⟩,⟨(R u4 Z1837 4),(R Z6122 u88 88),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),(R (R Z7679 u47 47) u88 88),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z3996 u78 78) u93 93)⟩,⟨⟨Z602,(R Z5074 u93 93),Z602,Z602⟩,⟨Z2052,(R (R Z6450 u88 88) u92 92),Z2052,Z2052⟩,(R u121 Z2977 121),Z4266⟩,⟨⟨Z911,(R Z5407 u127 127),Z911,Z911⟩,⟨Z2276,(R Z6907 u94 94),Z2276,Z2276⟩,Z3378,Z4656⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4817 u78 78) u93 93),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1470 u31 31),(R Z5862 u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2704,(R Z7246 u92 92),Z2704,Z2704⟩,Z3789⟩,⟨⟨(R u4 Z347 4),(R Z4919 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u53 Z1888 53),Z6206,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2833 117),(R Z4031 u78 78)⟩,⟨⟨Z657,(R Z5182 u127 127),Z657,Z657⟩,⟨Z2081,(R Z6546 u94 94),Z2081,Z2081⟩,(R u121 (R u91 Z3040 91) 121),Z4472⟩,⟨⟨(R u4 Z987 4),(R Z5568 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z2368 46),(R (R Z6936 u80 80) u94 94),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3470,Z4714⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4846 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u1 Z1666 1),Z5974,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2735 53),(R (R Z7350 u47 47) u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩,⟨⟨Z436,(R (R Z4977 u79 79) u93 93),Z436,Z436⟩,⟨(R Z1971 u110 110),Z6276,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2918 57),(R (R Z4056 u79 79) u87 87)⟩,⟨⟨Z706,(R (R Z5260 u87 87) u109 109),Z706,Z706⟩,⟨(R u106 Z2186 106),(R Z6680 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R Z3209 u94 94) u110 110),(R Z4524 u109 109)⟩,⟨⟨Z1090,(R Z5685 u109 109),Z1090,Z1090⟩,⟨(R u128 Z2497 128),(R Z7038 u80 80),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3568,(R (R Z4740 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4766 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,Z5812,Z1235,Z1235⟩,⟨Z2610,(R Z7131 u94 94),Z2610,Z2610⟩,Z3684⟩,⟨⟨Z253,(R (R Z4879 u78 78) u109 109),Z253,Z253⟩,⟨Z1814,(R Z6054 u88 88),Z1814,Z1814⟩,⟨(R u53 Z2756 53),(R (R Z7501 u88 88) u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3954⟩,⟨⟨(R u4 Z554 4),(R Z5042 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z2027,(R Z6358 u92 92),Z2027,Z2027⟩,(R u121 Z2945 121),Z4184⟩,⟨⟨(R u1 Z825 1),(R Z5333 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2240,(R Z6803 u47 47),Z2240,Z2240⟩,Z3339,(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4787 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5843,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2675,(R Z7194 u80 80),Z2675,Z2675⟩,Z3739⟩,⟨⟨Z304,(R Z4895 u78 78),Z304,Z304⟩,⟨(R u68 Z1853 68),Z6142,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R (R Z7730 u47 47) u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4015 u78 78)⟩,⟨⟨Z618,(R Z5087 u127 127),Z618,Z618⟩,⟨Z2056,(R Z6470 u88 88),Z2056,Z2056⟩,(R u121 Z2981 121),Z4302⟩,⟨⟨Z916,Z5415,Z916,Z916⟩,⟨(R u106 Z2284 106),(R Z6914 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3412,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4821 u78 78) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1505,(R Z5867 u127 127),Z1505,Z1505⟩,⟨Z2713,(R Z7280 u47 47),Z2713,Z2713⟩,Z3806⟩,⟨⟨(R u68 Z361 68),(R (R Z4935 u79 79) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u117 Z1907 117),Z6226,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2875,(R Z4036 u78 78)⟩,⟨⟨(R u46 Z661 46),(R Z5192 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u57 Z2102 57),Z6610,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3073 u64 64),Z4486⟩,⟨⟨(R u68 Z1006 68),(R Z5582 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6941 u80 80),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3495,(R Z4719 u127 127)⟩⟩,⟨⟨⟨Z175,(R Z4852 u78 78),Z175,Z175⟩,⟨Z1706,(R Z5990 u94 94),Z1706,Z1706⟩,⟨(R u117 Z2739 117),(R Z7360 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3873⟩,⟨⟨(R Z464 u42 42),(R (R Z5004 u79 79) u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1975 u110 110),(R Z6294 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2926 57),(R Z4096 u79 79)⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R (R Z5285 u87 87) u109 109),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z2191,Z6732,Z2191,Z2191⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),Z4544⟩,⟨⟨Z1108,(R Z5692 u127 127),Z1108,Z1108⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7053 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3586,(R (R Z4747 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4772 u78 78) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5822 u109 109) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2634,(R Z7173 u80 80),Z2634,Z2634⟩,Z3694⟩,⟨⟨Z264,(R Z4883 u78 78),Z264,Z264⟩,⟨(R u4 Z1822 4),Z6082,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z7520 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u4 Z561 4),(R Z5049 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2032,Z6378,Z2032,Z2032⟩,(R u57 Z2950 57),(R Z4210 u87 87)⟩,⟨⟨Z882,(R Z5355 u109 109),Z882,Z882⟩,⟨Z2252,Z6884,Z2252,Z2252⟩,Z3353,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4792 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5850,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2681,(R (R Z7199 u47 47) u80 80),Z2681,Z2681⟩,Z3756⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4899 u78 78),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2809 53),(R Z4021 u78 78)⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R Z5113 u93 93),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2067,(R (R Z6494 u92 92) u94 94),Z2067,Z2067⟩,(R u57 Z3002 57),(R Z4374 u93 93)⟩,⟨⟨Z970,(R (R Z5559 u93 93) u109 109),Z970,Z970⟩,⟨(R u46 Z2351 46),(R Z6922 u94 94),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3418,Z4682⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1509,(R Z5872 u127 127),Z1509,Z1509⟩,⟨Z2717,(R Z7299 u80 80),Z2717,Z2717⟩,Z3827⟩,⟨⟨(R u1 Z389 1),(R Z4945 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1931,(R Z6254 u94 94),Z1931,Z1931⟩,(R Z2883 u64 64),(R Z4041 u78 78)⟩,⟨⟨(R u46 Z665 46),(R (R Z5223 u87 87) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u121 Z2123 121),Z6634,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3102 u92 92),Z4496⟩,⟨⟨(R u53 Z1036 53),(R (R Z5586 u93 93) u127 127),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2454,(R Z6976 u88 88),Z2454,Z2454⟩,Z3536,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4857 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u106 Z1749 106),Z6010,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2743 117),(R (R Z7428 u80 80) u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3877⟩,⟨⟨(R Z487 u78 78),(R Z5026 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1984,(R (R Z6310 u80 80) u94 94),Z1984,Z1984⟩,(R u121 Z2930 121),(R Z4116 u79 79)⟩,⟨⟨Z760,(R (R Z5290 u87 87) u109 109),Z760,Z760⟩,⟨Z2216,Z6766,Z2216,Z2216⟩,(R u128 (R u96 Z3305 96) 128),Z4594⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z5698,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7063,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595,(R (R Z4751 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4777 u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5834 u109 109) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2661,Z7180,Z2661,Z2661⟩,Z3725⟩,⟨⟨(R Z279 u78 78),(R Z4887 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u4 Z1831 4),Z6102,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),(R Z7586 u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z3987 u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z5056 u79 79) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2040,Z6422,Z2040,Z2040⟩,(R u121 Z2973 121),(R Z4238 u87 87)⟩,⟨⟨Z899,Z5399,Z899,Z899⟩,⟨(R u106 Z2269 106),(R Z6898 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3372,Z4650⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4797 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5858,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2693,(R Z7212 u47 47),Z2693,Z2693⟩,Z3778⟩,⟨⟨(R u4 Z340 4),(R (R Z4903 u78 78) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1871,(R Z6176 u80 80),Z1871,Z1871⟩,(R u53 Z2819 53),(R Z4026 u78 78)⟩,⟨⟨Z653,Z5172,Z653,Z653⟩,⟨Z2072,(R Z6514 u92 92),Z2072,Z2072⟩,(R u121 Z3027 121),(R Z4406 u93 93)⟩,⟨⟨(R u4 Z980 4),(R (R Z5564 u93 93) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z2358 46),(R Z6929 u47 47),(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3428,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4842 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1519,Z5966,Z1519,Z1519⟩,⟨(R u53 Z2725 53),(R (R Z7304 u47 47) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3837⟩,⟨⟨(R u65 Z418 65),(R (R Z4970 u79 79) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1954,Z6268,Z1954,Z1954⟩,(R Z2908 u88 88),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨Z669,(R (R Z5231 u87 87) u93 93),Z669,Z669⟩,⟨(R u106 Z2178 106),(R Z6662 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 (R u53 Z3123 53) 57),Z4506⟩,⟨⟨(R u117 Z1059 117),Z5673,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2472,(R Z6996 u94 94),Z2472,Z2472⟩,Z3547,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4870 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R (R (R Z7441 u47 47) u80 80) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3882⟩,⟨⟨(R Z514 u27 27),(R (R Z5031 u79 79) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z2010,(R Z6325 u80 80),Z2010,Z2010⟩,(R u121 Z2935 121),(R Z4134 u93 93)⟩,⟨⟨(R Z779 u32 32),(R Z5303 u87 87),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2224,Z6773,Z2224,Z2224⟩,(R u128 (R u96 Z3309 96) 128),Z4616⟩,⟨⟨(R Z1151 u31 31),(R Z5707 u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2581,(R Z7075 u80 80),Z2581,Z2581⟩,Z3620,(R Z4757 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4763 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1192,Z5750,Z1192,Z1192⟩,⟨Z2602,(R Z7092 u47 47),Z2602,Z2602⟩,Z3642⟩,⟨⟨Z248,(R (R Z4876 u78 78) u109 109),Z248,Z248⟩,⟨Z1789,(R Z6044 u80 80),Z1789,Z1789⟩,⟨Z2753,(R (R Z7471 u47 47) u80 80),Z2753,Z2753⟩,(R Z3894 u78 78)⟩,⟨⟨Z546,(R Z5038 u79 79),Z546,Z546⟩,⟨Z2024,(R (R Z6340 u47 47) u80 80),Z2024,Z2024⟩,(R u121 Z2942 121),Z4175⟩,⟨⟨(R Z784 u32 32),(R (R Z5311 u87 87) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2237,(R Z6787 u80 80),Z2237,Z2237⟩,Z3321,(R Z4629 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4782 u78 78) u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1305,Z5839,Z1305,Z1305⟩,⟨Z2669,(R (R Z7190 u80 80) u88 88),Z2669,Z2669⟩,Z3735⟩,⟨⟨Z301,(R Z4892 u78 78),Z301,Z301⟩,⟨(R u4 Z1838 4),(R Z6126 u92 92),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R (R Z7695 u92 92) u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4004 u78 78)⟩,⟨⟨Z603,Z5081,Z603,Z603⟩,⟨Z2053,(R (R Z6454 u88 88) u94 94),Z2053,Z2053⟩,(R u121 (R u106 Z2978 106) 121),(R Z4282 u109 109)⟩,⟨⟨Z913,Z5410,Z913,Z913⟩,⟨Z2278,Z6909,Z2278,Z2278⟩,Z3380,Z4660⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1471 u31 31),Z5864,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2705,(R Z7251 u94 94),Z2705,Z2705⟩,Z3799⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4929 u79 79) u87 87) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u53 Z1891 53),Z6210,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2835 117),(R Z4032 u78 78)⟩,⟨⟨Z658,Z5188,Z658,Z658⟩,⟨Z2082,(R Z6562 u94 94),Z2082,Z2082⟩,(R u121 (R u91 Z3041 91) 121),Z4478⟩,⟨⟨(R u4 Z989 4),(R Z5570 u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 (R Z2374 u42 42) 46),(R Z6938 u80 80),(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,Z3471,Z4716⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4847 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u1 Z1674 1),Z5978,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2736 53),(R Z7356 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨Z440,(R (R Z4994 u79 79) u109 109),Z440,Z440⟩,⟨(R Z1972 u110 110),(R Z6282 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2920 57),(R Z4060 u79 79)⟩,⟨⟨Z707,(R Z5266 u87 87),Z707,Z707⟩,⟨(R (R u106 Z2187 106) u110 110),Z6682,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R (R Z3232 u47 47) u64 64),Z4528⟩,⟨⟨Z1098,(R (R Z5686 u109 109) u127 127),Z1098,Z1098⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7042 u92 92),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3582,(R (R (R Z4743 u78 78) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4767 u78 78) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),Z5814,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2611,(R Z7135 u94 94),Z2611,Z2611⟩,Z3689⟩,⟨⟨Z254,(R (R Z4880 u78 78) u109 109),Z254,Z254⟩,⟨Z1815,(R Z6058 u92 92),Z1815,Z1815⟩,⟨(R u53 Z2757 53),(R (R Z7502 u88 88) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3958⟩,⟨⟨(R u4 Z555 4),(R Z5044 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2028,(R Z6362 u94 94),Z2028,Z2028⟩,Z2946,(R Z4186 u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5336 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2242,(R Z6842 u94 94),Z2242,Z2242⟩,Z3341,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4788 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5845,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2677,(R Z7195 u80 80),Z2677,Z2677⟩,Z3741⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4896 u78 78),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u68 Z1854 68),Z6146,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R Z7754 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4017 u78 78) u109 109)⟩,⟨⟨Z619,(R Z5108 u93 93),Z619,Z619⟩,⟨Z2058,(R Z6474 u88 88),Z2058,Z2058⟩,(R u121 (R u106 Z2982 106) 121),Z4306⟩,⟨⟨Z917,(R Z5417 u127 127),Z917,Z917⟩,⟨Z2293,(R Z6917 u80 80),Z2293,Z2293⟩,Z3413,Z4676⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4822 u78 78) u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1506,(R Z5868 u127 127),Z1506,Z1506⟩,⟨Z2714,(R (R Z7295 u80 80) u88 88),Z2714,Z2714⟩,Z3809⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4936 u79 79) u87 87) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u117 Z1909 117),(R Z6234 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2878,(R Z4038 u78 78)⟩,⟨⟨(R u46 Z662 46),(R (R Z5194 u87 87) u93 93),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6618 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3074 u64 64),Z4488⟩,⟨⟨(R u68 Z1012 68),(R (R Z5583 u93 93) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z6943 u47 47) u80 80),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3501,Z4721⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4853 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u117 Z2740 117),(R Z7389 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3874⟩,⟨⟨(R Z466 u42 42),(R Z5010 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1976 u110 110),(R Z6298 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2927 57),(R Z4104 u79 79)⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z5286 u87 87) u109 109),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z2198,(R Z6733 u80 80),Z2198,Z2198⟩,(R (R Z3237 u31 31) u47 47),Z4548⟩,⟨⟨(R (R Z1123 u88 88) u94 94),Z5693,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7058 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3589,(R (R Z4748 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4773 u78 78) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1270 121),(R (R Z5827 u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2635,(R Z7176 u88 88),Z2635,Z2635⟩,Z3696⟩,⟨⟨Z270,(R Z4884 u78 78),Z270,Z270⟩,⟨(R u4 Z1825 4),(R Z6090 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z7529 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R u4 Z563 4),(R Z5052 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2033,Z6382,Z2033,Z2033⟩,(R u57 Z2951 57),(R (R Z4222 u87 87) u109 109)⟩,⟨⟨Z885,Z5361,Z885,Z885⟩,⟨(R Z2264 u42 42),Z6885,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3355,(R (R Z4645 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4793 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5852 u127 127),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2683,(R Z7200 u80 80),Z2683,Z2683⟩,Z3763⟩,⟨⟨Z334,(R (R Z4900 u78 78) u127 127),Z334,Z334⟩,⟨(R u68 Z1862 68),Z6170,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2810 53),(R Z4023 u78 78)⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z5114 u93 93) u127 127),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2068,(R Z6502 u92 92),Z2068,Z2068⟩,(R u57 Z3010 57),(R Z4377 u93 93)⟩,⟨⟨(R u4 Z973 4),(R (R Z5561 u93 93) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z2352 46),Z6924,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3422,Z4685⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4838 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1510,Z5954,Z1510,Z1510⟩,⟨Z2718,(R Z7300 u80 80),Z2718,Z2718⟩,Z3828⟩,⟨⟨(R u1 Z392 1),(R Z4946 u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u46 Z1935 46),(R Z6256 u94 94),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u128 Z2890 128),(R Z4042 u78 78)⟩,⟨⟨Z666,(R (R (R Z5227 u87 87) u93 93) u109 109),Z666,Z666⟩,⟨(R u121 Z2125 121),(R Z6642 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3110 53) 57),Z4498⟩,⟨⟨(R u53 Z1038 53),(R Z5655 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z2465 46),(R Z6977 u88 88),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3540,(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4858 u78 78) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u106 Z1752 106),(R Z6018 u47 47),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2744 117),(R (R (R Z7431 u47 47) u80 80) u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3879⟩,⟨⟨Z493,(R Z5027 u79 79),Z493,Z493⟩,⟨(R Z2001 u47 47),(R (R Z6312 u80 80) u94 94),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2932 121),(R (R Z4118 u79 79) u127 127)⟩,⟨⟨Z762,(R (R (R Z5291 u87 87) u109 109) u127 127),Z762,Z762⟩,⟨Z2220,(R Z6767 u88 88),Z2220,Z2220⟩,(R u128 (R u96 Z3306 96) 128),Z4596⟩,⟨⟨(R Z1127 u94 94),Z5699,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7065 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596,(R Z4752 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4778 u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1288,(R Z5835 u109 109),Z1288,Z1288⟩,⟨Z2665,Z7181,Z2665,Z2665⟩,Z3727⟩,⟨⟨(R Z280 u78 78),(R (R Z4888 u78 78) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u4 Z1833 4),Z6106,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R Z7624 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u68 Z581 68),(R (R Z5059 u87 87) u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2044,Z6426,Z2044,Z2044⟩,(R u121 Z2974 121),(R Z4246 u87 87)⟩,⟨⟨Z901,Z5400,Z901,Z901⟩,⟨(R u106 Z2270 106),(R Z6902 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3373,Z4652⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4798 u78 78) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5859 u127 127),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2694,(R Z7236 u88 88),Z2694,Z2694⟩,Z3780⟩,⟨⟨(R u4 Z341 4),(R (R Z4904 u79 79) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u53 Z1874 53),Z6178,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2820 53),(R Z4027 u78 78)⟩,⟨⟨Z654,Z5174,Z654,Z654⟩,⟨Z2077,(R (R Z6522 u47 47) u92 92),Z2077,Z2077⟩,(R u121 Z3028 121),(R Z4414 u93 93)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z2362 46),Z6930,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3462,Z4695⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4843 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1520,Z5968,Z1520,Z1520⟩,⟨(R u53 Z2728 53),(R Z7305 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3854⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4971 u79 79) u93 93) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1962,Z6270,Z1962,Z1962⟩,(R u57 Z2914 57),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u46 Z670 46),(R (R Z5233 u87 87) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6664 u47 47),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u121 (R u117 Z3136 117) 121),Z4508⟩,⟨⟨Z1076,Z5678,Z1076,Z1076⟩,⟨Z2485,(R Z7024 u47 47),Z2485,Z2485⟩,Z3548,(R (R (R Z4734 u78 78) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4872 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1771,Z6036,Z1771,Z1771⟩,⟨(R u117 Z2749 117),(R (R Z7442 u80 80) u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3883⟩,⟨⟨Z515,(R (R Z5032 u79 79) u109 109),Z515,Z515⟩,⟨Z2012,(R Z6326 u80 80),Z2012,Z2012⟩,(R u121 Z2936 121),(R Z4158 u109 109)⟩,⟨⟨Z780,(R Z5305 u87 87),Z780,Z780⟩,⟨Z2226,(R Z6776 u47 47),Z2226,Z2226⟩,(R u128 (R u96 Z3310 96) 128),(R Z4622 u109 109)⟩,⟨⟨(R Z1153 u31 31),(R Z5726 u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2582,(R Z7076 u80 80),Z2582,Z2582⟩,Z3632,(R Z4759 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4764 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1203 u32 32),(R Z5752 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2607,Z7093,Z2607,Z2607⟩,Z3651⟩,⟨⟨Z249,(R (R Z4877 u78 78) u109 109),Z249,Z249⟩,⟨Z1802,Z6046,Z1802,Z1802⟩,⟨(R u53 Z2754 53),(R (R Z7476 u47 47) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3930⟩,⟨⟨(R u4 Z548 4),(R Z5040 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z2025,(R Z6342 u80 80),Z2025,Z2025⟩,(R u121 Z2943 121),Z4178⟩,⟨⟨(R u1 Z814 1),(R (R Z5312 u87 87) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2238,(R (R Z6790 u47 47) u80 80),Z2238,Z2238⟩,Z3331,(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1313,Z5841,Z1313,Z1313⟩,⟨Z2670,(R (R Z7191 u80 80) u92 92),Z2670,Z2670⟩,Z3737⟩,⟨⟨Z302,(R (R Z4893 u78 78) u127 127),Z302,Z302⟩,⟨(R u68 Z1848 68),(R Z6130 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),(R (R Z7709 u47 47) u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4008 u78 78)⟩,⟨⟨Z609,Z5084,Z609,Z609⟩,⟨Z2054,(R Z6462 u88 88),Z2054,Z2054⟩,(R u121 Z2979 121),Z4290⟩,⟨⟨Z914,Z5413,Z914,Z914⟩,⟨(R u106 Z2279 106),Z6910,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3382,Z4666⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4819 u78 78) u93 93),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1472,(R Z5865 u127 127),Z1472,Z1472⟩,⟨Z2706,(R Z7255 u94 94),Z2706,Z2706⟩,Z3801⟩,⟨⟨(R u4 Z352 4),(R (R Z4933 u79 79) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u117 Z1900 117),Z6214,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2844 117),(R Z4034 u78 78)⟩,⟨⟨(R u46 Z659 46),(R Z5189 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3052,(R Z4482 u109 109)⟩,⟨⟨(R u4 Z990 4),(R (R Z5576 u93 93) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2432,(R Z6939 u80 80),Z2432,Z2432⟩,Z3472,(R Z4717 u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4848 u78 78) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u65 Z1689 65),(R Z5982 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2737 117),(R Z7357 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩,⟨⟨Z461,(R Z4995 u79 79),Z461,Z461⟩,⟨Z1973,(R Z6284 u47 47),Z1973,Z1973⟩,(R u57 Z2921 57),(R (R Z4068 u79 79) u93 93)⟩,⟨⟨Z710,(R (R Z5277 u87 87) u109 109),Z710,Z710⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6702 u47 47),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R (R Z3233 u31 31) u64 64),Z4532⟩,⟨⟨Z1100,Z5690,Z1100,Z1100⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7043 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3583,(R (R Z4744 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4768 u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1253 57),(R Z5820 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2613,(R Z7149 u47 47),Z2613,Z2613⟩,Z3691⟩,⟨⟨Z257,(R (R Z4881 u78 78) u109 109),Z257,Z257⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R (R Z7509 u47 47) u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R u4 Z557 4),(R Z5045 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2029,Z6370,Z2029,Z2029⟩,(R u57 Z2947 57),(R Z4190 u87 87)⟩,⟨⟨(R u65 Z845 65),(R Z5338 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2248,(R Z6860 u47 47),Z2248,Z2248⟩,Z3351,(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4790 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5846 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2678,(R Z7196 u80 80),Z2678,Z2678⟩,Z3745⟩,⟨⟨(R Z329 u79 79),(R (R Z4897 u78 78) u127 127),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u68 Z1857 68),Z6150,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),(R (R Z7760 u47 47) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z5111 u93 93),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2059,(R (R Z6482 u47 47) u88 88),Z2059,Z2059⟩,(R u57 Z3000 57),Z4308⟩,⟨⟨(R Z938 u27 27),(R (R Z5524 u93 93) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2321 u47 47),(R Z6920 u88 88),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3415,Z4678⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4823 u78 78) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1507,Z5869,Z1507,Z1507⟩,⟨Z2715,(R (R Z7296 u80 80) u92 92),Z2715,Z2715⟩,Z3823⟩,⟨⟨(R u68 Z373 68),(R (R Z4938 u79 79) u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u117 Z1913 117),(R Z6236 u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2880 u64 64),(R Z4039 u78 78)⟩,⟨⟨Z663,(R (R Z5200 u87 87) u109 109),Z663,Z663⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6622,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3075 u64 64),Z4490⟩,⟨⟨(R u53 Z1027 53),(R Z5584 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6944 u80 80),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3531,Z4722⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4854 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1734 u42 42),Z6002,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7409 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3875⟩,⟨⟨(R u106 Z476 106),(R (R Z5021 u79 79) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1977,(R (R Z6302 u80 80) u88 88),Z1977,Z1977⟩,(R u57 Z2928 57),(R Z4113 u79 79)⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R (R Z5288 u87 87) u109 109),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R Z2210 u47 47),(R Z6738 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u128 Z3302 128),(R Z4590 u109 109)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),Z5694,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7061,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591,(R (R Z4749 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4775 u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1271 121),(R Z5832 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2649,(R Z7177 u92 92),Z2649,Z2649⟩,Z3719⟩,⟨⟨(R Z275 u78 78),(R Z4885 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u4 Z1827 4),(R Z6092 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R (R Z7567 u88 88) u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3985 u78 78)⟩,⟨⟨(R u4 Z564 4),(R (R Z5053 u79 79) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2036,Z6394,Z2036,Z2036⟩,(R u57 Z2953 57),(R (R Z4224 u87 87) u109 109)⟩,⟨⟨Z895,(R Z5394 u109 109),Z895,Z895⟩,⟨(R Z2266 u42 42),(R Z6886 u80 80),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3357,(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4795 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5855,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2684,(R Z7204 u92 92),Z2684,Z2684⟩,Z3775⟩,⟨⟨(R u4 Z335 4),(R Z4901 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u68 Z1863 68),Z6172,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2817 53),(R Z4024 u78 78)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5166 u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z2070,(R Z6506 u92 92),Z2070,Z2070⟩,(R u57 Z3011 57),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u4 Z976 4),(R (R Z5562 u93 93) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z2356 46),Z6925,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3424,Z4686⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4840 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1517,Z5958,Z1517,Z1517⟩,⟨(R u53 Z2721 53),(R Z7301 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3829⟩,⟨⟨(R u1 Z398 1),(R Z4950 u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u46 Z1939 46),Z6262,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u128 Z2896 128),(R Z4043 u78 78)⟩,⟨⟨(R u46 Z667 46),(R (R Z5228 u87 87) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u106 Z2166 106),Z6646,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 (R u53 Z3116 53) 57),Z4502⟩,⟨⟨(R u53 Z1039 53),Z5661,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u46 Z2467 46),(R Z6980 u88 88),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3543,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4868 u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u106 Z1755 106),Z6022,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2745 117),(R (R Z7432 u80 80) u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3880⟩,⟨⟨Z500,(R (R Z5029 u79 79) u109 109),Z500,Z500⟩,⟨(R Z2003 u47 47),(R Z6318 u80 80),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2933 121),(R (R Z4120 u79 79) u127 127)⟩,⟨⟨Z767,(R Z5294 u87 87),Z767,Z767⟩,⟨Z2221,(R Z6768 u92 92),Z2221,Z2221⟩,(R u128 Z3307 128),Z4598⟩,⟨⟨(R (R Z1128 u88 88) u94 94),Z5703,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2560,(R (R Z7071 u80 80) u92 92),Z2560,Z2560⟩,Z3603,(R (R Z4754 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4779 u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1299,(R (R Z5836 u109 109) u127 127),Z1299,Z1299⟩,⟨Z2666,Z7182,Z2666,Z2666⟩,Z3729⟩,⟨⟨Z281,(R Z4889 u78 78),Z281,Z281⟩,⟨(R u4 Z1834 4),(R Z6110 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2782 117),(R (R Z7641 u88 88) u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z3993 u78 78) u93 93)⟩,⟨⟨(R u68 Z587 68),(R Z5071 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2047,Z6430,Z2047,Z2047⟩,(R u121 (R u106 Z2975 106) 121),(R Z4248 u87 87)⟩,⟨⟨Z905,Z5401,Z905,Z905⟩,⟨(R u106 Z2271 106),(R Z6905 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3375,Z4653⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4814 u78 78) u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1420 u32 32),Z5860,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2697,(R (R Z7238 u92 92) u94 94),Z2697,Z2697⟩,Z3784⟩,⟨⟨(R u4 Z345 4),(R Z4905 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u53 Z1879 53),(R Z6190 u92 92),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2821 53),(R Z4028 u78 78)⟩,⟨⟨Z655,Z5176,Z655,Z655⟩,⟨Z2078,(R Z6526 u92 92),Z2078,Z2078⟩,(R u121 (R u91 Z3029 91) 121),(R Z4416 u93 93)⟩,⟨⟨(R u4 Z984 4),(R Z5566 u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u46 Z2363 46),(R (R Z6934 u80 80) u88 88),(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3465,Z4701⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4844 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1521 u32 32),(R Z5970 u80 80),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u53 Z2729 53),Z7330,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩,⟨⟨(R u65 Z422 65),(R (R Z4972 u79 79) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,(R u57 Z2916 57),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u46 Z671 46),(R (R Z5250 u87 87) u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6666,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3158,(R Z4510 u127 127)⟩,⟨⟨Z1087,(R Z5680 u109 109),Z1087,Z1087⟩,⟨(R u128 Z2486 128),(R Z7028 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3550,(R (R Z4735 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4873 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1773,Z6038,Z1773,Z1773⟩,⟨(R u117 Z2750 117),(R (R Z7447 u80 80) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3884⟩,⟨⟨(R Z517 u27 27),(R (R Z5033 u79 79) u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z2018,(R Z6328 u80 80),Z2018,Z2018⟩,(R u121 Z2937 121),Z4162⟩,⟨⟨(R Z781 u32 32),(R Z5308 u87 87),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z2232,(R (R Z6781 u80 80) u88 88),Z2232,Z2232⟩,(R u128 (R Z3311 u127 127) 128),(R Z4624 u109 109)⟩,⟨⟨(R Z1155 u31 31),(R Z5730 u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2583,(R Z7077 u80 80),Z2583,Z2583⟩,Z3635,(R (R Z4760 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4765 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1208 u32 32),(R Z5793 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2608,(R Z7126 u92 92),Z2608,Z2608⟩,Z3682⟩,⟨⟨Z250,(R (R Z4878 u78 78) u109 109),Z250,Z250⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨(R u53 Z2755 53),(R (R Z7480 u47 47) u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3950⟩,⟨⟨(R u4 Z551 4),(R (R Z5041 u79 79) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z2026,Z6350,Z2026,Z2026⟩,(R u121 Z2944 121),Z4182⟩,⟨⟨(R u1 Z823 1),(R (R Z5332 u93 93) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2239,(R Z6791 u80 80),Z2239,Z2239⟩,Z3337,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4785 u78 78) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1322,(R Z5842 u127 127),Z1322,Z1322⟩,⟨Z2671,(R (R Z7192 u80 80) u94 94),Z2671,Z2671⟩,Z3738⟩,⟨⟨Z303,(R Z4894 u78 78),Z303,Z303⟩,⟨(R u68 Z1851 68),Z6138,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R (R Z7724 u47 47) u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4013 u78 78)⟩,⟨⟨Z615,Z5086,Z615,Z615⟩,⟨Z2055,(R Z6466 u88 88),Z2055,Z2055⟩,(R u121 (R u106 Z2980 106) 121),Z4298⟩,⟨⟨Z915,(R Z5414 u127 127),Z915,Z915⟩,⟨(R u106 Z2280 106),Z6911,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3390,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4820 u78 78) u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1473 u31 31),Z5866,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2707,(R Z7275 u47 47),Z2707,Z2707⟩,Z3803⟩,⟨⟨(R u4 Z353 4),(R (R Z4934 u79 79) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u117 Z1903 117),(R Z6222 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2859,(R Z4035 u78 78)⟩,⟨⟨Z660,Z5190,Z660,Z660⟩,⟨(R u57 Z2100 57),Z6606,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3072,(R Z4484 u109 109)⟩,⟨⟨(R u68 Z999 68),(R Z5579 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6940 u80 80),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3475,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4851 u78 78) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u65 Z1703 65),(R Z5986 u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2738 117),(R (R Z7359 u47 47) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩,⟨⟨(R Z462 u42 42),(R Z5000 u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1974 u110 110),Z6286,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2922 57),(R (R Z4092 u79 79) u109 109)⟩,⟨⟨Z716,(R Z5283 u87 87),Z716,Z716⟩,⟨Z2189,Z6715,Z2189,Z2189⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),Z4540⟩,⟨⟨Z1101,Z5691,Z1101,Z1101⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7048,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585,(R (R Z4745 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1254 57),(R Z5821 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2623,Z7161,Z2623,Z2623⟩,Z3692⟩,⟨⟨Z258,(R (R (R Z4882 u78 78) u109 109) u127 127),Z258,Z258⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z7510 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3979 u78 78)⟩,⟨⟨(R u4 Z560 4),(R Z5048 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,(R u57 Z2948 57),(R Z4206 u87 87)⟩,⟨⟨Z864,(R (R Z5339 u93 93) u127 127),Z864,Z864⟩,⟨Z2250,(R Z6875 u47 47),Z2250,Z2250⟩,Z3352,(R Z4640 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z4791 u78 78) u109 109),Z88,Z88⟩,⟨(R Z1338 u92 92),Z5848,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2679,(R Z7197 u80 80),Z2679,Z2679⟩,Z3746⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4898 u78 78),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u68 Z1859 68),(R Z6158 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z7834 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5112 u93 93),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2060,(R Z6486 u88 88),Z2060,Z2060⟩,(R u57 Z3001 57),(R Z4310 u127 127)⟩,⟨⟨(R Z966 u87 87),(R Z5530 u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u46 Z2350 46),(R Z6921 u92 92),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3417,Z4679⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4824 u78 78) u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1508,(R Z5871 u127 127),Z1508,Z1508⟩,⟨Z2716,(R (R Z7297 u80 80) u94 94),Z2716,Z2716⟩,Z3826⟩,⟨⟨Z387,(R Z4943 u79 79),Z387,Z387⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,(R Z2881 u64 64),(R Z4040 u78 78)⟩,⟨⟨Z664,(R Z5206 u87 87),Z664,Z664⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6630,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u128 Z3095 128),Z4492⟩,⟨⟨(R u53 Z1032 53),(R (R Z5585 u93 93) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6956 u47 47),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3534,Z4724⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4855 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u106 Z1743 106),Z6006,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2742 117),(R (R Z7420 u47 47) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3876⟩,⟨⟨(R u106 Z482 106),(R Z5023 u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1978,(R (R Z6306 u80 80) u92 92),Z1978,Z1978⟩,(R u57 Z2929 57),(R Z4115 u79 79)⟩,⟨⟨Z759,(R (R Z5289 u87 87) u109 109),Z759,Z759⟩,⟨(R Z2212 u47 47),(R Z6764 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u128 (R u96 Z3303 96) 128),(R Z4592 u109 109)⟩,⟨⟨(R Z1125 u88 88),Z5695,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594,(R (R (R Z4750 u78 78) u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5833 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2660,(R Z7178 u94 94),Z2660,Z2660⟩,Z3722⟩,⟨⟨(R Z276 u78 78),(R Z4886 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z7576 u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z566 4),(R Z5054 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2038,(R Z6402 u88 88),Z2038,Z2038⟩,(R u57 Z2955 57),(R Z4228 u87 87)⟩,⟨⟨Z897,(R Z5395 u109 109),Z897,Z897⟩,⟨(R Z2268 u42 42),(R Z6891 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3359,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4796 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5856 u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2691,(R Z7205 u94 94),Z2691,Z2691⟩,Z3776⟩,⟨⟨(R u4 Z339 4),(R (R Z4902 u78 78) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u68 Z1864 68),(R Z6174 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2818 53),(R Z4025 u78 78)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5169 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z2071,(R Z6510 u92 92),Z2071,Z2071⟩,(R u57 Z3013 57),(R Z4398 u93 93)⟩,⟨⟨(R u4 Z978 4),(R (R Z5563 u93 93) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u46 Z2357 46),Z6926,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3425,Z4688⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4841 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1518,Z5962,Z1518,Z1518⟩,⟨(R u53 Z2724 53),(R Z7302 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩,⟨⟨(R u65 Z415 65),(R (R Z4951 u79 79) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u46 Z1942 46),Z6266,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u128 Z2902 128),(R Z4044 u78 78)⟩,⟨⟨(R u46 Z668 46),(R (R Z5229 u87 87) u93 93),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u106 Z2177 106),Z6654,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 (R u53 Z3122 53) 57),Z4504⟩,⟨⟨(R u117 Z1056 117),(R Z5672 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z2469 46),(R Z6995 u94 94),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3546,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4869 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R (R Z7439 u80 80) u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3881⟩,⟨⟨Z506,(R (R Z5030 u79 79) u109 109),Z506,Z506⟩,⟨Z2008,(R Z6322 u80 80),Z2008,Z2008⟩,(R u121 Z2934 121),Z4126⟩,⟨⟨Z771,(R Z5301 u87 87),Z771,Z771⟩,⟨Z2222,(R Z6769 u94 94),Z2222,Z2222⟩,(R u128 (R u96 Z3308 96) 128),Z4614⟩,⟨⟨Z1135,Z5705,Z1135,Z1135⟩,⟨Z2576,(R (R Z7072 u80 80) u94 94),Z2576,Z2576⟩,Z3613,(R Z4756 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4780 u78 78) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1300,(R (R Z5837 u109 109) u127 127),Z1300,Z1300⟩,⟨Z2667,(R Z7185 u47 47),Z2667,Z2667⟩,Z3730⟩,⟨⟨Z289,(R Z4890 u78 78),Z289,Z289⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2783 117),(R (R Z7664 u47 47) u88 88),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R (R Z3995 u78 78) u93 93)⟩,⟨⟨Z599,(R (R Z5072 u87 87) u127 127),Z599,Z599⟩,⟨Z2051,Z6442,Z2051,Z2051⟩,(R u121 Z2976 121),(R (R Z4250 u87 87) u127 127)⟩,⟨⟨Z908,(R Z5402 u127 127),Z908,Z908⟩,⟨(R u106 Z2272 106),(R Z6906 u92 92),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3376,Z4654⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4815 u78 78) u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1469 u31 31),(R Z5861 u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2698,(R Z7243 u92 92),Z2698,Z2698⟩,Z3787⟩,⟨⟨(R u4 Z346 4),(R Z4914 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u53 Z1885 53),Z6202,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2822 53),(R Z4029 u78 78)⟩,⟨⟨(R u46 Z656 46),Z5181,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z2080,(R Z6542 u94 94),Z2080,Z2080⟩,(R u121 Z3039 121),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u4 Z986 4),(R Z5567 u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u46 Z2364 46),(R (R Z6935 u80 80) u92 92),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3469,Z4704⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4845 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u1 Z1663 1),(R Z5972 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R Z7341 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩,⟨⟨(R u65 Z424 65),(R (R Z4975 u79 79) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1966,Z6274,Z1966,Z1966⟩,(R u57 Z2917 57),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u46 Z672 46),(R Z5256 u87 87),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6678 u47 47),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R Z3180 u64 64),Z4520⟩,⟨⟨Z1088,(R Z5684 u109 109),Z1088,Z1088⟩,⟨(R u128 Z2488 128),Z7037,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3566,(R (R Z4739 u78 78) u79 79)⟩⟩,⟨⟨⟨Z225,(R Z4874 u78 78),Z225,Z225⟩,⟨Z1782,Z6040,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R (R Z7448 u80 80) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3885⟩,⟨⟨(R Z518 u27 27),(R (R Z5034 u79 79) u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z2021,(R Z6330 u80 80),Z2021,Z2021⟩,(R u121 Z2939 121),Z4166⟩,⟨⟨(R Z782 u32 32),(R (R Z5309 u87 87) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2233,(R (R Z6782 u80 80) u92 92),Z2233,Z2233⟩,Z3317,(R Z4626 u109 109)⟩,⟨⟨Z1186,(R (R Z5731 u109 109) u127 127),Z1186,Z1186⟩,⟨Z2584,(R (R Z7079 u47 47) u80 80),Z2584,Z2584⟩,Z3637,(R Z4761 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19239 ok19239)
