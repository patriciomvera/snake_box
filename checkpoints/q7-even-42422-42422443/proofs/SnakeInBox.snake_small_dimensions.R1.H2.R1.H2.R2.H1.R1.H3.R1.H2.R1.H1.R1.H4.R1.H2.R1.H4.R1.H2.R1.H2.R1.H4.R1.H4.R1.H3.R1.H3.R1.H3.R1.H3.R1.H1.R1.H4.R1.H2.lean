import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s33722 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178785) (lf 6936768489915630878746) (lf 155653)) (node (lf 3825541159) (lf 1008908577555300357) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 846767996055027750) (lf 1843297) (lf 1843297))) (node (node (lf 1812062219) (lf 3293511) (lf 8117450188125295378468) (lf 1812062219)) (node (lf 97318524477583) (lf 14362001436) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980237) (lf 1116988373153251374) (lf 13758980237) (lf 13758980237)) (node (lf 16712016041) (lf 8191048000041778364428) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161240211) (lf 3359103) (lf 8560280160873489334360) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1035947767908483100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 9371864823832450269238) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8117288046444081840142) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 783720902222528556) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 1117005965339295822) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 7010609506107596963860) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8191327230915257237530) (lf 1335435)) (node (lf 15637881001) (lf 1144026464464650316) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 9371873825534146887724) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305049) (lf 972881979761164350) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 8560145025396877279270) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 810743593928343580) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972619) (lf 8043600170231632674868) (lf 14966972619) (lf 14966972619)) (node (lf 1663147) (lf 7969741114352389636108) (lf 1663147) (lf 1663147))) (node (node (lf 10256777027746147745798) (lf 100064484048924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 8486511180285328752694) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 5903633724897170210836) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663780156267462668) (lf 1135001673023848492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 119860592590926) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398229021) (lf 1135026961187029076) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457101795695841518534718) (lf 6125012669280108625942) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3424565) (lf 7969822190140798730272) (lf 319495)) (node (lf 26941055082509) (lf 139646433132549) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 9298167914032467279916) (lf 1646791) (lf 1646791)) (node (lf 16376168612) (lf 7969633027961332547596) (lf 16376168612) (lf 16376168612))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 7231970454783723536440) (lf 7600842263877932630150)) (node (lf 1450129) (lf 1008906378532012060) (lf 1450129) (lf 1450129)) (node (lf 1695889) (lf 7896134304032744914996) (lf 1695889) (lf 1695889)) (node (lf 17114718439) (lf 7969849200743446724620) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 11543830572) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813337) (lf 123156980039726) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 8265105217603160948794) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 8191048004439824875540) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013887651) (lf 1144009971790233646) (lf 12013887651) (lf 12013887651)) (node (lf 12819292335) (lf 139652339056726) (lf 12819292335) (lf 12819292335)) (node (lf 1135030266232520908) (lf 9371954915616207143002) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227907) (lf 7010510428015306260502) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3440955) (lf 8117540257918819696672) (lf 1384583)) (node (lf 103915460010125) (lf 1144040758115811430) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059530792) (lf 5682272791614206427148) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1187981) (lf 3473779) (lf 8117450201319434911804) (lf 1187981)) (node (lf 33538930286613) (lf 113255335444508) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 9371927873127721943092) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7969660050658608447502) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 102266795671606) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570648) (lf 1008918473160163404) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775325369) (lf 7969732111551181389844) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 56628540203047) (lf 963870384741597238) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685025441) (lf 6641611587432091074604) (lf 12685025441) (lf 12685025441)) (node (lf 69825364418639) (lf 990869989991612430) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 6493974574551758274586) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 6936804518712649908250) (lf 286731)) (node (lf 3825606697) (lf 1135009369739460666) (lf 3825606697) (lf 3825606697)) (node (lf 13758931139) (lf 8043600165833586163756) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 855785090914435128) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3457357) (lf 6936804525309719674918) (lf 13624254603)) (node (lf 105015105904807) (lf 16643981340) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758931085) (lf 9298122879135705120814) (lf 13758931085) (lf 13758931085)) (node (lf 892971) (lf 6789122472035066576908) (lf 892971) (lf 892971))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 1035951066443415580) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 9371873831031705026614) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 8191102044336818536462) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 837764092583575557) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029609626) (lf 8265105228598277226574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 8191201126827155750932) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 3522861) (lf 6789140497428692369440) (lf 1597603)) (node (lf 3959808043) (lf 1144027563506122757) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 1035922479140995116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764448) (lf 990910671921840216) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918813498284261508) (lf 3227993) (lf 8117396151526836600880) (lf 918813498284261508)) (node (lf 1369121227708629008) (lf 1144009971319816220) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 13893165199) (lf 7600896326860307644468) (lf 13893165199) (lf 13893165199)) (node (lf 7315497005) (lf 7010555458514021908492) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 5637373957) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 9298276005921082507318) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7010438369321756573716) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625756950164750401552) (lf 1144008871808172039) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100905971885) (lf 139651802185806) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555767837) (lf 1144037459110920276) (lf 53332555767837) (lf 53332555767837)) (node (lf 1148555360443678942) (lf 7969687076654419230742) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1368199) (lf 3359031) (lf 7969840204539308245024) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1008923970718318597) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 9298276000423524368428) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 6051198665889813790732) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3260777) (lf 7969849224932702535736) (lf 1140973581)) (node (lf 12282405043) (lf 927843783054671900) (lf 12282405043) (lf 12282405043)) (node (lf 15101173905) (lf 9371873829932193398836) (lf 15101173905) (lf 15101173905)) (node (lf 17114718383) (lf 8117459182130410602508) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 12080685108) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 139649654702126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 9298140900131284402234) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147481) (lf 6789122476433113088020) (lf 8121147481) (lf 8121147481))) (node (node (lf 88253503491431971867082756) (lf 98961684070405) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866551) (lf 138553095848026) (lf 140200551866551) (lf 140200551866551)) (node (lf 138553297944780) (lf 9298194964217533874272) (lf 138553297944780) (lf 138553297944780)) (node (lf 3383707) (lf 7969822184643240591382) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 3162431) (lf 8560280130087163756576) (lf 1384581)) (node (lf 846771849111306380) (lf 1144050653854679160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698504387) (lf 8043618181331607306286) (lf 14698504387) (lf 14698504387)) (node (lf 16712016103) (lf 7010438364923710062604) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 3424633) (lf 8560262131081817030716) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1135020364117164060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 9298194940028278063156) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 7010438366023221690382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868939) (lf 15435874309) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 117659958689846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 8265105227498765598796) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 7010510426915794632724) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811120685952352403462) (lf 1116992772072472630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 104466222612640) (lf 8043564137036567134252) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025162959) (lf 846759199962005526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293461) (lf 7231844337501482516506) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 7969840201240773361690) (lf 1138821)) (node (lf 11879653543) (lf 112159246417996) (lf 11879653543) (lf 11879653543)) (node (lf 47834058006599) (lf 8264979109117012951084) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510321697) (lf 1130507972691607612) (lf 6510321697) (lf 6510321697))) (node (node (lf 11476885643) (lf 3490127) (lf 7010609516003201613862) (lf 11476885643)) (node (lf 131404458745999) (lf 819749693805658140) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 811083) (lf 7969714092754625363980) (lf 811083) (lf 811083))) (node (node (lf 99516071190675) (lf 94567060045829) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 1144040757645852700) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1135007169977679926) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040053) (lf 6936804512115580141582) (lf 2040053) (lf 2040053))) (node (node (lf 51129505521677) (lf 94563637493765) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661785629) (lf 119860458373196) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555817045) (lf 9298140911126400680014) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054572732) (lf 8117450179329202356244) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 303109) (lf 3506479) (lf 7010510433512864399392) (lf 303109)) (node (lf 11611234443) (lf 119852807913479) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 16443580613) (lf 1130525567025397852) (lf 16443580613) (lf 16443580613))) (node (node (lf 1171471) (lf 3391835) (lf 8191201142220318539824) (lf 1171471)) (node (lf 11879702697) (lf 981883680853491740) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 9371783757939645825076) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 7010591487311040937996) (lf 7449927727) (lf 7449927727))) (node (node (lf 7896026202252887867526) (lf 123154362794012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 98967723868206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 9150503897146556252218) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 5903651739295679725588) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813457) (lf 837765197128482862) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 15435874388) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718556749) (lf 1144052852273938516) (lf 68725718556749) (lf 68725718556749)) (node (lf 9408965512754617893054) (lf 6789122477532624715798) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335889) (lf 3178809) (lf 8117423164328507850784) (lf 335889)) (node (lf 103915728511147) (lf 1008926169741606917) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 6862999539014284247086) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 6936642381429482881036) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 3391851) (lf 8117450199120411656248) (lf 3288473613)) (node (lf 12550856883) (lf 1144016568389681180) (lf 12550856883) (lf 12550856883)) (node (lf 1008919579920498832) (lf 1116991671688134708) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1958065) (lf 8560262104693537964044) (lf 1958065) (lf 1958065))) (node (node (lf 12416393367) (lf 12214919222) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 113261777895476) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930391) (lf 9371954898024021098554) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131097) (lf 7969714097152671875092) (lf 8121131097) (lf 8121131097))) (node (node (lf 11611185315) (lf 1116991672560844852) (lf 11611185315) (lf 11611185315)) (node (lf 12819341497) (lf 138553498501216) (lf 12819341497) (lf 12819341497)) (node (lf 53332690034767) (lf 9372081023002843512934) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260681) (lf 8117414151631694954518) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646737) (lf 3178821) (lf 8117360116132747804708) (lf 1646737)) (node (lf 26941189316623) (lf 11543085084) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153092) (lf 7896125293534955274286) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835915977) (lf 5903651734897633214476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 3187075) (lf 8191327250706466537534) (lf 10134659219)) (node (lf 103915996995733) (lf 138546787287068) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133264076821) (lf 8264979114614571089974) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 6936669404126758780942) (lf 2007219) (lf 2007219))) (node (node (lf 119859250946186) (lf 16643981319) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559963) (lf 136351656640566) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 9298140910026889052236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531562716496056) (lf 7010555462912068419604) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6715398561535624495238) (lf 1144014369836744758) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294659) (lf 6715425585324827770924) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 1130506870898262042) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227927) (lf 8560009910810986151962) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 8117423161029972967450) (lf 1204359)) (node (lf 12416524453) (lf 1117004866700378188) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 9150503889449974857772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212065) (lf 990895278759051324) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 24740957888523) (lf 3490133) (lf 8191201136722760400934) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 1008900880973791260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339946054) (lf 9298276001523035996206) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056431) (lf 6936714439023520940044) (lf 2056431) (lf 2056431))) (node (node (lf 98966046916740) (lf 94560953008133) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957927) (lf 95669054717996) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 9150548930943806783542) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007221) (lf 8191201123528620867598) (lf 2007221) (lf 2007221))) (node (node (lf 51131384569877) (lf 1035922481355735084) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107381) (lf 138552156323916) (lf 12685107381) (lf 12685107381)) (node (lf 51133398294605) (lf 9372062995410194464846) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523800671) (lf 8560262109091584475156) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1351813) (lf 3260721) (lf 7010555469509138186272) (lf 1351813)) (node (lf 12550758563) (lf 136347495596037) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 8265123224305089069100) (lf 5973286981) (lf 5973286981)) (node (lf 16376463556) (lf 6124958620587021942796) (lf 16376463556) (lf 16376463556))) (node (node (lf 113811198713999) (lf 3539291) (lf 8560145030894435418160) (lf 113811198713999)) (node (lf 11879686313) (lf 1144013269854748700) (lf 11879686313) (lf 11879686313)) (node (lf 15101190345) (lf 8265060178308352278580) (lf 15101190345) (lf 15101190345)) (node (lf 1958119) (lf 7010609501709550452748) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 139646903238684) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 113261375242286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 9371873833230728282170) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 6936669407425293664276) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 1116988374025961518) (lf 11476967587) (lf 11476967587)) (node (lf 1432213954964701238) (lf 119861129461846) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123709890977997) (lf 9371954913417183887446) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389599329) (lf 8117288050842128351254) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 598057) (lf 3309881) (lf 8117450185926272122912) (lf 598057)) (node (lf 103915460059277) (lf 1144037459580928096) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107553867) (lf 9297969756748374245422) (lf 6107553867) (lf 6107553867)) (node (lf 1071984270166769830) (lf 7969660049559096819724) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 11879456911) (lf 3482023) (lf 8191345261806441168952) (lf 11879456911)) (node (lf 12550824083) (lf 1035940071326973980) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 9150548929844295155764) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 6124985643284297842702) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 13691314252) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930377) (lf 927853679062138956) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 6493992585651732906004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12148121765) (lf 1144013270325116980) (lf 12148121765) (lf 12148121765)) (node (lf 12819308705) (lf 139653412798566) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701903) (lf 846753702403866636) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 8117459187627968741398) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7379454317793767374980) (lf 3162439) (lf 7010609514903689986084) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 12482723868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 9371873826633658515502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908905) (lf 6936669403027247153164) (lf 1908905) (lf 1908905))) (node (node (lf 10403111059) (lf 3416479) (lf 8117459212916736180292) (lf 10403111059)) (node (lf 134702591025301) (lf 1035945568885194780) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 918834385179476022) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056403) (lf 6125039686479826386958) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 16912539772) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227824150620029098) (lf 113262180548666) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350219) (lf 9298276018015710412876) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007707) (lf 7010591491709087449108) (lf 1007707) (lf 1007707))) (node (node (lf 8486322024707295297670) (lf 102260219002885) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 8264952087519248678956) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 1130506871300915232) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3375389) (lf 7010510430214329516058) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 7010555466210603302938) (lf 548869)) (node (lf 7046766631) (lf 1116994971095728186) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 6863008545114027376684) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338141) (lf 846773493613166640) (lf 6510338141) (lf 6510338141))) (node (node (lf 9597722763) (lf 3342663) (lf 7969786164642314584102) (lf 9597722763)) (node (lf 131403519221927) (lf 14630469660) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 1144009971320127534) (lf 112713566560397) (lf 112713566560397)) (node (lf 909421) (lf 8559982881516640485388) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 8560289168072744091736) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1117012562409111580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 927841584434233398) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 7305649321597894688782) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 810742494416699397) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 1135020364117213262) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056379) (lf 7231970434992514236436) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3440941) (lf 8191345245313766752282) (lf 1597579)) (node (lf 1400875) (lf 1117005966212005966) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 963864884029325356) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961569) (lf 990896378270679102) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000834017453136398098436) (lf 3490135) (lf 8117540261217354580006) (lf 81000834017453136398098436)) (node (lf 26941189365777) (lf 819750793317302300) (lf 26941189365777) (lf 26941189365777)) (node (lf 13893197967) (lf 8264961099116549947444) (lf 13893197967) (lf 13893197967)) (node (lf 137454927036586) (lf 8117315066942334484492) (lf 137454927036586) (lf 137454927036586))) (node (node (lf 84023517546404981246148614) (lf 102258473926661) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 11543412780) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9298167919530025418806) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 6124994653782087483412) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736230924) (lf 1135001673158066220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 123159127523406) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605853) (lf 1144034160575987796) (lf 68725718605853) (lf 68725718605853)) (node (lf 140204310388959) (lf 6936669408524805292054) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 581639) (lf 3473717) (lf 8117396142730743578656) (lf 581639)) (node (lf 33538393350157) (lf 139646903238740) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 9371954890327439704108) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 8117206980551277395980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927837190414786694) (lf 3457383) (lf 7969840217733447778360) (lf 927837190414786694)) (node (lf 3691421747) (lf 1035927976698888220) (lf 3691421747) (lf 3691421747)) (node (lf 15101173961) (lf 8043708256622689763380) (lf 15101173961) (lf 15101173961)) (node (lf 16040911055) (lf 8117423153333391573004) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 11677319173) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 126455514972206) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 9298122885732774887482) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 8559982885914686996500) (lf 16577650871) (lf 16577650871))) (node (node (lf 801734203301724323) (lf 819754097153851444) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 17114325175) (lf 123159932829786) (lf 17114325175) (lf 17114325175)) (node (lf 123160135155916) (lf 9298194960918998990938) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293443) (lf 8117315072439892623382) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646727) (lf 3473723) (lf 8191327234213792120864) (lf 1646727)) (node (lf 846773498580123812) (lf 1135043454465704056) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198019) (lf 8486322024702932336686) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757367775272) (lf 5903633720499123699724) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11879587985) (lf 3506547) (lf 8117459208518689669180) (lf 11879587985)) (node (lf 31339638464533) (lf 963883575726948380) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 8486511179185817124916) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 8117234003248553295886) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 112162400469046) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1117012018962432152) (lf 1117004865827668044) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 8117306064141126238228) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88858040197222780681601030) (lf 981884783251111990) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12416589985) (lf 6715398563727063498796) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 846758100450377748) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 6789122479731647971354) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 7010591495007622332442) (lf 286739)) (node (lf 7046832169) (lf 1144016568389681157) (lf 7046832169) (lf 7046832169)) (node (lf 13758963909) (lf 8264961094718503436332) (lf 13758963909) (lf 13758963909)) (node (lf 6510338081) (lf 972878681226281016) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403045515) (lf 3490125) (lf 7010591501604692099110) (lf 10403045515)) (node (lf 96218744414351) (lf 16912449564) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738445) (lf 8265123225404600696878) (lf 14832738445) (lf 14832738445)) (node (lf 909411) (lf 6936696424625011425292) (lf 909411) (lf 909411))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930791) (lf 1135030259721961500) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 981884780365381686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 7969786151448175050766) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 837764097616855084) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 113263388508236) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224362949183415074970) (lf 9371909873022863589454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104664395965) (lf 7969849205141493235732) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 8117306070738196004896) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 1144027563976278094) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1116987273641623596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 999917871176597592) (lf 843875) (lf 843875))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 7010609521500759752752) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 819754091852234780) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 8043618184630142189620) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 7969786150348663422988) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 8926167068) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 136350985551916) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 9372062982216054931510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 7305586274501646270484) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089471455625232) (lf 1144008872412823596) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1135011022429913260) (lf 14362001492) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057741) (lf 1135033558256894036) (lf 68725987057741) (lf 68725987057741)) (node (lf 1148555360443678910) (lf 8117261029244364079126) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1630343) (lf 3408183) (lf 8117414157129253093408) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1008923970718318599) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 9372062976718496792620) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 6124985642184786214924) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731791) (lf 3309929) (lf 8117423177522647384120) (lf 2214731791)) (node (lf 12550840499) (lf 963872580610506780) (lf 12550840499) (lf 12550840499)) (node (lf 1679505) (lf 963869282075836468) (lf 1679505) (lf 1679505)) (node (lf 16040714415) (lf 8191246158425383026700) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 12080701492) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 100067638165556) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 9371927876426256826426) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147449) (lf 6936696429023057936404) (lf 8121147449) (lf 8121147449))) (node (node (lf 10773096719422698307588) (lf 981883680853491717) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551866543) (lf 139652607492186) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 9371981940512506298464) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 8117396137233185439766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646725) (lf 3309887) (lf 8560036937906308562980) (lf 1646725)) (node (lf 846773498580074636) (lf 1144052852273938437) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698504331) (lf 8264979110216524578862) (lf 14698504331) (lf 14698504331)) (node (lf 16712016103) (lf 7969669056758351577100) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3449251) (lf 8191345264005464424508) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1144027563506122780) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 9298276004821570879540) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 7305586271203111387150) (lf 2023669) (lf 2023669))) (node (node (lf 102264984453258) (lf 15436144742) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 119858981978166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 8486466156383682871372) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121531563521933528) (lf 8117315071340380995604) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005875314855) (lf 1135007169977434117) (lf 127005875314855) (lf 127005875314855)) (node (lf 104466222547104) (lf 8264925065921484406828) (lf 104466222547104) (lf 104466222547104)) (node (lf 140202833862871) (lf 1130524462816133142) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326229) (lf 7969714100451206758426) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 8117414153830718210074) (lf 1204357)) (node (lf 12416524455) (lf 981896874993221637) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 9150422824656682041388) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288929) (lf 882808887701962812) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624369291) (lf 3375445) (lf 7231970444888118886438) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 927836086473162780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 9371954891426951331886) (lf 52232104534087) (lf 52232104534087)) (node (lf 811051) (lf 8117288045344570212364) (lf 811051) (lf 811051))) (node (node (lf 810731505810817156) (lf 138547525812229) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1135043453861691420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 1144014369366638646) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114357) (lf 7305739393590442262542) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384602653) (lf 981879282806915077) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 123158993305676) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817037) (lf 9298167932724164952142) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104999932092) (lf 8117459186528457113620) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 565253) (lf 3178801) (lf 7969741125347505913888) (lf 565253)) (node (lf 11745452195) (lf 123151745449989) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 8486466138791496826924) (lf 4899528773) (lf 4899528773)) (node (lf 16443580581) (lf 5460875833932270125068) (lf 16443580581) (lf 16443580581))) (node (node (lf 9961448974183116652550) (lf 3440987) (lf 7969849220534656024624) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 1008905279020367900) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 7600977391653600460852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 7969822179145682452492) (lf 8523735119) (lf 8523735119))) (node (node (lf 963870386017198214) (lf 126452897726492) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9371864826031473524794) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 6125012668180596998164) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108083344) (lf 95666437783598) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705583) (lf 16643981396) (lf 69823216705583) (lf 69823216705583)) (node (lf 51132995575837) (lf 8265123247394833252438) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523849849) (lf 7010483406417541988374) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 598033) (lf 3211577) (lf 8191210140623480274976) (lf 598033)) (node (lf 97318390292621) (lf 1117012562409111557) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3457387) (lf 7969885253729721565240) (lf 3288604689)) (node (lf 12282388643) (lf 112155823800348) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1144013269855010868) (lf 1728595) (lf 1728595)) (node (lf 1908913) (lf 8191345237617185357836) (lf 1908913) (lf 1908913))) (node (node (lf 14563877015) (lf 12483338298) (lf 14563877015) (lf 14563877015)) (node (lf 12416639129) (lf 12080283700) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 9298276008120105762874) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121032793) (lf 8117288049742616723476) (lf 8121032793) (lf 8121032793))) (node (node (lf 12148056227) (lf 1116991672695062580) (lf 12148056227) (lf 12148056227)) (node (lf 12819341489) (lf 139653010145376) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701915) (lf 9372081032898448162936) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384601) (lf 3195205) (lf 7010591500505180471332) (lf 1384601)) (node (lf 34637904994319) (lf 11677319196) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249052438445024641036) (lf 8265060175009817395246) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835915945) (lf 6125012663782550487052) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 3219847) (lf 8560262132181328658494) (lf 10403094675)) (node (lf 103916265447589) (lf 139646433132572) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 9150422830154240180278) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 7010456380421731205134) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 16644104312) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 138550679928886) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 9371927886321861476428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1121530463204868280) (lf 7969786154746709934100) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8486285992611741450374) (lf 1144014369970962486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 6862999537914772619308) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1130524463084568602) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 6936714446720102334490) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 8117450182627737239578) (lf 1335431)) (node (lf 15637749925) (lf 1135019264605519877) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 9371864818334892130348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101321433) (lf 1130524465366270012) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217805837) (lf 3539285) (lf 7969849215037097885734) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 1035922479140667420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879339945998) (lf 9372062977818008420398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958091) (lf 8117306059743079727116) (lf 1958091) (lf 1958091))) (node (node (lf 98966248267908) (lf 94566925828124) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 8265123229802647207990) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8117423154432903200782) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 1116987274514333740) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107373) (lf 139651667968076) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605909) (lf 1135024762163740756) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523800639) (lf 8191345242015231868948) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1613957) (lf 3309873) (lf 7969786161343779700768) (lf 1613957)) (node (lf 12550758539) (lf 136348368306260) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 8486484153190006341676) (lf 7047028805) (lf 7047028805)) (node (lf 16376463524) (lf 6493893502061884063756) (lf 16376463524) (lf 16376463524))) (node (node (lf 113811198697611) (lf 3318163) (lf 8117540266714912718896) (lf 113811198697611)) (node (lf 11879686289) (lf 927841584031383580) (lf 11879686289) (lf 11879686289)) (node (lf 1695945) (lf 9298077846437966217268) (lf 1695945) (lf 1695945)) (node (lf 2089199) (lf 7969840193544191967244) (lf 2089199) (lf 2089199))) (node (node (lf 2214797335) (lf 139646432673799) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 11677630510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1008908577555513402) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 7010456383720266088468) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 1116988374160179246) (lf 12013838499) (lf 12013838499)) (node (lf 12819325111) (lf 123159664394326) (lf 12819325111) (lf 12819325111)) (node (lf 139103322218715) (lf 9298194958719975735382) (lf 139103322218715) (lf 139103322218715)) (node (lf 211114689265784) (lf 8191075027137100775446) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 79791760605869320014184452) (lf 3326265) (lf 7969885240535582031904) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1144037459715145824) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 9371756733043346669614) (lf 13893214411) (lf 13893214411)) (node (lf 1108013067185733798) (lf 8117234002149041668108) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1187983) (lf 3359091) (lf 8560289150480558047288) (lf 1187983)) (node (lf 6863008549520194945170) (lf 1117004865827602460) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 9298122882434240004148) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 6936642382528994508814) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 13825064965) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 9298086866831360507980) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 6936714443421567451156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641602578041397330052) (lf 837769590141796357) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819243169) (lf 138555109113976) (lf 12819243169) (lf 12819243169)) (node (lf 52232909938767) (lf 972854491970469900) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 8117540252421261557782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138699) (lf 3211591) (lf 7969840206738331500580) (lf 1138699)) (node (lf 97318524510375) (lf 13690830876) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285601103884) (lf 963865983540953134) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712016073) (lf 7010456379322219577356) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013723795) (lf 3441021) (lf 8117540277710028996676) (lf 12013723795)) (node (lf 103915996881045) (lf 1117010363385823260) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 8043699250522946633782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 17046741118) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029082) (lf 12482936890) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350171) (lf 9372062994310682837068) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007675) (lf 7231952420594004721684) (lf 1007675) (lf 1007675))) (node (node (lf 1384489) (lf 102263507550266) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 8486313016404165951532) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479630) (lf 1130524463487221792) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440925) (lf 7969741122048971030554) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 7969786158045244817434) (lf 286727)) (node (lf 3288670245) (lf 1135009369000722437) (lf 3288670245) (lf 3288670245)) (node (lf 11953832472922519257092) (lf 7527091331768779194412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690051105) (lf 990888681689284656) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10403029131) (lf 3375437) (lf 8117360117232259432486) (lf 10403029131)) (node (lf 105015240155279) (lf 15033171996) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793849485) (lf 8265105211006091182126) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 6125039685380314759180) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3408255) (lf 8560289170271767347292) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1135026961187029020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 8043708257722201391158) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131093) (lf 7305658328797149446158) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 810742499986800684) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 136351925076026) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 1144027563506171982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 7969840197942238478356) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3457325) (lf 8560280126788628873242) (lf 1335443)) (node (lf 3154485291) (lf 1135020364117164037) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 981879282807242796) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101304993) (lf 1130524465500487742) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552835723) (lf 3178841) (lf 8191345251910836518950) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 1008901980485435420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966972615) (lf 9297978767246163886132) (lf 14966972615) (lf 14966972615)) (node (lf 8389501005) (lf 6789194529629104635916) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 102263641554972) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841255) (lf 117659287601196) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 9371954895824997842998) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 1144008871808172037) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 136353267253326) (lf 16980091061) (lf 16980091061)) (node (lf 53332555767885) (lf 1035951066443415636) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204310257855) (lf 7010456384819777716246) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3506485) (lf 8560118000500578123808) (lf 1171591)) (node (lf 59926672416781) (lf 139647037456468) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 9298194935630231552044) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 5682263784414951669772) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837190347636870) (lf 3178857) (lf 8117414170323392626744) (lf 927837190347636870)) (node (lf 3959857203) (lf 1116992771199516700) (lf 3959857203) (lf 3959857203)) (node (lf 1679561) (lf 8265069185507607035956) (lf 1679561) (lf 1679561)) (node (lf 16040911023) (lf 8191210129628363997196) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 11678048302) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 136351119769646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865737) (lf 8265123232001670463546) (lf 66526426865737) (lf 66526426865737)) (node (lf 9372063017957162926262) (lf 6125039689778361270292) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351717) (lf 837768490630152197) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 126458467762266) (lf 17114325167) (lf 17114325167)) (node (lf 138553499295962) (lf 9298276025712291807322) (lf 138553499295962) (lf 138553499295962)) (node (lf 3416479) (lf 6936804516513626652694) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3506491) (lf 8560262115688654241824) (lf 1187973)) (node (lf 792728653582860428) (lf 1135043454599921784) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698537163) (lf 9150404811357684154414) (lf 14698537163) (lf 14698537163)) (node (lf 1621361843598065704) (lf 6124994649384040972300) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1319057) (lf 3539315) (lf 8117540273311982485564) (lf 1319057)) (node (lf 33538661720085) (lf 981897974504865820) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 9298167918430513791028) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 5903633721598635327502) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 1135019264605585484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238713) (lf 6789149498030877360148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811084653856798556166) (lf 1008906381015384118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855787295642878112) (lf 6862972516317008347180) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025195727) (lf 972858890016981012) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 6936696432321592819738) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8117396139432208695322) (lf 548883)) (node (lf 7046897705) (lf 1144016568860000314) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 8486322023603420708908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321753) (lf 1130524465097834552) (lf 6510321753) (lf 6510321753))) (node (node (lf 11476787339) (lf 3539277) (lf 7969822193439333613606) (lf 11476787339)) (node (lf 105015105904783) (lf 17046683676) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 9371927869829187059758) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 7010483400919983849484) (lf 909387) (lf 909387))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 1144037459110920220) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 1008906378532257846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 8117360104038119899150) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 837764097751072812) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860077) (lf 13690896460) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 8265123242996786741326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128732) (lf 8117423157731438084116) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 106501) (lf 3440943) (lf 6494001599448057430048) (lf 106501)) (node (lf 11611234467) (lf 117653516222469) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 1144008871808499756) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 1044953867785887832) (lf 811075) (lf 811075))) (node (node (lf 918828891447050372) (lf 3293529) (lf 7969840213335401267248) (lf 918828891447050372)) (node (lf 97318524526737) (lf 927840484519739420) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966972559) (lf 8264979113515059462196) (lf 14966972559) (lf 14966972559)) (node (lf 8523735143) (lf 8117360102938608271372) (lf 8523735143) (lf 8523735143))) (node (node (lf 819738705199775878) (lf 119852807454725) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322647) (lf 138550008840236) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 9372080996614564446262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7969669061156398088212) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756950164750401552) (lf 819750798618968110) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564735) (lf 14630469716) (lf 1564735) (lf 1564735)) (node (lf 53332555702301) (lf 1135043453861691476) (lf 53332555702301) (lf 53332555702301)) (node (lf 1148555360443547838) (lf 8191048005539336503318) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 204807) (lf 3424567) (lf 8191201133424225517600) (lf 204807)) (node (lf 90673421238057828838834188) (lf 1117010363385823237) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777865) (lf 9372080991117006307372) (lf 1777865) (lf 1777865)) (node (lf 131407277777063) (lf 6493920523659648335884) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473615) (lf 3342697) (lf 8560145035292481929272) (lf 3288473615)) (node (lf 12148170915) (lf 981886979388424220) (lf 12148170915) (lf 12148170915)) (node (lf 1843401) (lf 981883680853753908) (lf 1843401) (lf 1843401)) (node (lf 1958121) (lf 8117540246923703418892) (lf 1958121) (lf 1958121))) (node (node (lf 10268893333) (lf 12214255621) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 102266661453876) (lf 12416639157) (lf 12416639157)) (node (lf 103972048137830297584074776) (lf 8486511182484352008250) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528440164409) (lf 7010483405318030360596) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10773132748219717271556) (lf 1008905279020367877) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140200551833775) (lf 126458870415456) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 9372081019704308629600) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7010609507207108591638) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3350935) (lf 6789194542823244169252) (lf 1253521)) (node (lf 1433647) (lf 1144052852743716988) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 9150422825756193669166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257865) (lf 8117243009348296425484) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812111379) (lf 3506553) (lf 7969885257028256448574) (lf 1812111379)) (node (lf 101716973740181) (lf 119852807913500) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 9372062981116543303732) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 5903651735997144842254) (lf 2056437) (lf 2056437))) (node (node (lf 119857170497674) (lf 16643981317) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178115550791936065562) (lf 123157516910646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 8265123241897275113548) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521933496) (lf 6789194534027151147028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 100617059360931) (lf 1135007170581987382) (lf 100617059360931) (lf 100617059360931)) (node (lf 104465954111648) (lf 8486285994806401679404) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862863) (lf 1130491477735243802) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 8117288053041151606810) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8191201130125690634266) (lf 1335429)) (node (lf 15637749927) (lf 1008918473160097797) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 9297996777246626889772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212121) (lf 891816086956720188) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7969840207837843128358) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 94563637493788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 9298194936729743179822) (lf 43435743043599) (lf 43435743043599)) (node (lf 614443) (lf 8191075021639542636556) (lf 614443) (lf 614443))) (node (node (lf 83572884127876) (lf 139647037456389) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 1144050653250650140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 8265105215404137693238) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072821) (lf 8117396132835138928654) (lf 2072821) (lf 2072821))) (node (node (lf 33537050976269) (lf 1008900880973791237) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 126457528238156) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 9371954909019137376334) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 8191246162823429537812) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1155205) (lf 3211569) (lf 8117315077937450762272) (lf 1155205)) (node (lf 12550791339) (lf 123154228576340) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 9150548925446248644652) (lf 5973286983) (lf 5973286983)) (node (lf 15637979301) (lf 5534662810227242549260) (lf 15637979301) (lf 15637979301))) (node (node (lf 9961593089371192508422) (lf 3473755) (lf 8117423173124600873008) (lf 9961593089371192508422)) (node (lf 1450159) (lf 1035926877187244060) (lf 1450159) (lf 1450159)) (node (lf 15101190349) (lf 918833285667848244) (lf 15101190349) (lf 15101190349)) (node (lf 8523735087) (lf 8117396131735627300876) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870385950048390) (lf 138546786828293) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 102266258800686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 8265069188806141919290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 6493947549655459119124) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 95666572001326) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 16912449620) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718556701) (lf 8486511197877514797142) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849825) (lf 7305631311597431685142) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 335897) (lf 3227961) (lf 8560145022098342395936) (lf 335897)) (node (lf 103915460059301) (lf 1135030259721961477) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 810743596075876398) (lf 5302231115) (lf 5302231115)) (node (lf 1108016365787996358) (lf 7231790286609372577804) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 9731956877) (lf 3539307) (lf 8117540271112959230008) (lf 9731956877)) (node (lf 12282388627) (lf 981896874993221660) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8043744285419708792884) (lf 5839167571) (lf 5839167571)) (node (lf 15973810352) (lf 8560280119092047478796) (lf 15973810352) (lf 15973810352))) (node (node (lf 10805780629) (lf 12483354682) (lf 10805780629) (lf 10805780629)) (node (lf 16711622839) (lf 117659824472116) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 9372062984415078187066) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121032761) (lf 8191075026037589147668) (lf 8121032761) (lf 8121032761))) (node (node (lf 11611218085) (lf 1135006070465789957) (lf 11611218085) (lf 11611218085)) (node (lf 12819341473) (lf 136354877866086) (lf 12819341473) (lf 12819341473)) (node (lf 53332690001999) (lf 138001326563388) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 8117423158830949711894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646745) (lf 3293509) (lf 7969822192339821985828) (lf 1646745)) (node (lf 34637770711055) (lf 12080021532) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 9371864819434403758126) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040041) (lf 6493947545257412608012) (lf 2040041) (lf 2040041))) (node (node (lf 12013707411) (lf 3375485) (lf 8191345265104976052286) (lf 12013707411)) (node (lf 103916265447573) (lf 981902372551442460) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 9371783759039157452854) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 7969687072256372719630) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 16912449541) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 139650191573046) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 9298167931624653324364) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 8117360107336654782484) (lf 1024123) (lf 1024123))) (node (node (lf 8486322021408760414342) (lf 918836583665713157) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 810742496564248620) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 999883786316136474) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293463) (lf 8117306067439661121562) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 8117459189826991996954) (lf 1597575)) (node (lf 12416589993) (lf 1135019265344110668) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768159698950) (lf 927836086876094508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 999902478013808700) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 8117423167627042734118) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 1135001672419213340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 9372080992216517935150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 6936723446222775697420) (lf 1958059) (lf 1958059))) (node (node (lf 1237015) (lf 98959536390149) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 100067101294636) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 8486484158687564480566) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 8191210130727875624974) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736280084) (lf 1116987274648551468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 13825114190) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294557) (lf 1008926169741606996) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523735103) (lf 8560280123490093989908) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 122887) (lf 3375413) (lf 8117360113933724549152) (lf 122887)) (node (lf 6862972516324592599178) (lf 138546787287045) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 9298140892434703007788) (lf 7047159881) (lf 7047159881)) (node (lf 15570862244) (lf 6936615359831718608908) (lf 15570862244) (lf 15570862244))) (node (node (lf 783705509597364358) (lf 3514795) (lf 8191327243009885143088) (lf 783705509597364358)) (node (lf 1450157) (lf 963870381587218460) (lf 1450157) (lf 1450157)) (node (lf 1843407) (lf 9371864822732938641460) (lf 1843407) (lf 1843407)) (node (lf 1958095) (lf 8117414146134136815628) (lf 1958095) (lf 1958095))) (node (node (lf 3825410071) (lf 139647037456412) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1116994970223018042) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783927) (lf 7969687075554907602964) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476983971) (lf 1135002771930857477) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 136353804124246) (lf 12819325103) (lf 12819325103)) (node (lf 139103053766861) (lf 9298276023513268551766) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 6936714444521079078934) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3359035) (lf 8117459193125526880288) (lf 1187975)) (node (lf 97318390243469) (lf 1117019160351539302) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 7527091332868290822190) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720617126) (lf 8191020978444014092300) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805715085) (lf 3391859) (lf 8117423179721670639676) (lf 10805715085)) (node (lf 1482805) (lf 1135019264605519900) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8265123228703135580212) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7010429358823966933006) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 13825531982) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 138550545711156) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570696) (lf 9371873843126332932172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775456473) (lf 7010501419716539875348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1368103) (lf 837769595174993974) (lf 1368103) (lf 1368103)) (node (lf 12685090993) (lf 139654620758136) (lf 12685090993) (lf 12685090993)) (node (lf 69825364451415) (lf 1130524462145044492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 8191345243114743496726) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006739467) (lf 3227975) (lf 8117414159328276348964) (lf 1006739467)) (node (lf 97318524510351) (lf 13825064988) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980293) (lf 981880382318870574) (lf 13758980293) (lf 13758980293)) (node (lf 16712016041) (lf 7969687071156861091852) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161207443) (lf 3473789) (lf 8117540278809540624454) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1135024762163740700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 8265060179407863906358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 7010483402019495477262) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 17046683655) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 117660227125306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 9372081008709192351820) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072827) (lf 7969822183543728963604) (lf 2072827) (lf 2072827))) (node (node (lf 2751782949) (lf 981886979388424197) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 9150395803058917769260) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621446862) (lf 846766896543399972) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3490077) (lf 8117315074638915878938) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155659) (lf 3277089) (lf 8117360110635189665818) (lf 155659)) (node (lf 3825541157) (lf 1135009369605242938) (lf 3825541157) (lf 3825541157)) (node (lf 11953868501719538221060) (lf 7896026213243641315372) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510338137) (lf 846777891659677752) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476770955) (lf 3440973) (lf 8191147093527231856678) (lf 11476770955)) (node (lf 131403519221903) (lf 15435874332) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 9150548926545760272430) (lf 14832738501) (lf 14832738501)) (node (lf 893003) (lf 6493974566855176880140) (lf 893003) (lf 893003))) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 1144034160575987740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 9150512902146787754038) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 8117315068041846112270) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 819749699241558060) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675162) (lf 8043744299713359953998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389369917) (lf 8117414150532183326740) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597587) (lf 3506477) (lf 6493992592248802672672) (lf 1597587)) (node (lf 3959791659) (lf 1135020364855738446) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 1008900880974118956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101272225) (lf 999903577525436478) (lf 15101272225) (lf 15101272225))) (node (node (lf 774698310208405636) (lf 3211609) (lf 6936804530807277813808) (lf 774698310208405636)) (node (lf 1369121227842846736) (lf 1135002771930857500) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16040714439) (lf 9371765743541136310324) (lf 16040714439) (lf 16040714439)) (node (lf 8389500973) (lf 6936768482219049484300) (lf 8389500973) (lf 8389500973))) (node (node (lf 118207768879251) (lf 112155286536197) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841239) (lf 119858310889516) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 9298194941127789690934) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 6936651393026784149524) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297054836503805968) (lf 1144008872278605868) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 16980091053) (lf 138552290541646) (lf 16980091053) (lf 16980091053)) (node (lf 68725987057749) (lf 1135030259721961556) (lf 68725987057749) (lf 68725987057749)) (node (lf 140203773386943) (lf 7305604289999667413014) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1237127) (lf 3522869) (lf 7010609512704666730528) (lf 1237127)) (node (lf 33538124849165) (lf 981902372551442437) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646789) (lf 9371981911925203976236) (lf 1646789) (lf 1646789)) (node (lf 108203214782563847118798886) (lf 5903624713299868942348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3211625) (lf 8560136028093227171896) (lf 1187857)) (node (lf 3959873587) (lf 1144014369366392860) (lf 3959873587) (lf 3959873587)) (node (lf 1843405) (lf 9298086853637220974644) (lf 1843405) (lf 1843405)) (node (lf 17114718415) (lf 8117450174931155845132) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 12080021509) (lf 3825475609) (lf 3825475609)) (node (lf 94300641405253634983526424) (lf 138550143057966) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865689) (lf 9150566947541339553850) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 6493974571253223391252) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 918833285130780677) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911309487) (lf 136354072559706) (lf 105015911309487) (lf 105015911309487)) (node (lf 1135030266232520908) (lf 9372081016405773746266) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3514795) (lf 7010591492808599076886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 3522875) (lf 8191345248612301635616) (lf 1253509)) (node (lf 846773498580123788) (lf 1144050653720461432) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893197963) (lf 7527109347266800336942) (lf 13893197963) (lf 13893197963)) (node (lf 1908967) (lf 6936651388628737638412) (lf 1908967) (lf 1908967))) (node (node (lf 1450129) (lf 3252619) (lf 8191327249606954909756) (lf 1450129)) (node (lf 93091568025198314593337380) (lf 1035941170838618140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380672499858) (lf 9371954894725486215220) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 6051207674188580175886) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 15033491552) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 12214501430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454455960) (lf 1144026463994544204) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 6936723450620822208532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811120682653817520134) (lf 1035927978779656246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 104466222612656) (lf 783720898799976492) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862875) (lf 1130524462681915412) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 7010483408616565243930) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 7010609509406131847194) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 112155823800325) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 855787289937690684) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13624270987) (lf 3457359) (lf 8117396146029278461990) (lf 13624270987)) (node (lf 105015105872015) (lf 783720896249823260) (lf 105015105872015) (lf 105015105872015)) (node (lf 990904631520952460) (lf 8486511175887282241582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 909355) (lf 7305631306099873546252) (lf 909355) (lf 909355))) (node (node (lf 83418980840616371656237060) (lf 3244417) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 1135033558256893980) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 1116992771199762486) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980582645) (lf 8191147080333092323342) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 918828887084204037) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 117661435084876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 9150566958536455831630) (lf 1810525) (lf 1810525)) (node (lf 139105000128700) (lf 8191210134026410508308) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 172037) (lf 3457327) (lf 6789149504627947126816) (lf 172037)) (node (lf 12550774955) (lf 119852807913477) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 8043744281021662281772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811043) (lf 999920070199853148) (lf 811043) (lf 811043))) (node (node (lf 918828891648401540) (lf 3359067) (lf 8117414165925346115632) (lf 918828891648401540)) (node (lf 11879702701) (lf 98961684070428) (lf 11879702701) (lf 11879702701)) (node (lf 16040714383) (lf 9297996781644673400884) (lf 16040714383) (lf 16040714383)) (node (lf 7449927759) (lf 6936804511016068513804) (lf 7449927759) (lf 7449927759))) (node (node (lf 963853893275631750) (lf 123151744991237) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 8265060181606887161914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8117243013746342936596) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813465) (lf 837765192095219717) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148527) (lf 15033172052) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725987057693) (lf 1144050653250650196) (lf 68725987057693) (lf 68725987057693)) (node (lf 1148555359906676926) (lf 6125039690877872898070) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 204805) (lf 3473719) (lf 7969849211738563002400) (lf 204805)) (node (lf 97318390292645) (lf 1135024762902249558) (lf 97318390292645) (lf 97318390292645)) (node (lf 1908937) (lf 6715425586424339398702) (lf 1908937) (lf 1908937)) (node (lf 135805324288167) (lf 6789068428839538032652) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731789) (lf 3359083) (lf 7969876246530466807864) (lf 2214731789)) (node (lf 12148170899) (lf 1008908577555300380) (lf 12148170899) (lf 12148170899)) (node (lf 1843345) (lf 1008905279020630068) (lf 1843345) (lf 1843345)) (node (lf 16040927409) (lf 8191327223218675843084) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805780631) (lf 12214902838) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297269) (lf 112162266251316) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509769) (lf 9298167921729048674362) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131113) (lf 7305631310497920057364) (lf 8121131113) (lf 8121131113))) (node (node (lf 99517413499043) (lf 1116991671687872517) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196298414) (lf 136354475212896) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034775) (lf 9298276032309361573990) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 7969840199041750106134) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384593) (lf 3547567) (lf 6936768495413189017636) (lf 1384593)) (node (lf 34637904994343) (lf 1144052852877934716) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 9297996778346138517550) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 8191029985643268849676) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812127763) (lf 3539321) (lf 8117540274411494113342) (lf 1812127763)) (node (lf 103915996995749) (lf 123151745450012) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133264076869) (lf 9372080995515052818484) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 6125012664882062114830) (lf 2007251) (lf 2007251))) (node (node (lf 119859250946194) (lf 16644087928) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124557991190806554) (lf 126456051843126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 9150566957436944203852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521802424) (lf 6936768486617095995412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127005875364007) (lf 1135007170716205110) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366442483872) (lf 9371729710346070769708) (lf 103366442483872) (lf 103366442483872)) (node (lf 122610245099727) (lf 846761398985261082) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211543) (lf 8191075029336124031002) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 7969849208440028119066) (lf 1138823)) (node (lf 11879653541) (lf 1117004865827602437) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 9371783753541599313964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321437) (lf 972880880249536572) (lf 15101321437) (lf 15101321437))) (node (node (lf 1155085) (lf 3473749) (lf 8117414160427787976742) (lf 1155085)) (node (lf 8781442908838841073806) (lf 981879282806915100) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 9371981913024715604014) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 8560009903114404757516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 1105948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 1144052852273938460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 8486466144289054965814) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 8117414147233648443406) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 1008900883591462956) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 136353133035596) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555816989) (lf 9298194954321929224270) (lf 53332555816989) (lf 53332555816989)) (node (lf 2089087) (lf 8117540251321749930004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3244337) (lf 6789194540624220913696) (lf 1220741)) (node (lf 11745452171) (lf 126452763508820) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 9298122878036193493036) (lf 7047028807) (lf 7047028807)) (node (lf 16443285669) (lf 5903597691702104670220) (lf 16443285669) (lf 16443285669))) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 8191210149419573297200) (lf 9961593105863934074886)) (node (lf 11879686313) (lf 1135006070465789980) (lf 11879686313) (lf 11879686313)) (node (lf 1695949) (lf 8043699249423435006004) (lf 1695949) (lf 1695949)) (node (lf 7449731119) (lf 8560117989505461846028) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 138547391594524) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 9150512904345811009594) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 6789095454835348815892) (lf 16712130743) (lf 16712130743))) (node (node (lf 11208532131) (lf 1008901983103090734) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012849198) (lf 17046683732) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 68725718491165) (lf 9298167937122211463254) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523817057) (lf 7969714098252183502870) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 598041) (lf 3277113) (lf 7305793446681575456800) (lf 598041)) (node (lf 95119232770189) (lf 1135030260326170720) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 8264952088618760306734) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365787996326) (lf 7305577262904345001996) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805715087) (lf 3285391) (lf 8191327247407931654200) (lf 10805715087)) (node (lf 12550824099) (lf 1008918473160097820) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 8265105214304626065460) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 5903624714399380570126) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 13690830853) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 119858847760436) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 9372080998813587701818) (lf 136903762043033) (lf 136903762043033)) (node (lf 8120901689) (lf 8560009907512451268628) (lf 8120901689) (lf 8120901689))) (node (node (lf 12148088997) (lf 1135006071070359604) (lf 12148088997) (lf 12148088997)) (node (lf 12819308721) (lf 138553901154406) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701911) (lf 666609717308719116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 8560145016600784257046) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646761) (lf 3342661) (lf 8117396144929766834212) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 12214255644) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153036) (lf 9298086850338686091310) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1908937) (lf 6789095450437302304780) (lf 1908937) (lf 1908937))) (node (node (lf 14161191059) (lf 3391869) (lf 8560280146579838173246) (lf 14161191059)) (node (lf 101716973625493) (lf 1008923970718318620) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 7600977392753112088630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 8117261024846317568014) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 16912523388) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350227) (lf 9371954907919625748556) (lf 122610379350227) (lf 122610379350227)) (node (lf 1040507) (lf 6936804515414115024916) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707362447494) (lf 927843783054671877) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161584323) (lf 8043591158634331406380) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 846764697520144416) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326231) (lf 6936723453919357091866) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 8117540254620284813338) (lf 1204363)) (node (lf 15637815465) (lf 1144026463994478597) (lf 15637815465) (lf 15637815465)) (node (lf 127007486189767) (lf 7896134299634698403884) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321377) (lf 1044938474623098940) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 8191210143922015158310) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1144008871808172060) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 6863008549512073887796) (lf 13893198023) (lf 13893198023)) (node (lf 2056363) (lf 7010510422517748121612) (lf 2056363) (lf 2056363))) (node (node (lf 10256632912558071889926) (lf 98959536390151) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 102266124582956) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 9371927874227233570870) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 8117540248023215046670) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 1135001672419213317) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399665325) (lf 117661569302606) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 1035947767908483156) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523604031) (lf 5903651740395191353366) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 188423) (lf 3391797) (lf 7010591498306157215776) (lf 188423)) (node (lf 1417261) (lf 138547391594580) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 9371927868729675431980) (lf 13490512069) (lf 13490512069)) (node (lf 134155989450916) (lf 7010402336126691033100) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 927820697673220230) (lf 3408231) (lf 7010609525898806263864) (lf 927820697673220230)) (node (lf 1450153) (lf 981884780365135900) (lf 1450153) (lf 1450153)) (node (lf 15101190289) (lf 927840484922605620) (lf 15101190289) (lf 15101190289)) (node (lf 1958063) (lf 8191201122429109239820) (lf 1958063) (lf 1958063))) (node (node (lf 5972893719) (lf 11543085061) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 119858445107246) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 1144016568389894202) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8117261028144852451348) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 1144009971319816197) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 138552827412566) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218701) (lf 9298167939321234718810) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195139) (lf 6936723451720333836310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3391803) (lf 8191246169420499304480) (lf 1253511)) (node (lf 103915728511117) (lf 1135033558995271782) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 8043600166933097791534) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3424627) (lf 7969876248729490063420) (lf 11879456909)) (node (lf 33538930286629) (lf 1144026463994478620) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 9298140896832749518900) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7305577264003856629774) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 1089620) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 139650057355316) (lf 16711622825) (lf 16711622825)) (node (lf 1008925627905540248) (lf 981896874993287244) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456441) (lf 7231862348601457147924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30239724216359) (lf 100064484294710) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685090977) (lf 139654889193596) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451407) (lf 846754801915494414) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 6125039693076896153626) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1812045835) (lf 3260743) (lf 8117423166527531106340) (lf 1812045835)) (node (lf 105015240155303) (lf 688156) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832738507) (lf 1008901980485746734) (lf 14832738507) (lf 14832738507)) (node (lf 16712016073) (lf 8117261023746805940236) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013756563) (lf 3506557) (lf 8191345279398627213400) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1008926169741606940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 9150503894947532996662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1126035163149123762) (lf 7969714093854136991758) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 33537051025429) (lf 17046757502) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224218816401005428890) (lf 119859250413626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 1035941170838667342) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089211) (lf 8117396136133673811988) (lf 2089211) (lf 2089211))) (node (node (lf 3288670247) (lf 981886982274367546) (lf 3288670247) (lf 3288670247)) (node (lf 945866985711370435) (lf 9297969755648862617644) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1144036915530088654) (lf 1130524463755657252) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3522845) (lf 6789194537325686030362) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p33722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd42a8876aa4c71afc15a86d4a4c30d5439b876ca4bf1c4433a86388f9f239c3e7805aa4bb054403c427f84fe07ca921c1ab2486153292dc8a50fdb23c43f652598ab601e247cc8c31169237647c88dd0dd149060d492410fe11f8e47987e2a4af490c0d6525587123042929cc010712305a928d23b0f99493e2ca859f0b3635826cac0eb0241362e6ca85cf0ba2174c6c54d95a49e36542ed8db8a49f17742ef8d889b1b36342f08db29b0f175c2ec8d86a49b49346ba85991b4d49362c885931ac9466e153834910aa20da3ecd19b0fb1492e2098ba6a493156c923c4cf00f14916392872d1a592136475884c91bf23ac46f86e8907f23e441f48a991ce22a23edc8f10fb5490e454924191ce201291fc8c310c548f61d78d2c91431cac28588a10c8948ee47987d8a4730ad48ab523382ba038c03c4699a4721bcc34c86ed246619d436a86390eda18ec10e80e7007601e400d821d06b60af40ed52398de61bb433f9237889a1daa91ac0e500f148ce33a86f30dda1dac0af876ca4631b4c1f7522f807e1fbc090522d912613ea915c85f10952036473880ca453036c03c522782be01e2912c2b507d922de3c0878302dd05c639385dd09b615bc45b88bd10ca242c1b5868f0f4105be0b78170a4471e042e2416f803e05ba910c2c1057e01e290fc2af243b1afc14c521b86d648542ba5219840a072290bc58b0d4613942718231045a00aa8ecc77f0d92476290ac86710de22e2909c77f0e721b043d551f3a3e61eaa44fc8eb113d48460af821d241f039c03c514b8ef605942d0914aa41b21bc433520b909e230e46c88c2a3671dec1d891b2a413109432a5207a26623d2902c4db0b9e15b28dac62b2369480e06c80bea403104c32251ff8b5a47f635491c2a3f71e0c16883bb0701443e2258078a21b1e0c886837f221e0b5c16c91d0a3f3201c326c64d00b544363c186a1047208ec88651f7900a2156473885490b322ec42c51f58f060f2c3d747c98f922082299c7830d7614ca8f9c6f706f1234e4698696a3e31aec3d451ef88ca47728f6c6bf0529473e3c186fd05ae0b648e7858ca1e313c487848f78e1233423e2c7c511ed47ae3c18235077a0df28f4c2350d4522be48188aea3cf1e0c11d816906fd479603880750365478e35d87aea3c31af48be456181f204d22aec55d00ea15828efc39d0b8914ce1df87ae8a5b14cc37a852ca3bb1af4351446388ce118c01546498c5619228edc73b0f5147661e587aaa3af0f343d551d5842a083c31d48cf8f92233c34b51d38f121a5c47a8903119d1f1e3e388b6916323e445851d188d6473e234802aa39b118422e802aa25f44bc45851cb804e05b2896c3ad225947264608906a38f23f4444c8d9111147162df8792a387115404d8476a383135c2cc856ca37f1c5431d51bd846a0a628ddc82d118323ac46051b9845209da468c8d10d2d46de1d39146a36b104c32448a19186236445051a78f42469c13b51b3858e0d9a8d8c229058e0dba8d7c153025946b626a850aa35715b423b88af120622128d4c8af120623d2417c8d9105d469e41788d91211469606280c3003e01b409751a383e21b140fa51a1809207c4362915a8fa30d2402d88570c9b235c3e8430787e610a2141c0490c9a0a0c0f942fd85fa1bc4183519f8092084413f81f0814f00d412f80a6a33b1f8c8cdc8f31005466626e8586a32f033c0d3519581ee03d437f519385960de28c8c12d0e8604ba8c7c2c90669044e01b82c905aa044a8c6c6f70dfa14aa856c3db07aa42b40cc90baa317143c28a86fea31300dc0ab80788a4b194422285248ca7194c3515187836e076c8c2c7190601460e02583f908b6109a8c0c049045608b40f9517f8422083c131517d8f0608bc351517b82be11448bc516b845645aa292c0490a4945e6024821300f145de0798112a2eb08241a2517382d605b41bb85830d4545c60798157022545be115916d88be1a8a292c1f5005210aa28fc5250a3e1bfa8b5c6c5052d45a6025844500f1459e130915ea2cb03cc17b8112a2c7098c8af516186e205aa8afc035014d202e479880aa2b301248ac515b841e456a8aec3d907c60f7c855515b809206dc0fa515983ea005403c5157809208440fb487991e221e28aac77f0e6245328a9c4c300f145463ba914f0ae20da445786db0f9223d43c4514f8eea217443287c90f8e23d445b856f0ae21b643438788a29b1b241e287aaa2931dec22b816522921f2442e88af22970db43738572a293221423b51478efa1c543c7514586be0d8403c5143889e01e28a0d1410f1223d43e4885d11b60d9c34986e8a2831a14344913f8dd20d9c89ec8df11d6218289dc0f1023144863c085e5224144e64118887226f446c34a8478a26b01b42af511789ba1e0488b858d08d210a2899c90310b944c62838498a25f1f14482510ba2161632896c783045e0e6c1be511b8d52446a895c2cb060944a63f888e70fbd449e3c0845f0b151e563be845f0f2a1bbc2c5512586b60c02891c78109ba17bc890c4650b09447e3c084dd0bde11942c6511d920a217e47c885ea237026c1265119858a0d9a88bc46509ba1632468c8f911a14456163836ca2271de426b859b0ad924064818900a2231f1c485510f8b161bf41bf510d8b16442e27184e50055442639e87b0a20f175422a84130931) (ReplayFast.packedGroup 6 0xaec15b8078a58b21dc45952bb804e04b295cc0f902594ad63e6883b05514aa6296852b09c204b2952c5e3252b13742c2527f81c606ca93ec22906dd49e631c863d0dda1c6410b86a3049e076a935c6c70f51494606c80c2a4930894466521b87e610aa90cc8b30add485e3de87c291af115c46b51498b424522902c02d24a148063c09216a3e71dec90d51a78eee469a8d5c779235545063ba9140811f011404751d7855a4ad28e0c2d52549228631588a0a3631334924514b88ae452a0b8c77b02e1442e3c0910aa30f00e48c351a58e5648028b2c77f23e5445e0259116a20f1abc883516188fe4aea88ac62b25713f7e37a92949b2b1dfc93f49038efe475a479c18d255123c60c5927891d71dec7ef48e9807e365213fc04904fd239e168926a91cb1ddc93e48e38ef24812470c0312431236e02391a491b30ebc8d848d78ef24702469c15722c92326042916086d71dec1b54109805e0422322c62b0c89072e01881ca839b00c40e641c980620722202c0330809101e0198406814300b4050409d805a027204fc02d013d028e01680a2824700fc0914121807e0482092c03f0249047e01f811e821b00bc08640b3807a02ca05ac03d016902de01e80b683cb01040f241e78082079a0f1c04103c507a602081e8821f00bc087410b805e042a45ec77b2229105e02184168833010c20c44158086105220ec0430839106e021841a8c8f18ac32347d392061f4a424c9031091206e46b881a901f235c407487f91ae232241cc8d7107121f646b887e8f83239c3e0481991ce20623f8c8e70fe11f9647387e490df239c43e484790de211a414c86f10511ffe43787fe914722f44514899917a2262445c8bd11151ff645e87fc919b2364469489591d623a2420c8eb108121de475889490db21b443b48cb90da2332441c86d110522ee45d88ca90d722ec435483b917620ea40ec8bb1039204645d88108f7f23cc3df487391e621ca3dec8f10f7921a64788868902b23c440a46e991ca1ba246ac8e30dd11f5647086e88fa7236c374469791aa1a5a02dc7d500b51f363e9805a8f971f3402d47c38f96016a007c7c3001d1f063e0800e8f7f1efc007486790ce21bc48687a086cf1dec1b3436f8ef60dba1b4c77b06d10db63bd836c8f131dd43c447a18eee1e822b8c7790ae115d63bc85748adb1de42b6456f8ef215ba2b9c7790ae54ace02592b2893f012c24f52b1808a4ac28d7c047235d4a463bf9290a4d31dfc9345203808a480a90fc22b243d478e3bf91e2a3e31dfc8f851f58d9247d28edc77f23b5464602391908507084414151a1841e46828d1c0492345029e06f80a6860f012c1834561808e15828e2c77d238946663c09198a3271e0c8c95171806e45c2292c2150a4945de01b9176a2cf02148b3514d8efe45320f8c04903e107ce02481f283eb01240fa41f9809207e2215c04b085510be025842e8853012c21444278096109a216c04b08591eb63bf87ac8f571dfc3d547af8efe1eba3d4c77f0f511ec63bf87b0a2131dfc88441f7809207da2c4c7810b11161e3c0858687031e0c1c0458d8f0216322c2c7810b09162e3c0858a8f2b16f43ca47918efa1e42056c035015902a601a80a8823300dc08c4115806e0452060c0450181031602280c4a27700dc89d412f808e04ba098c047026104d602381348267011c09940c3808a030a05ec045017902fe02280be815700d405540af806a02ba08bc037022d04b6023812c823700dc08d41db8072076a206c03b08190de63c1837886f71e0c1bd437d8f060df21bfc78306fd1e4e3be87928f1f1df43c7478d8efa1e3295bc045256d35263ba8d48a5870e0c1f747bd8f7a003a047c0bd011a023c3514f9f8af605ba1fdc42b07f61bfa731ce631e4205f47cf52c1847608e437f92bf89be138401552bd804e007c23652bb8942185c26852b98d5a191a888c7770d66126c3d08891a222224295bc0db09464ac295ac22b01b6038414b915b04c9127e24f92b387f210a2958c08f017d4abe0228049052d4ab60f792889a931de43bd8d48a5572e9c2f08bbea4b31c4433a876aa46f2f442e98bc89b27364c025852c9b231c4491b47739b221dca6c9c7350a5a14bc1fd84289b2317642e98d908ee7364c2ef8dbe8ee31dc437587729f233b0c7c6818920a135962ac925895bb3e4456e8d650b3a35c2954c175031239fa953c15302a21dba952d29f004a03e40f9833aa5474a8c0c681911cb94a8e7cd81891da54a867468f4d032e414294fc04700920cea776ceed1c6e05f476b529d802e00640b64f919f22406e2d985a11b413e46578859916093b1e7c8901b02fa3b1a94dc03b24bd4a5e31586b10e5a4a5a94cc45523a54a5e0f0864690bb0af413547c98f92217294ac6ef0a221dba48dc39512354a4e15e822f04c94a463989268a51f210c412c8d910494a3622c9112a5171af436a51199fc23d1c0be8e869fbf08a488c4f459fbe3a140be8f44a51319ac3999266a50f4a0c0ee9285853e09da941c66b25031ae436a527f879249a293ec4db0bba15ba447c8d9111d49ee93c8e8b02fa3f9293cc175031239e293bc2db0dfd49d63bd8229075e0d9a939c627036549c601a803924df0abc1158264a4db20bc431513da27a1ba2928c05b24a2028a935c35507760cca934c6bb0f55499e35c8656a4cb)) (q (ReplayFast.packedGroup 6 0x218c1d68366a90717b49915481a64a10341f9852aa8ff179c3d4547d85861f4aa3dc3a50f2151e616486fea8ef089c1b35475844e2a3aa39c1b703e151c62f1852aa8df0b2ca3751e788be479c24780e122bd51be89582ff02ae0452a36c1d904c551aea338153025e46bc288832727f551a6335842ca8cf03ec07e93faa8cb03949395437a86e10329fdc7630eba1bfa093c025003e049c9fd546385c60722a30c0fd01f61bfaa2fc08301aa457c0549415017a116c3659390a8bb1b1414a41ed804a008406b814f017a07b4096542d82a650b2a2dc4f328b303ac0864485890a1a8aa2bc2d704720dfa3f4c34510b21fa2a2ac1550229514e32181e50836220c40f545182b6035c887544f8d9a1a8aa26c1890215495e92b8548a8970bdc08b54498e321902a23c8830fed50e6a1c8808a88b01cc2b2544383721a8aa20c11f0016078a61ac4450859308e61a85430a7e308a61acc2b0a7230d2a1fc15d0ac950f639e87ac83df1d0436281ef0cad50ee350826287cb0d5c1f2433989021a8a198c3390dee0cc200ec01d00f11f5646187d4a87320540f254378abe12d4213543581fe1bfaa19c0eb021550c6310855ea85f1d7428c8562a85b146c097542b81e60452a14c32306361bfaa13c48708195096076817d0215508e04280a8a84302440b6541f811a02faa0ec1cd03ce506e40a8808a8330c3c0da81e6a82f1b4c1f654158106035405f5413810e504607080a8a81f1cdc199540d82764ffc07787df28171fc40905409836a0732887c03b221d0036326805b0fe6220c091800d0829501e26e852ea80b44f44755403858e4502a00c0ef023d4ffe04080b49ebf00bc01980311ebd19963e688bb0cc94ff66698ced0e1a36ba669c7050e0e334a9fdd2bf0a5d4fe638f9140a43710fc90d53f7836a072296bc16525ad4fd631c840b24354fce0ac811aa7e30e749d8822f0de20dfa9f7c2d906fd4fb61cb911aa7d708d48fd53e98a72041c26a84faa7cf037405753e5829e04ca9f1c0d701854f863f187eea7bf02140b653dd811605b29edc0d5015d4f6635a87a0a7af210417453d585864f4e08382e8a7a30e749e753778e124dda8ecc3cb046a476437b8380a79f0b441dd837aa79b0e5c97753cb8be21712977c70925dd4f261bd837d0dee1a743d553c7846a0e029e2c45708f14f0e08384fc8a9719342a553c1915e1fe29a2c3cb2689152e455854a8e271cdc38953bf81f204ba9dec73d07921eaa9ddc69d07014e6e16886fe8e271c4c9cd53b9838a4ede2008640a76b041c0d053b380da04529d8c3a70f1d469e35a91a6a75f0b441dd8378a4131b0c39f9208a75b0b0c46f53ab8d2a0dba9d4c6e10f414e9e1c488eaa66f0e6c99b53a58e2e1e3a9d1c3bf073a4d243c749038e7a1b2448153a18e3e237a9cfc717074a1e3a9cec2d303e54e6e1a7876ea7331a243c453978456099a9cac22b05314e4e38c86fea72308ac351538f86aa1dba9c6c4d70add4e2e0ec8304893b116435b849ca71344bc2b8446388c61a8a978c71925e14e1e1c7816526ad4e16960837ea70715449bc53478f5a1ebc37b9346a7031cfc37f537f8e3218e232dc7110cb54df6348856ca6d31c2c3539368a6f7197c94b531d8e224c72994c3bd26514de639a9370a6271c2c98953778d4a1e229bac6a7072e09229b9c6a523514dc6389835b0edd4dbe0a6812ca6db076431d536b8e5a482e0f0929724160c4a9b4c3930f114d9e315872d11bd4d96165837aa4931adc924536384760df2994c23526514d8609a856101f60dea9afc7d311e947e68fc81a6a6bb01dc0398566a61f1a4c98751258e2644929adc6a104cd4d661638368a6af453c1b4535582a604ca9a9c8470dd14d4622d85f6a69f084c0fb534d80de01cc0d9534b8cbe18ea9a4c6eb0de21eac9a3c69d06f14d16364823522c94d0e0f09090a6830ddc351533f85960c0299ec14f02594cee0ec8640a673089c1b55337845e0de299ac2cb0dfd4cce04680c4a66308bc994532f810e457a996c1cf04c54cae0ad8078a59b117c966465b8e66196a0cfc7fd033d4ca61cc9192a64f1bfc992c3f708194c8e39c86c10f514c8638688de8cb719a432d531b8f8e15ba32dc6550cb61b148ea931b03e106ee0dd81daa63f226447f531d8e6619a43b5876d0a6e0d7c285840f0caa196c8d1931b836e18ea98cc3f3084d4c5e2df878ca62b08540f85313872a1e22988c7150f19364633d8d908817102c31c530f8f8e2352986c08b01794c2e22a91d2a61303e40a8812ca60f009c214530585320a6c11981f4a607136c29d91132603142c44f88b2907720ec3e652ff82ae045a97ec23506f14bee8d48570a5f30b6c010816aa5ef022c06252f5a32a045a979c7cd10760a9a86dc7570ea6436a881d10321ad4bc60ec82fea35346a43c452ef8d4e1e2288ac20d04024452976c7bf0fb94bae3f687c2a5d31c5431c52e78e221dba972c08b017d0ace15982b100f1238e32f85370ee1164e2c9845711c54b8e1e292e18d921eba96fc5c30f194b762de878ca5b71cec8a652d784524b5a96cc39d228d4b5e1c78789240e0daa96ac0db01854b4e36391daa2071d5488152d189b6167c967c4570ad94b362dc8584a5971b1c2f687a8a3a71dd4114838f23a51f4610487d0a5931c3c3b652c789ae0aee22c856c856f) (q (ReplayFast.packedGroup 6 0x131c267801d081957e606f8af0abef036498655f581ca06caaf9c0e10916508aaf8c15d036557be0ae9464a8d3129428994690ac9542e138950aa33b13d48ce558382b2560c08a55ed8d3a098aaf5c009039557a61fa840c900f20e440355e78b2a2bfc57685a7160957960ac95330e324fcaaf1c4892ac1562e070958aa287087c8a155e18126024435144a78c96129c214554381c2550aaefc2cd00555776244840cabb70fcca1355d9895a575e06d84d0abab1af422d86a2a9cf539c17455d382ce00aa91ac14f246948ae163831724560d9aae8c73b24d14cd63c1933484fb09f4ae7c0d9011d573622a8470a9230b24a4855cb8e1e4c5a9afd31305864d7aae4c6ef0dea1dba295c52d0e6a3f7c29555c7888210a2ae2cbc11752176c5e55105a1fe1d4c3ab91050442436214dc7db0fda02d4003811e85270a6c34e8292ab8717ac2f68b9eab5756acaded5bd175d566e39b959aab8316242c584dd0bf956fe36483c5046a0a641f09164ab7b56acada85b517a156ee1658399224956e63358770ab6f0b441dd9336ab6b56ac54255b3871a2b3aad8c2d10776566aad7c2d125f956aead585a70b522a2aad6c0d725c956ae5da85af14fd56a626e85f10b09569e15a921cab4b0d348c755a382aa0454a1580f70b155686011802709c605ac2c5559f870e0da2acac0dd15e302148af4595ab2a16442cb859515e1367657f8d9d2b3b16d46df559b86aa0cd2accc23101292b5eacc8aef0b622b5aaccc5b70b6a3582878d0f11f1d565e35c8654839303ac0e45595ab2a2c2c2cd8aeeab2b168c2ce8da6a86704e4a1955938c9a5646455854cab1f189c1f7558d90fe198aac5c489015556261a18662a8a702fc05e849104da514aa93c4272a4e10aaa1ac1012869561e12b86a2ab0b0ce405455838032004c0ac844d00f156062218078aaff12c4a0a557d9106016aabdc7530a9953ee07094faaaf312b406d80bea89b12a405f440385c6073204fc07d0312014c91d87e3013e100ca265577859e4612abac57b0b8955ce00f915eaae3057c3b48362aadf19440fa556d88821294213556b89e6101aaacc17d2ab155a60af876908a2158aab3c0dd0151559606e915eaac704243f18803034d4e4e1649392aac30fcc21f840caabf1224268555d8892157aaadc9030d92484ca628294aab301fc04f555797a62f44aaac7b3179d554e1108078aaa304f4106811f069221f642c87f4839304e443e81c8aa9f17dc2fc86c72a9b1cf43d5554b80fa032405a55498cea1b528fbd461025d0cb60d391f706910c9e193832d0dfd551e2218426aa8b020c06a80a8aa871224054554181e204baa9fc21b22d125fe4bf897b00f154f636387aeaa7702148b1553981e65452a9bc013003201e2a9ac011002e01e2a99d195022901c603680710acd54c630f84a129a954be46e88bf0c9154b622684a50a26109aa95c007013d0be608b82ed05f21bfaa94c4bf1ac9486e1f9921b084e549e36186568a330fcc20685192436109c39984b50ab9549604380890d45530e10794c2aa4701bc03b80ab00461032969c153277d2b7653e8a830bbe2a3256ac0d522bd1ec636387b095a717d4969428795ba0a1c56985b50b622b52569c28715da16dc6af42878b46166c2cf8ad284fb09f414386a2aa43141c090551f84820282959c4450ca24aca92bc4f124ad547642c8344aa37148407e812eaa3303e48d75517840e0c341a2551582b20452a89c4b1084d44d60389134a81307f4a0455118442086431d487da7c2042a001c87d0c9a000c20a54c781a6531aa87c48f09a10306046827d018146760c681a9233a042a8a1c0e72285543601984390c99509e2239426aa170204059550985f2535a478c8f11c8a05e47285507951a29e41d98a72a81b032ca06550585c2050c084550382720726075811e8017002c0e4550185ca4fdaa7fc0d5010602f2134c039006a09a2a7ec14d01e20452a7dc48b015153e600b805d015153de04180c0a9eb057c2218566a9e72334431836ca9e3055408d54ef8ffa2192a76c0f3023153ae064864ca9d31f6c05954e7a26620f2a72c01f0151538e09d8120a9c3034c95a54df86da537634a8572a9b74b1427d54d98572088436a54d782ae046aa63c7cf298d20ee41d82a4a9ab038426854d38bc22e8a6c6c7971b163632a68c2af0da9533e45c920d06d1533622c8570a6db1c649b654cb8bba174c6a054c982a6146c22185628a53148c29486fea98f20140d554c5842607d2a61c1b703b553061688741066952fe74e83111ccd52f616b823906f152ee6f78dd902fa05dc6f18df702aa045aa5cc65d262a19527f9c641043618e27adcff31d3205f47ad54b782d24d8aa50c731294152d607280e707d552ce06b930ca9631b4435151cf8dfa473aa57c6a1047208ec88554ada28a01e43408770a957154439a84cf099a45143b787710dde19ac24f852aa953117c2c253a58d7652821d0c3a127494dce968859f26e5529e267861b099a45143b851a58c564692a52c70f0f1d528e0a7812ea9430efc3d5549f8e761eb2a4ec1510265473e2c6846b239d526e26e852aa93316048865497810a0df2a4ac39d275d4e6e3c1939aa9271c640ec949187460bfaa47c5e3233152360f98332a59b178c966548ba47620d2a44c2d106f1521e35d91daa90b) (ReplayFast.packedGroup 6 0x499ab7bd5d50bed5bd62f891daade70dd435156f1ad9a23722facba30bea2eea9a5c1c50e2a4d2ab77c1951ce14bf61e592fca8fb1c8ca3e56e58b225b92b76c6c10ca948be3df8139245d5bae38a8640add3462c2ae564f89ae593ab73c03b00721902b72c5d1258d5a0626a9680adc706dc13256e182ea4012b6fc5b10b6a2b7a081c12b09c2040a0f7c66703dd4e8631593a0adbb1be4aea52c18e864b02b6dc04b257e14a408156d9aa4a02b2b6bd5610c7147468e886fead770b1c38496baab2710f4ac951d1859a4742b6ac1650ae55b4eaef86feada31c243ba96cf89aa5a12b66c6930dca0d9ab65c4650b115aee26a96baa80f1cd4a0356c98b364e32b63c6ef0b155b160be8e92ad87041c4ec56c18872564ab5fc7330ca95af62ed92c6a6171a9435b930aad771cbc8a0448382ca120ab4bd133115e135c0b29696ad73179c59f56b78092012c32e481b8d4209920f1c1e310361fcaa01c7232805120e26b8482ad6b06dc0f956b3a5ca0a62b58c02f006613f2b42c62b2d095abe8ca8118ad5b207400756ab88ca17942c45277804e00a493b56a991322112b53c8c1252d5a9644c88d4ad4718ac35788ccad43461c17e569f89ba1bfab4ec5e329355a6e35788cead330b5401556978ae61a541b556958d2a0db2b49d13311255a460b290cea9bf22bc89994dead1f007c08a53c1a19e4f040d0486b90d61fd290ad215219d5a36b32968b90c25a262b9869111bd5a1e0b28bcaac9f599486744e78456593c27391a104c55a1639588dea37709dc8dd8646ad071b0439c8656ad0314ec27d56658ef622cc45c88df241a1a4c1b750d188921032867c5992cc93dee8678f7b21a1120e22c857287eb08ac1fa822b2676076424143f5a6760fd4b3e5109807200d413543cd8d920f34884567ba89259ec31d567f8046009c0b543f787ee59eab3ed33b26da59ee225840ca7171c649c553ad8e464eb2b05c62b2c15400e04d86a904953dc606f80aa9d533dc4801817d1d5159e67c38ebd0312412ab3bc6a9119959d60ca81972095433e86884f109ea433a7bdcf7b09de3df2b39c157285559c611782cb073e0dfab37c23506f9473ea5791cf06fd59b637a858cacd72f5c5b981e1168d59a67ba900702fa3ab2b33c3cb278d582e0f0960aaccb135cb2f5663820e3e1ab30d00d208605dc75a565f88ae15cab2ed52501510fd61fa86a2acb7037c05755af820e3e021e3c3c72b5d590eb1f96430819472e01191caacb3009c08c52a18e2219a431d4f919f224a840c681911ca5595e7bf900d02fa3ad2b2ac159022d108e02584230055594e10981f2aca3038457850d3852a0a4c36592e49f93435c7e4850921a5434686a8f7f09e643426b9c5b30b3a35cab27c2672a8a0a4a273c2672a8a4e521fec3fd09cd593637e83730b15592e351846508be11ac2349203081a530c3205203852a480c14e5649a986193c31d5647804602fab22c2d72c1a0e02b21d63f00ee112cb2151d5a3aa07cab21c1db0c7559063bc84d711b9228ea5791cf07011436397862b0826547446a831111461432b1fc6411fe6076a34bc4570d2e233490688b5229515c63e38570ac7b0214056563b84520b1c0f0831304ee20bc427532d845a4cb28e8c6fd059e47442c6563988d600aab1bc4e308d216128a9c4c922a558d61178262ac675834a2b5631a4d258be375878ea9e71deca79562d8e621eaaa44c22f29114a1e9439288ac53111421351e188ca4782966c4dd25995836010802502d94bee22b859f25f554be9d886eb0c2e47c2a4bc0ad010e525a923c4cd248d51de162838528ed5476315952e800300fc00053858f064e129a0c7832681000e21a8002803b00ec00e519d82824672a34c61b28d1545e103951c813f050404f42f982ae0be2a1bc441286d4c0e3909302a5831e0c96043fb80960fea8d5c457235500360a5800ca93304eca8b412780ce049a9c3c5772931440e2d19386a1b7436c8815187841e461aa8fc2c72c5152e636094b8a46b011c91a5491869a524290dc0d12a3d10fe21f921a8a33113428c5521827e5482ad0c4692b4154c62409530aa0307f4a80546582aa5192a28c22128a1516e09f945aa8c7081ca31542f88a250bab01c4490ac557f60a9960caae31114afe44a7888a129aaa0c14d2a8155be1109570a9d30854ab753f783fa4fdaa25c1572895469635791a4a79b16d49e651158e4a4452474c13911d109fe108827e91cf1cdc47348d98ef62362469c03711a50a9e06682a729d220ca6cac73d1b29035606a960295ab020c56a5473841e51cab15c1552855030606c80c0a9ef0354a7b533b8e324cea98cc43f2631127e220849ea34306dc8d04307887e0c1ab14c22707620d9aa5cc7392971577e16795de89074e442418264a72f0abc9cb56278e6247c2b12c1650ae1588eab08654ac43177c2b8561f8cce121c31c561d845e0e6cb0dc3bf22c9485690a836cac3344bc3d0549385920d34a4956178cea58563889260ac271d0432e561188a2159a913c21d244d583e10b81daac1b1474098560b91ba212c189560582ae5812b04c0e1015d581e2268562ac0b5424a9956038106505436580bc801b1d641a440038086141c000c00d000600043f98122a6ff4dfc0ed5601836a072aaffc7110c7557f63288428abf7036c25692e4803b)))) (q (q (ReplayFast.packedGroup 6 0x296ca6ec3b117a535168eb939a826b518409a4d359a8a353a524c1c7149234d4a4a8b6d17a25bfc54285b5071e5aec5dd54cb94b6348a9fac72327e952569fc8bd0a843219c1b753f98f662f4a9fac1e1252e1d54189539990be1f149cc8366a1db236491f92969a9b16d46a0c38f2d7534d652487471a9e2b3c2da93f91a9a50846a896ff0aba350426a853b21de172c93491e30dd617342f98d350d5e104c45090ed0cbe4fd2a10c7b31a9d4fe66a792131a894f46149821526094e6e22784d09c130f7470444258e0a1092810c2292e95388ea3986589c4308aca364a5b8f663492524cd4914922e04ace85c51c46071c3828e211a4636fc585872309ae059446f966510c2296a710d59d038e1c143d98e21161a34946e0838f09ae500a710d59d0e0a1d1c90990211786135ca01838f2ba215747108af6a043071c3828d1b1582348426b838f27f135163d98d509493071c3a38a490b8a56746a282c71a9e1ecc6a895d10aba3504710c53b2e7935166918ac119e20e3c162969721ba328c47a83a3279a302a697c16514b753741b74a499a8a0b1c68d48ed907a0ba23a4c77b044e138622a9676884b135429d8e2111bd0f1e26b86b30f42241445896f12e220e0c2c78792838f1d240e383bb1701071eba183c7073a58bc1e3974327a252540e385690efa508438a9434878f0f1c52481c7150a16743a484d70e0a3504a65853b11da32b408384fb112622bcb5e88d71a6a12dc69743c794921e5c0e385692e861d1c810949527a20e741688743284204ac270833506760d441a994f5078e17ec90484252c2214c2524c74914b623b4b938a4894b75d0c3a19021292a4e8c11d823914b2296c95f939aa0432e043a4c1c70ef215a43a3836511da1d242ae8a8502ca1674a7783c3204153be0e38a850b3a05943a387490aba23b41b287790ad253bc810d69b0e3a5d0466b853b0bba05bc2fc9020ad3716743bc8db919ce1c84ba054ef838e1d242b497468e9323b40e38779150a1674a7783c30e9153be0e38a850b3a23b43bc94ef0e931d2438e974116b11d262ce877919ce0e1c3a454ef838e2a142ce81650e8623b426b97430f5a17342b7914707062d642ce816509ae1de4083972ca98f237c3e38de58d2215ca6b4c155036529265868d512b6e2922645c0852acd292e16282ea94931d1c2ae974319ce35446218db9020e0e449e8839d0a7653b47c2430187760c02476d39f2e85223629d8f84838f5d4cbad81c7191520a638a92dc838f5d0c1ce8b812e860e941d3839d07065d742c785bd0f16071a2a3d4ef0341071e38e87770e8e2a14b4d855d038e14ec5ac8107058a5d546f28119004e0094b21454581361c1427d88971136226441287ff11da446c80181a3038a0a7c0d2863b07da197c19e875a838f1d1c2ae871d0eee35a45258a4919ae30c408382c5044e026c9db8c85056a07bc1e096091b6a18ac0e38e5929ae53c41f641c78136041c35487050a8a151c0e3888d0dd213a423d41c781361ffc41481a32236400c0e394c6ad372a14ba187770efa1d0c26e96230dfe0b54169963f2c861004011816b223e2e4c5948bcd1746026c354822708aa5a6cb8b575f920a1e82baed3112e85322ebad97432ea60e941d3839d07061df46a28aff19ba1c5408393110b1e170c9db8c8b28871afc243847f0c82510cb1f575bae4e2f4abacc7212ea94ede1628705076623ac430887710820ba41758757038a4edc27f44f7a2364ee427b5757abc205aabaac70509aa14ec3e9922ca58b13ec962856caea7451cba157518e2e1e42ba7c2c9069a0ccaba4c6b30f415d0e5e887b32e925d0aba6c6670da95d2e35b8455119d5d0e3d9974317a544fe710913eae871cf4ba1574987862f4a3a4c4d70e0a0b14ba081070e921d2c27d96a905d15d1e39e87ab0f5a1b1c2fb5745857a0faaba1d26917a55d0626b81070e0a0b140b283872e5a15cc34a8691227a0db2b9fc2b505255cf62e2959d21dd5cee34e8266ad43041cb5057398dfa5a64234858cad4323ec43b84fa86030b44b508399069a4ca43758741297a0c048ea94fd06615cde20483feac7358dcb1c8584ad3718acb4d57358d5a1922b99c37b29da3e1ab98c5dd1775598e1ca9662878f0f1ca5e81f2ad4356dc1688399069a569419994fd2d415cbe3828ce31b6a041cb4054f58a5e53d429a572d858a1c1445988b90f8e21dc420920d09f60ba41b6874d0d262352ad4c45f2b515cae38284d50a761c8470b88dea607104c981572981ae02fab93c73d078649a2b4cc2d32d315c96a0a829687531c5c1d4878e84d31a84234846b04d200aa6bac69b1ae95c8e056963d0112162ab90cd252e3f17c4a43571d8e761bfa6bac4dd0be2163256bcad71aea16cc585571b807200dc1825719847a1a8a3d8c5f30f615c5e4428478ac471ae433396230c715c562de8792ae27078432457118bbe4b1ab78c77b10be5bc205bc7db016d499e3a0926682e305942ce8170ae1f083c0f954d3a9a62eea9cdc715273545be3c086bf22dd44be89782baae1b2f4c5e185df174547a635f91e8ae1701f406480a0ae131afc9c8559d8b2a5674af357078892159ab82c4450a595c0e377853489bf14bc29684df08515c063bf86c923d15bfe39d85f10f595bf62f9926aadf72d649d68b6ca3e705948f956f98cbe) (ReplayFast.packedGroup 6 0x23661638cdd18ae135c0b2859d2d1a23629a3c425075a1c145c082c7150a2d641a18387020e0ba441e913326b24d160b28bc288e3335c9cf87970eee1c8c21283ad038e1c141e792631052197c5428b81058e2d641a18387020e0ba4421883d108e222489988ef2d9a46cc3ad8b930dd21a2434a85b309d211c2968c383228d15162a2878c9a432c2c21283ad0e8e15746db853b1a4238b28f3c343227b041c1c382e89c5b08a416387230e0a135446f886111b20d9c0c3817f2ea936e60ee96f89b6717cc232966d2df934863158dc90d725d3433383d71c5a1d547054cfd86ce32e6903878898e71ae4ba6499790820b9a212c4251b7123fe3829680884b109469093a317a21094690853318e6109447f8d21274632e4ace877507360e641c181c70e0a57446d9899711f621dc542972f0c565bea65cc42511fe0e6c1cc83831a4217c467e88fb25a2265e3ba87230e0a1e244cb868517f22a6461882c3197133f6382884116b22a141a193d498e7484c69048ff884a23fc690933712631bdc93448ffa27a109469093c9268e24c40b185cd17865b243e38a8511fe4f345944931a27a24c42128d2127924d1c2bd92d124d21bdc5948a8516b20e5c0839732932f4da49e68ab2926344f42128d2126924f246da81c52326088ca5e82cb2e364d1c2bd8cfd296e4d140e3921303f24e8c498802b132e2b5c59491e711fa20946398a85072e4dd486e826f212d31ce53993ed18e5479e9e68a84932f10248f3493180ba017c4cb893115e206cca1583970b6a59e2968c5b5150944fe10e9188a27b109469093a317a136d6165830501e651ba690c42525b2525268dc35906ae132c03c4d1586860b0c1ca93d299fb0b640b3837a99c7056c0d94cd78f662f42662d3d711f5323e1558e20949313749c045458dde1612273c38b2a3d138e15584e6884b2e043bd8a49038e4e7c2a28425191e138c6928ca31a42346c934871f0dd64b443c644e3991e10943a381c7149253d42a2939f17021dec3be87050e461c548a393110706163c2e19443198a0d0c2718bc32e822a92662c2c70e46339c62b95d1075e335a647c4250a8a29249cf8b810ef6071c4148c8f19fa328c6909721158216cc162862b0e3e345465cc1072ea9323e3828a49170210944148747038e53d42a2939f0ef61c8c1638b590686451c98882330706163c2718c93191e2a94ae8862b020e5d5464244e3858e0ebc475962310c110960e38a49273e2e043bd871d084a138ca6e8ca289c7109438e8747038e2924a7a8545273e2e043be8705058e0ec438a914726220e0c2e184e30686510cb1744e3858e1dec6718cdd17f218ac26b913d2a3d10963a381c7149253d42a2939f170210946518c0b070a2b04083871526224b742c78233276e3182212c71d0e8e071c52494f50a8a4e7c5c08705058e0ec465c8425228e0e0c66b83432c5e08ce38a939f0efa1afc9318cc50cee138cb2582332c85335e3a3855d0ef61c1466b8bf909aa14ec113913e884b1d1c65c855d17020ec4163871d0a8a29243bd845f0b7a4b743c986ef0706162c2c281630b9a0da4430920d084a24346da86ad0f4132e65c083b1058e1c743a381c7149253d42a2870509ba20a48a3838319720d0c662962fac462184a3b88eb17d5588e420884d05d20c4c0838b0903c22a92662c715273e1df415a86bf24c64f4433b92b72bb2592c2c682332cfe590a65cd14707061c54414874729ea4e7c3bd8ce319722fe4559862b0d5a089ca8f8863104a138488d8cc5038a447c31d86410cee59fc20654f5a73e0e9c15e83eb07ce056c1b194d9843257b4a6c465983c2218442683128a8b29249cf8b810ef6071c90985451a4a339c39186591b822c346c4c59d2e81196652486b9273e20a432c454594924e7c5c0877b038e1c746c48ca30a8a537668d931125a3163cba08ac08a8b2e040e38a49273e362465182c50e3a1dec3a392d10aba345426a853b2622163c2de8cfd15820e1c08397550d26385c1d3878b0a8a302a968c73f29ea4b4426e94dc9b1329246c48715262253beb0f85c29b67135c26a8db2a607241c3d04d898d7229249cf8d89096e196638a866725a24ec4b2496d70cb1362635c8a49273e071c3a38d8926060af416087150cce4b44b2486591c4f11042684d898e8e389c2ae8b8107620b1c38e86b914921dec3be845f0b7a4b748b687930dde088c1c1858523661734430920d084a2434ba48d889c4f53bc5c0871d24261c147138667241153be26e94f50e7e2924a6e92d0a6071ae436a866d0cde4c0c26854dd8d721df422f85bd22da162c3c98091074e08f4a65c02502d50f1e1d882c70bbe0f1a476c1070fa623b2713c3b10bf65c3471394cb09ae2f0aa65c3b1058e1dec46f89070f421acc5d1530380da03941b183eca5a31c54b114a49949236e60e38b6c94b711649814a4994922e041638db914b61dec38291e31786484cae884d717a24b445dd537d91f623d446f88af26f94b462e685f7179a4d9c25b88b325a22e4a6dcc1c729ba532a52dc1c716da36e452d87050ef60b1c8f192130b9a17cc5e68bbb17461354286c6af0a1936e60e394cb14b60ec46e68db909aa0ec41d78c93058e1dec38294f51b965a1447d94eea9eb199c93154ef961a16d41c793cd0f12310c352916f1aed296e5e896ff038e)) (q (ReplayFast.packedGroup 6 0x1dec43088650f8e0f1c5e4468b85d213a41c187b3076212f4345935902ca2f22345c86110ca21043e388d919be331c241c59d090513ae35985df0f410f1e26b81650b3a5a22174c4bd074a0e9c274870507060ec439182c70ef61a2c54b8a932a3e21844328841109a22543e383c706860ba41738315038a047438a93170c8218ecab0865f0cce1d6c29b84eb0a5a4e842e68ad911ae2c021e3caad078e2ac254bc38309d20e9c1d283b12622163c3c585bf152e1c14391886310c22194444882510821f1c46c8a9d078e5a446594a9d97ee330c65b822701361aa488d8455277211e254bd3592a3e20fe0b28b268d171c141d88723058e1dec41f8a9d09aa5bc44828a932a3e218446f868b0f4217742f08ae495272a5c1e38a92953b2bd41e38ae2907f1c143918a9d10c2210438a931111b24c5c2c7883f076205c45fb8471196d2a7638283b10e460b1c3bd93592a3e5b340b28bf7185e236426a9352907f33041e38cd489d31ecc27487c98b764c42374c5870dde1e32344c6b30bc21e82274c72307061c1427487c907461a241d884bd0dd11f26274870507060ec439182c7097a1ba441f96f109aa336c46c8afc8dd3241439192ab0f421acc5d3468987620b1c42f96f12a3e135461b44e995161f249668383076212f42748b5d11b220f466e8b4689d31c141d88723058e1dec5cc85b324c6197c5ae834311b2210c41e8847111244cc47791b32d9a1d6c5d386890dd213a4ae648d98e0a0b1c8f347c987464b3425e8a8b17322cb4273886311121aa404d85b308ee11545d3419f8f66067a125d0ab07dd067e9ea81c70f92067c12582bd11b253c41f18b5d0e461c141a18c851539236612582b511b12a76163877715fa2a7426a9347070a218470388de91b30ec43cb830927022d7454583cf29ae32ea125c3b106121d1c12581af29e223641ec836300ee158c25e86250c3e4aac87890f491b3092c3cb830927f22364b24424b87de0cf41d882c70e461c145ae824b0b9a2a2c1c3913d107a240489987a10d1e46ca125c3ef0e8e092c2dc84bd0c420fbc19e83eb07620b1c3cb87770e460c2438283cf25562d745df8ba717321354359845522221e840588907109a5cacb428313070a2f5c0ee916b16594576115829699770e1cad7424ba2ba057c314419f8f924f540e392cd033e0a7c15e8cbb29e20f8c5458c85049532ee18482bf0e8e32eca21836299770c243cb9380849732ec5ff86a90136089c1259346833f1f249ea8309038e1d1ca5b81af033e0d8c1108625254a2ade34d86d4833f53c40d881af034a4b343cb83090e0a4fe49f6959d015e058c55b8c8519762ffc2d9809b268e0e2c0cf8864956f0b1c55b8a9d06860e149a38eaf214e21841208996a96f071c9ea87c9296d53761c38c58a96f0fac1f7879706120f3ca5b962f28870544a2154b786121e5c1f583cf0e8e0fbc19e83b1058e1c8c9a38861109a0c5408e944306c6088493154438bc6137403a85530a5a14bc25e873f222e59fc21450ab80de01b41b147c9838e42aca6e87c906121e5ca2183cf296d53760e383090f2e510ca6e93f8a96f0ec43bb8bbf15162d1c716838b1c1d510e15a94e729ba23661f781af058e1ddc3a3944300ee158c5df8a8b09ce0e2c46c5443835e52da8aed6070c5142ae9ea81c722ba42aca2187c8849f093c35147c9857a2cb2125c38b0f92092aa21c3090f2e0f3c11f92cd0762596c545838b1d72026c5cc50ab838e1e5c18493f906b20d5c8558b2d2212510a855c1c7044e08fc1848797259a0ec41e783eb27ce2a2c273838b10c642ac75c88250482588c83c515d856a4574a73d4e72c9306bcb17d3ed1659539e1f7835906ae4fb44d189a1248d457696683b1058e08fc11394e727ce56740b1962b06de218c4128a8b0716588c17e915d07b23ae41209078ac474b340e2911b173156762f186252331539e1f794dd86b20d5ca5bc977288725e492353ed8456442435f926304c64abc9f653f9879e0f9a9f6c21b248d4f5e1f7919f07d14f563d98bc8a7a718ac3ea9296a76f19b439f86b9084219529c0c3ef26930fa415a83cea68f0ec42739477156d382e11782669b831cfc2974d75829a04c20e3c1c7084a2db26a0cd752de932161a18107070e3dda46cd72b10c111c6273822701361aa44318889104a446c0e28641080211ea212c42508e24d2464284710e4610941d687051a820f146e0939f11b22a126e0cc852b3a2a145c08bc3084a0eb438284d717a20e3ca0148d997020b1c3bd8723084a0eb43828b4111b20d0c083838729ce23aa6a0cd51161a37043bd82c709ae0594697c59d2cca5a2c6974c85990a4b646429347273e10941e2914707060f44b8f8e0b2622163c1e983ad0d7635045c0974d0c565b34b49972e9c171d1c2ae8723084a0eb43828acf154a2acc57b877b058e23ac1a184d50a76218470588dea68f11c46a882c708e22c346428715084a0eb4382939f228e4ec41c18ce718860d0c08394e728ed32162128c85077e11c45e94d218b064d0268ac7051a2932162129347078a0eb435d96f5150a32145c0877b177635346904c85990a32429bac22919f9350621283ad16822e043bd8e2d177532162da8c6b1a8232129a4c3bf17a54d1e23893f91b9911c666b92d908e1337689988ea88e3335c9cf8471268d) (q (ReplayFast.packedGroup 6 0x323c5874d73a28e2a2a576c3830a16451c5cc48bd8a1629ea271c11d1796138c5768705023a1c8c16388bd151a2c1e26b877b02ca5a449879214917b135c2858705023a1c8c163877b18362b7c1138d7302ca22f2271c11d09c646dc6e344e3823a1c8c3bd84e307460e9c58b8d8919dd2bb608e8aed070646341c5914718992bb61c1811d047e138c5838dc7070e2bb2271c50b023a1c8c1638309231a2a5c1d683af09c6451c64e518da28e2c5a8b5cb3f075e46326bfc7050e460b1c3bd86851afe45aa8c6cb91177216c4b5d516b8e0a135c2cd9402a2272ee4b688bc49b731aec8a683c5056a498c39c93d1089e5762660c3c5056a0f9a642c11d1735108639f86b924121b5432a82c1084213423d8c44d09a1142e642850a8d0b135c2cd937d0f121a1434388df1166444a285d16b19821aec6dc850b15162f2408388d92dea21145df889911fe16a43d8516b9052142c1a18db9098e10942a187050e462a0c1c388d9107a211c89988ef160a1d6c61f8b3e9b73131c660877b0a161c8c6c484d70ad20d0c3828425225e45ac53983af1abe1c8c38284d70a861dec2858d8919820d0c163873b15a629f4b7288b3109a22549d083130eb636e4543516ba29a1cec6af512f858e1dec99192e323c62a1c53983ad2c1544461149474a1e30eb47164e098e725bb2660cc851981379608e8bca998304745ef8cc1023a33564148bca99831dec28587231b123582285c50b190b1ee43d8c4c7038d142e2858b5d0a161ec46428de5084a2d5c2a1874719824b742de855d0dd6453453a85a91c521dec5988cd516a937962858b5d1b4f16fc9884c858a16369a3d8c50b0ad2369c6f2826d0f622d7464292e31abf12dc2fb47b18a1637946d38d5f0f6245326f2c723058e29d454b83af1661369e08e8b5e9b07117c2de85448f631bac98b450b898e10942a187b91b0637946d3939f1c122f249cf87050e460b1c3bd8309177e13543d888dd113a43c41d6921323c62f5c2e685f32496142a878c77b061243c47168b468f6318ac3d88bd6a1e31aec3bf83c525c60ad493192130be64f44265941f22d93826b8f8bc89b4f131c21287b91b4d1ec638c86670f6137966c184c7084a1ee42a187230e8e0b1c1b285690b2205bc6d38165152e0eb49cf85c5203e57442ae4da7a73e2a2a6c1c4c7084a1ee408e939f17bd35fe1d685cd23c5358608e8a8c9abf1c1439182c70ef6135c5808a8b02ca167454b83ad075e2efc9098b4717ae4b8cb4285cd2431356e08e8bde9a5f0ebcb5d4c37916622e446f920d0d260db245ec8bd10c2531c4324b0f8e460b1c5878c37192933861c692ee99bb18ac7164cdb870a31323d8c7390d825bb431c86570c764c64a3983c50f6133561d78e2c999b085c1f74cc38bce4b8a38bc71728f533062de95a8997f45bc1e741d9857a0e8c99d81d928da217411895429977199c31e4cb580da13420cfc3a7033d321639d939f229a2cc261fc65f24c530f61d78c5a986f0ebc54b4c2f90c20db2612c77f0e761bfc29a918d183b054c5fad4610259003e45d800e960b0b1c93a4b018bd6521a57ac22906cd2bb661f83a919c12ba611681f08aeb217c458857495cb14fc6cd4ae38d7e5342570c6b309c1118e35e84629563010401f8316955f0594acf4575a75615d24cbc99710c12ab69dc911a952f059454b419fae2a1df4a7a819f153b5c241e74a978ef61c1426b8d2e952b13ac2ef912e89d331cc8ad411d89d21ecc3db811d084a369a0cfc2bd0d4211aca088266823b2a7425e8a95023a0594263811d09d21ecc1d88723058e0a1c0cf836f0d2a2a5c27585df27112a5e6ad8d830e0a593a0cfc11d10ca2a5c3e3819e953b13a43d98a8a833f1b8c6f2411d89d21ecc3db811d06ca067c6d04a9789d21ecc1d8872310c248344868a971b4213ac6c14a9789d21edc08e8723058e1dec1b28705033e135c46f4a958f6613a43db811d06ca15a40cf8bb489a70af4269826a8d1708ac13144e9823a451a269d41304c511c611586bf055e0a52174d20d121a21943e384db0bba1e843468574823b1ecc174811d17690f1e11f83aa862b06d4a1c81cc823b1edc1748383074e0e9408e87010e0e4c442c78ccf262e2abc5fa84711969047617487b7074e13a45d782e907060ec439182c7023a309454a816506d2483448684eb097a307208ec72305d20f1c345834309a60e943be838307621e5c3a382c706ca0c24a8f8861241a21044268895121a0b9c18a81c5023a2a5c27587150c76190498b865f0cce19dcab0875b081a14dc013802905b61bfc3a2852d0b9a17a43d086ad1afd2a5e576871526224c5c2c784711abd1a2e1d2838307622fd4a8f920d121a12f434543c7878e0e0c16387b705d21dec613951f10c24e8438a931129de3692549c1650b42597a1e3c4bd07060b1c1d887232de224141d282e90ef61a2c1e384eb183a2b84a8f816526222184b32858f2d110f1e1a1872307060b1c1d882e90ef63094a8f886111be4e841e38c731b3d1a2e65f84eb199913a61d387b705d20e0c3e48c2715de1c5498892dd0b1e11c46b043c787a63822174c2e90f6e1092174c2e909d21c143d983b10e460b1c1e38383160a12f426b8ae92de21acc2ef975e878f0ba427483830d160e8c39187050f660f1c1d893592a3e059461e43c7858e) (ReplayFast.packedGroup 6 0x474638c878109ba17c439d91d0a8871c943d046598e5a1962a20d477287b4474344532189ae4c8223dc6e30dae1b74372914088e711ec3438472a8730e34a8f541fa42607ca1fcc65d0cae0fe4b14526d875e2c140f0926d04ed265e16293a707121c2c4cb541384420d8aa08c17d05d5500e16b8239070140fe7588177207d4fe638c946ea36b1abc8da53f588b258829f7c70d020e0baa9f6c11929da4fba9eac6bb2c354e2e2db86a526254bc66d986c70be60dc43d7439f873e59c4165938b2ce64bc29e2c7812d3d4ee61d38792a4fb1b9c36f83b310ce49f29d5c719007200dc18153a98e320bfcb028304a40f481c1b65399878650f29c4c3c32b49437e7c284f521bd45fe8bf81f6a7032df40cf8b68a6fb067c5b9535f96fe067c5b553538b5e579a9a5c1b904794d1e1cc83cea6771b5407384d0a6174c2c5c14d438bae350a987c3b3168d34ee69d811d1a194c2e08e8d26a547150c0e3528d8b722f2293ac6ef0dd651c2925c0f302d548565c39329168d42be8578f1704e2425a632cc65076231b2908c5df174946a6946859b235145462d1838f22a147fe3bb86b308aa2334431890927520d9a8f4c3a307cd479e407885685cf0e3c1d882e6a35714e46de518d8b6e4c2a8bbc1412ac545b635f8748a2d711942c65139a21a18648e7512f87320dea889c6bb28fd43c62ee961911c9389e3888e269c5b24043444e29ab421032713c6bb0e623642704c7430a61379615e82669b8f0f0cba34d918cea552492c8d9124221db26dcc44f2aa535fe2d086a9013646aa6b9c5a3160d35ae1aa87370edd3586b72810709ae536a6adc2c30e1a23726a5c1c5237d337610881bd04f607c240cc7f110325102661c07d0165096e12d94c2997304cc096873528c13256387878c991f097cafc4c8982aa45da642ce89032e3d22638c0230042590a629c09b0d5244e261fc4d71a952e56056963d04760dfa583c4db0bb60aea524c1650b2e1744a6648ef8b424f1246cc5db26e50ae615c94d8862b07f418a48d58f0647a22fad5c30be922f60c496748eb708e4b2247498f0245b2006c20d00191c16066950a824f017c093468b8746323a344c7270d11142e3c08a4889ef1c94b9a44e3808a5142212c70b26bd0fd6101945284670aac345419f8e0a138c0cf87b9038e08cc2f383f5084a16d41c78cc309ee1a943c488f522662c148f183ad2d762cf227bc7050a16138c0cf87b9038e08cc1fa84250b6a0e3c66185e726460b1c8f183ad27325aec42588bf1ad64fd463844258466138c0cf87b9038e179c8f183ad117a16c42128b072d75109654083f58466067c3dc8b01038d0b9e65c93588467067c08e850b2dbe1c146b0838f04662354352878911ea44cc5828b488467067c6b0838f023a142cb6f87b9038e138c3c087050d7e0ad463984bd11aa1a943c488fd11f6210446c8bd917522d7c31586af07ea1d24597419f89c6142c0cf82e70eb617cc1198c730cce0b047138e088467067c271875b0be60d94119850b05ce172cad084f7084a16a42a187470d765bd42ae83090a8a10bc87e88ef075e08cc0cf84e30d765bd4184850b0a8a1d6c2f984f705ce10942d485cb0e8e15742a183652b4210bc87e88ef1c521dec7168bbe91df322464a841318ed1d6e27b82e7084a16a4119850b0b96150c3a3819f09c61aecb7a855d1c521dec8f1875b21e223ba173c4f7033e138c119877b0bce4c8c8f183ad0eb60b9c477c19f09c61aecb7a8233177d1d6e0cf83090a16138c2a28233168d151697185e71b7113de1198a8a85cf33745eb4233833e138c28587470a8a10942a186bb2dea4e7c2ae914726221c541c183a70b1e582411982e709ee0d0c0838c53171e026c75994d71cb113de11385430e0a1c8c163877b0eb6026c5aa8ddb09aa13da173cb1b18a62c92119d147074e0e0c9cf819f09c6151421285430a161c1439182c706ca0c2453a834305ce21845828a7128ee0eb4539921304651d6e2858b4e833f04745ca8bdf084a150c2718705023a1c8c3a382c706ca0c249cf819f1ac216a444a88d50eb6026c5af8343020e314c1738bc10ff6221c0d091ff02c6447c5d4475b823a4e7c18483650e8e138c0cf88950e0a1c8c1638c0106862364173884710c223bc582875b187e2fba44ac38707163002173c841112a0b9c9a5875a98a7041c46c96a911fd2e566ad87c909c52a5e95190671eaa065c74a48d58a16321232cc2c70cb22c122a2c5e70b761e342a286eb0d3651fa27bc8df11aa208c44c84f689c7142c38282c709c61e143dc8287038e2a5c5ca8b0118a60e3c5c886a50f1223ec8b591130e724532629ca9715052e566f28a9789c62a5c6bf8b0f871e2c1e1c4838d14ea07645384a978e461c14271850b023a0b1c6b0838f160e2e6a271c4e3152e2f22271c50b09c62bb62e1931089c7138c5768b01152e2c3c2d98b95020e23644228bb9113223fa5caca97273e2d5a587ca970a162e42576ca83152f0b1c3918b0f0e0a2bb458384e30a162e6428587230e0a135c2ce82c7152e0ebc1d6921302ca1dec6c48c530f5e17349c688b327422e52629c6c9273e314a587c4e315161c8c38284d70a164e7c53a93110686170c30b912e95db0e0c26b84e30e0a1c8c163877b15da35cc6c48a972d220e2c1d688b324264e848a38c4519d2))))) (q (q (q (ReplayFast.packedGroup 6 0x297432f872d03c24f4c84984ed1ecd004e4a4806900ce0194b938363006a00e442e8037007601ac0098b010ac6246c446834321823ddc861893709e624aa446c03713be2784490888c926f00dc7bb810712bd246eb7f891b126e268248dc3931235004e51a93ab0f72019c035856700d20d8cb7f8037002628fc7b092a305ca3df29d5c06900ce0d8cb7f806b146a159c9d587b900254eaeb7f8037007643047bb90c30f7213cc51f406592ee01929d3c18902ea39d2936c22924d94cee08385a90a863e5a97dc1e123691a5e3bc8696a5271aec36a51f3876608a48f9498b8b3a5c424bbd6ff131625da8d4c2e505c63aba895c719225505ce2bf8172a2b311fc99d4cfd8e1e4ec250cc10711fd262e3d9898b0076497c51d48a18d7222824e1c7030e1627424c5c98b2536270a4ecc7090bbe46a24e1c78519fa4eac3d989d913a2270c2638a18938700444dc87770b621a945118a5d0c5645644cd822507264bbc47e8ae11385456600889b9006a00e415e885d252609941c18a0304460ecca294cfd8f6627a265dc3b3274d262e3d99159076a1c243c28cbb25f60b1c114929b13b2131c50c85b10d4a25bc67e898b0712274297dc03b24be280a65dc7b322b21e1401a8039252632ec94d89d913a2266c2638a190b624da447e88c324e300e401d863d1446197c94b8a5ca2b3004401d925f137132ee01b80390e320e648954a23807200ec65d49c3897a288a4c5c719006e00d401c89c3023a4564895885d131545661d183991315270e01a803913360e8c42e49219242041c4e15109856a0f04b8b4011a5360042880c4d7152925be1d8838d2cc9004600891010f6625ba7b0c067006e00e4035856725463d8483d82e120e94406b7f897694af1d5c3aa910093b327643d987b714ad27665e787b514c5254e7a88e9102fa3faa4a7c6a525f51ea630a87a8802300448aa80648adf533c2b743c79ea65b147f6406580d601a4033806512fd0046008894f2e560f1c16e834d13b10f1e4a792710022254cb7f83c692a7253c008972b2dfa28344a99109134e290c01b80351272569472896ff013629642638a20940f39447a581771e7127b60a38f7c93b32764164967492a70e0cb7e910913b20e144d3494f8022257c4b789531206067c4a749d793da067c503497badfe27b2008c97b23b225ec9de83cb046a1b24033806500d201ac90987af22b2004414e401393da275c1a18a6280230194009801127ba17cc05f53bd8d924ef2b95c9f11486299c0cf8a0cacbf1a9cb2f5721885214d2b8dc7430e320b249e2571786aa0fb2884c2ab22115bfe38a96e6a7570b241a693aaadfb1c64164971aadf7012402286a10d360a72b7cc9630bc22572b7ac95d0bbe2592b76c077083e07caa75c02d007a53aaac4d1a3272a07c2ab1c07302361c6431d4da1aac62bba6cec253265d16566d085951b391f660da805300a2207440888bb03ce5624a04441587e210520f1c1e3023d0a1606c828481471f64051510f8442443a667c1c7199d5b7e1109188ada7053c0d942a780fa0a9ab68c4910bb25c32b64c81d0fc15b0e1c687889b1b135427e4d8b842a0a5a6c3cd8b1b0e36329dfc14f277d5af630d96bb81ca57c2b4fc7b3178d5a6e06e81b2ad2f09cc15356938916172a63fc1c718fd5a3e0aa95f4a49f071c5d7524da49e4932b46d68f22bd5a2e2459608ad13007ca2a4d718b5a16bc6b846058c0a064409d81a8ad0f1524951854c813b01fc068809c850b0a14986568181e25152b3bc85106894fde12393f6aceb4eac4ec566dad0e2a32b32c2c72cbf089c67e564f9002069a929d253072a0e1c6ab5253962e0e245684cdba4a6355c66d8ceeac771cb435883af2c75481612092049b5336a45798b170b4e2c326d4d64f1b5216d46e6564f8b5e16a46d8564b85ea535a61ecc3d196159266808d671af6067c6995645871e305ab17c5bb02dd58a6a9a915ea4a7494c1c9838d196149c693889a6ac4708540f9562187760fb2912c3c12449586e22786d4ac330e8c1f7560b8412034c15455e780e6046aae1c72b0c8d232607c88c8ab5f08441f655a985c20b8c83e5581ab022f3aad2d6c3127129665338a6d0f722962acfc69d0da9567606781410312069a66bc7b719ad56060e38da8a6a711349238566a45311349144da1a6a61654af385a91b41558e0e38bce9ac31d9c8c54a35838e28d249bc9370722275a662c5a91ac11a0666287888cff19fc3408078a9531374a5455538e761374aa9436f88ca0dba360c6c10e725ada450c66b2d7d1d460af855e8e9f1d3c3a8850c8e9f1abc20988a10e9e1432a9fc0392a7d554e023804b0a694bb697680b4aa3f4a5c5c142d38e860b4c37f550b861e079a9b7c0f126dd53d60259580a9cf2dc41da8b44a9b72f1c2e98bdca25f0b2c89754d9a1ba3b0c0ca8f8ca33708248cd4aaf858a2aba99cc38b267123e647c91b4a9a305449df50e1a1c23e1c27990e4a4db1ac493654cd915e1b8c15d48ed8ef2135c38688eca98f1a9c1cb8788a96f0ec4b5d547f8bd61eb29b1c1891d7115d605e930d26c50dbe36384b285d3177426d82e90aea0dbc482868f8d1e1e82a3dcec10c0e3b12a3ac1071f2d51c616281070a8f151c1b6546f8cce46faa36c3c52449514e162870b19f946d639591b4a8a31c643c0846b2da5) (ReplayFast.packedGroup 6 0x11e63e4871526224e7c98b93b10b76273c50b8a3908f2294a3e4c031006600bc67e87c914264cac49689932622451c9cf858f07060e744e58a2f18a627f4386884114954cae3e48a1319fa1c3c995939f005a00bc48e89c9228e0e0c1ce85a102ca2712995c479005a00cc4c889290d520e448a388ef073a22144fc88af2266089c8a5447988ae00b401985990e1a4cac44b8893111222bc23c86a90f1e24641ce96911311284eae58031005e284c9889147273e163c1c1839d138e283c4fa82c509ae1c34b5896a905d51fe63fd84d710ee5ac236cc6db0db200b401781650342537c3fc532b89ae5ac2947c2eb251e0932990c87710825ac437382eaa583019433a81d5230648fc1b08770a57f5404172880f0fce0422926d24d198636fa914c13f028a3cba008c01124514a6e00893528cff004433f51d18022474294cc01128a14a0600894f4914700444514e278022389a6c8c0111b2144e6008913888c7004423151cf8022473a68dc0111a3549f60089698a4e30044b1c525d80225ce2927c0112581491e00896da8847004421151538022454a91fc011248d48d60089234a4670044aef52278022489a910c0112a51486e00894aea28700448a1520f802252b2905c0112955480600894a6a39b00449c351c980224e128d8c011257d0ace00882b2856f004415b4d65802235928d0c0112465460e00891b0a2f70044900517980224882886c011221945ce00891cca21700448855169802245e28a8c01122f545160089168805700440154079802201e26bcc6b51af144f637b876ea1e319d43b6509383c2424a133c267046208bc0b54c6598ca0ed41d98cf288db024c23650c18efe5c72849d1b523921a22816c6f50df21bbc09a4f7d9206507a7b0c011089a483a786c13d023d3c1e24481d52a4536e6ab1807303ae046a6dac16522a11a163ba86849b131de499049e393c651ca4d0c2051341266e0ae899a92df1a9c4b74013858a004a302c0cf0c090ba639382e89a77051c0d641c7838e34ea6bcc72721e1279e2d489e68473024411c4d718df257926b7c6a72d85330e2cb8d7096071e5cb6843f98d360fe2570c6b524f919661d78658946f1c3451b4109827204224f0c0ed13c1119e06d944c882b10cc20a406988ce01a256dc73b28fd29b639e938886df17cc1b742d58192330a081c2d50205299e38c933e94c71c6499a4a618e32524217fc71905fd0c1638c830494bb17c4aa94a59857a0e6cb1a44258eea10921fac43707e9290eaf091728a8b240c2a245a18b424f0251fc77715c128ee38c8db4946f0b1489e4a358ef23622515c70728f9288e38393ac94431c64b3d4003827e000a506c44f28d10076266801c94070fcca1b49ff8022114410f923284b70bec12d410981d604221fdc65107f527ee12e95f893e30e5c1c98ab893d3493c5e749e78e1a4fa24f2c6eb0dde14c211cc0110472574a4f1c0110d7e456c399866b15c6530c38c8d9093c305fca8243038e320c0a4efc51726a927764ee92a3179e14e45de49dd975e2eac29f8bb293af2e045bb85ab170d27460a8951b285204b4099852728c1270e45092890d324a0c2628cdd230652c24e0c66f250126e60419566936700448a249b1a56e030c05f808d0d7e1a8a4d6c4912da25c342e88bca934f00446dc49a1848257ac90d499ba3ca159201bc037162637142d08d78806f00dc2db859f160525ee0a182e3068925de1f88433080d257e31986fe90d700b406487c2876f047c43583b69293004437a876b2b920884995493986624e7419a48f78e061c2c47b493795062eb42da8bc8925717845dc4921828e182c0d5491b805e00b4723488d84e609c484e485d9e1a3c1c1378f1a8d031a046e685ad162d1a062d585b7161913fe155939505264684af644f9819a034472144ed827e04f486a40bb97a62db41d88b80812b1c64167830480d704fc0904069846e02ec04a406789fe1b6427c40658cea57fa01dc011008e497201cc30d2a0500de56d85a31add00d694b923f1609004600880390076512200acefb04ea40b2009c70b07124dd2008c03b24be252400983832dfe25dc008839b002a00d45368a6713e2269c49c93fd14861a9c1618343020e16d4340403580224e9437596e6802b25dcb938a43002600441cd89772e4e269c4a480151446298200ac309002a0894b7f89772e4e29b438583830c561ac401b803480232524009897700225c9c5068a23148629844bb972706120054358862b04525bfc536870b0706296401bd6ff12ee29b43ba84bd098e28ac51086a50b624a6201ac9772dfe2962008c94900260e0c4bb8035002225ec4f489f12dce1bac88987b913c9004601a82c300220d0c39196ff12ee5b9cb9580650dd6444c4eb87b9146900d6b7f803505860044383803700ce28fa008c0111372280c582923f24e1019e38582c306861c8c01b8065802200e401d89fb1366288c31e83af146e197c90540378e465bfc6a48011007200ec0cf89b113fe288c31e8b8309ae197c9e9403592ee25ec4f489f113ba278c51196e70e160b144ef89e70dd6166c26b871f24d20eb48a0401592ee00444e097271359004e94d803500722174b7f897700220054034801314ce27444cd8a632e4e0e4c4e181f113d20b0cb7f8a630eea00444dc8037007200ec511863d1476)) (q (ReplayFast.packedGroup 6 0x483a4e3c4cf099a26cca0b8770938b1c641a7876c937f08a41d9836a937b11a494c49af877e2b6a4d2d3a90e3201cc10c95332309267e164834f060526561ce89918b861e4a4c7c6b12e2526267a6818f1ca5260e0f88213042a1db24bad20301160a724b0d22b0a1219224abc21b04420c0a4a3c0b9055a457249fc2f303b524d661e83b1076a3142497c22b15d107b60a781ed00f25bb4061492d90320bfc16681f09253038412b8927aa4a5612491c02d01a219322a6c13f0a9a496c035491d8b2e589248cc7110dfd244e2b785d32635206616482fe83c700bc0a080d30f8500260ff88190fbe02cc003800903c524460ac955c92171d54aa8489b81de1414090484787664f623fdc3e7042e0bfa348c235077a0a622b6c7290ade1f1c2e987770b22135c2b6868d0d221e846ad89048adf1ed42b746838e6619a4337c7110ed915be2b7866f108e1a0c3fd8b4691170ad4aa44887888212a4aeb48478cde15bc2e9890b0db21ad43d08729108e585c6934847a512585c1368831a8e60192341c56f0ba6242c36c8bd68cdf1edc2b787b517b515be2b7931086d305941b445c182ca4ce22b7c5c10cde163c2e9856e86d3242c43283688adf33f448586d910ca52949cf8383073a209c5c1868306d30da4373856e904f209ca52466f8cde1edc5d9468f896e170a2e0c7b70b8219bc329c7b51b59170633785690d1e20c432987330c021ed435c866b2d6e17046cd8d11098a1b541aa91790aae56e2329c5d312161b6430085690e4e1a243d086b50f6a194a418c5d312161b642b487290f4213ac35a87b50c02194a411c4b70b8d1a3e3da866f0ba6242c36c8daa8ca7170434786990ca612dc63b466f8c0215a42e291470cde174c48586d90c0220c42b485c30b8a1e2c43283a5074e587c341cb8302ca2ad4a3b8a9a8cdf18042b485c50cde15a42e98683073a208a418c6010ad2477a411c7b510461e2c48586d917061804a7748278e6619ac94183dd2591194e36288a10cd64a2426292ad250612dc8ac8cdd0ca5208e48586d917061edc30085c11aa61fec48586d917061edc41887b51aa618043da8c6f0d32131435c88a10cd64a2435a9287096e456411186528ff719ac93146d98d5a510a347c5c1096e365a341c58f09ae174c48588650ade0e0c337c6010ad2451c2e2456f8ade0dac370868e8c9f083cb5a40abaa4a02aa0f5c1eb0cde499a2a3c64f22b511d604d8889104a2ab4239419d89f64e34304819c84a309441ce823c860f1aa44128889013644da126c45d07fd068e05680af003e4eca0d0c96908ea06841c1830707360e642a38a55126a27544cf8683133e244c0168031005e389c33a961714d6491493189eb0d5a26f411283b5049a208441389010ffa1e8430581a28d07244c1c186830d52286c33a8e272c2e12dc9318a6b248a27ac51e8a25137a1c344df85d9076a4c0a2a3c5470d4e26544888e270f6a26922a3c6d90a8e2734385931311f626fc51946d9923224749b4870b11f626fc4944547928e1c2c98988fb137e1ed4520873127490c1e4b485470db225a401684b724be19d424383068e37279c38688468db306841c183ab12ea24fc36c8227044a28044d791550f6a282a36cc6a706b61c640168031049a209447e92ef0db229043da8a328db31cc4878454792d206841c1871b0746255c01680310066151c502899f044e1aa436c824c8a8f00b401886a5127e151c5008227049a209447e92ef1465151e352802d00621ed42a3824d044e08945059155135d151e4138033005a151a38dc9690342172c4b481a10e350c1e38886390c764984183915b04c23b2475186431da91c6e1d58969005a0af492f80650cea585caa4915b04c21af47518ed5060e190c76441a1870633f41d2839d03421fec1c1802d006200cc507892913221c6c4fc47fb99fa00c401987fb13ea248c4e289890e1a26fc62947fb99fa00b40188033005e222c38682c5137e0bac41188451132019c3fd892712321aa4113824c8ff7221c01680330ff611cc4c747fb805e00b43fd81a3006200cc62986131429222e01680310066271c48e89830e37089c88d86d9904e151e4458472834333f438792dd0a8e272c4e4891d034227122a3c92f0c56151c36c892d13fa28bc4b08a470ef60b14386871b13ce211e26a96a48db31de4423892913f228b40b286d9058a173c26d96852431211e0188033005e135c38684fd137e226c45988472dca0bac16284b713ed24be500892f1466068452845478e6a151c4b0c031006600bc4fe8a2f058a1c341758845113225840334547805a00bc4ed8929132227e41138165058a151a4edc033006200bc26b870d09fa226c42382eb058a0b0cb0b89da942f1cc43b74a13810a05aa4dfc031005e4c824b0c53724b1250e39891128ff3471c3c441a1805a00bc0b286d90ff2068223cc7110ed511d623c897512da250c23a495ba32a595248ac2c326d511d64b4862b08ea19d439887110ed61db42ad835f003a497a23ac775005a00cc48a8675258212f493184c7134a28a44df8a1f0d4e089422a974b110a11d24a1c943097a256a4a6c7110aa21cd43b5876f0cfa0d541b0894d097e45124a6c7350aa24aa24a1c96d0cea25b4388926112d225849318943129a273e1da909292c325844c9c5510e6a49623e4c7352d39) (q (ReplayFast.packedGroup 6 0x5949fa44fd8bb21b6226cd4d30bb2175c5cf44838c421ec21a0c16512250cfe011802904790c1e84d861320610a8e58185d31741092621992b48343361cae24067992a19d4974848700ce0924163833f11c60a8c413939f0e8e529464a858f0342585c33a9263140a0d0426c85c110ca1f1c430884107064ba42008065038a218c183816519fa120c27e8d6727ea356227ec67500ca12f450a448389064fbc2e184bd1965092619f806711c60a8c413939f0e8e529464a858f0342585c33a9263140a0d0426c85c110ca1f1c1c192e9080201940e28863060e20940b2822709fa120c26b85730d0e092414f9549090e1af467b44fd867e019c47182a3104e4e7c3a394a5192a163c0d096170cea498c502834109b2170443287c707064ba42008065038a218c1838cf92b9612dc6868a491a05136603281c5294a0e0c26c8ca1058a51dc430884127de342a26cc2270cea4ba42008065038a32542c794a507061d1c163836710c621844618307108213642438cb689b30b1c9f78c7d1b46367c51884d8867f0d04b0b806711c652941c1939f19fa13f43248bf718120cfc475464980ce13f411482a30cea2814b0b88e3192a163ca528383273e209c67e870f02ca0dac432920d067e1f1c4868bf1181e303447286d9058a18ac3928c070ba627f49328c2689fb0d04151867524c6585c03388e3273e33f45f08be317d20cfc55743418cea286a19fc067058e19d45029263273e33f4430833f0d2608a45f08bef0e52286c5f38d8917d10cfe43188c3105e19d4502926300ce238c3a394a5104e32542c781a107064e7c67e86971802311c4d48bef0e5a1ac40f0865924da4a5c13c8649067e0d0427e469780ce0b1c151867524c652941c1939f104e33f4394869717c22fb43158a1b17ce27f45f4469791c621844268067058e1ca4558920d121a210443182a30e8e52944138c950b1e06841c1939f19fa211c34b8bfb0fa60cf451b8c288fa719d44138cfd25921cd46198a1b0bba30ea34bc6b50e52230c41781e10cb249b494b922b04f213dc106813d09fb033421b92b4854719d450292632c2e019c47194a50706209c67e911105462a445478a9f15361ca458286b503c219649368863241a48ac19e829f105e230c48692c92a9209e427b86d90e6a1af424b8509183d0a8e67e867524c6529403391112c2e238c1c1939f05460d9ca3b82c715550a8e33a8a0524c6585c03388e30e8e52944138c950b1e06841c1939f10c62184461884d09fa1a5c5558aa1156a247c163872903c21964936929709ee0c5c88a82a3086e04f433246978e8e209c9cf94a5070632542c781a100ce585c33a9263140a218c46184fd241a24344718a730d2e2b0c36c87d3157a51042eb8abb097a2b023e9c6752c2e1c3c9328ac11436174c55f469791c621844268747104e4e7ca528383192a163c0d080672c2e19d49318a0510c6230c27e8729058a2ac4906890d11124ba442384d912661a5c16082bf07ba4b243b887351aca2be42eb8b088d2f10042c79549090e1af456c8ae70d52573226cc1e10cb249b494b84f7222a0d0415184d889fb2b1c588893b15522ae439686b103c2196493682a3252e192419f834109b310dc33242eb844e1aa434b40678cea282ca52839d273e33f43879261140a019c5008c17196213f456840679436498c3879261141652941ce88271706238c9cf8a0f1a961c9464a858f00ce32ac26b8a95195212dc25e85c280cf1ab439287770c5632542c794a507061c3c3a3870d058624945668c69020e078497482eb0802210c41e88451186240442487d311324a5c27b87a1062e136426a8067086e181c2a649258e1a1ddc26b8d89152a1f4c483883d0f420bac2ee81071249286e38786390e1e4b7464a85bb273e529467e91bf142b28541ee960f0ee200a48684a158daa111c35e840d09a200a403781da924b24945648acb0d7a1cd46c84a05a94a4a4c1e99290940333d41618cb0851b0a3495b86a291c7585c50288e307622d9c50288e307620ecc33a8c950b1e52941c1939f104e33f4387926315462f8c6318c4f044e18ac39282c50e1a041c4fe8c5f25ba31740328a0125d1238e4718a0fa94a0e745b048e3a94a0e7467e8a0b141e28544718b1e942b52941ce8a78941f52941ce939f1699282ea52839d16f5238e1618a05076a52941ce882717061ab43928777192a163c1c1870f0e1a041c47180650cea4ba40e2926308020bac634884325ba0c1c63348e3820e1c34161862b09ae23b4b2087d3067a0c2c45f88930c8e238c27d4a05875a4a44a52839d273e33f45028c1719622b4467a8d3f058613f63868107192a163ca52838300ca19d497481c508020bac4218845060e226469984fd0b7a30fa502c3ad252232542c794a507064e7c67e870f140a303c6538ac71a26089c08382c50e1a19d431c863b080207141758843107a0c1c8998d0106da16f40b28d1e940b19d41d782c7075a4a4464a858f294a0e741c1939f104e33f4387926319062fbc5548935192e1c3411381070c561cb44fe8c8d25ba31d431c863b140310040e2830710860baa4fec1651b1230ba4fccc0f075e2fba4fbc3b307622f8a4fac4dd0bc6482c2c649eb8e1a33124edd079217e0b8c7c049d58afe05b24e6d3631f01272e6c488b29393189c0d881af099a) (ReplayFast.packedGroup 6 0x3544b2841d583aa57fa73cc38f1cbf0e2c5964e559dc6390c0be8ef69a7f060469f4e4d804206f48b14e49a9ca5152722c1592c0d32a607993de98c30d6c1f74c539952419a49bc9370b3a168c5da4be598c241a46298f568f5f0a3404747ad8f5a1ebc37b93ba96432c841c58b7695d32ba45f24e3b8b6e16d45c64ca9a0ba125c7804c3f995205dc0ba8e4e85cb0b9461f4dab94661a8a6cfc1f5120607ca6cdd6bd07d9361e6c383e89b230e6c1d192f89b1b1c44a1a4d87991e0fb256bcad7175d0dce042837302d535d60cc8d0303023f926b6ca8914fe29dc0cf8a78987b484c4818c3c9ab706f40f84d5988be4d426a8c2590d45352e5ae8b1b071a2d32655ccab22311a16384868485cb0b947b682df1eb123ce47983c702f606447224ae981a62ba269fc197033239e2699c17d030205fc75e4d27845a0992497c92f28e6099268fc2e3154131161c28c44940b28142db901b1409320e6468c832095345e4818c029a2715940af83ec9a1708248fc4cf784be596a547c0670b950f1e54783c6911b19cc03c485d911a217467b90b49a0706340c9817b1e710bbe17781ba92b7298c4ad4cf98ca20cda659d6372395325e09e8cb2991b323464b8ebd02ee404a0cdc187033639c2646c17903263232502cb990b462e42181d15b140a0c0a630cc611f3a062476a4c5d98ba33e40c8818d1c9933f60b788f0993f327c67e8f42995732ac9d381771c9933f60c48e8298bf317c7714cf99d5a06247ba4cf784ea421267ac57b0b8d330e661924d0b6e168c6b64cf182fe3fb2662d233230932de0788d7485cb30fc17282e120d932ce187800895f300fc57c42cd859a0c0a547c8f31e7e05dc72d4a0782be0d8a478c8f1140e2a3cb778f3099574e9c79a4ca99cee062479b4ca180ee511264fc17502ee397a64bc19102f639e24d4c21f135132360c78e7e99073a4c0c18fec98fb39b40c48f2e8147028c8cb4c7795662c2c1c48ace911b223442e4c75831206347644c5da07a31747a3425384a61a8a5f4c06f25c922f663a8be9117a391c0cd8f5298eb31d40c7818b0326396a63ad679031a064472848bd833222f47494be99d1622f47a54be797ce2fa2635c77f286a5d5a634cf571d2e05f47f84c67888610b2631c2550d4531860c681911cbd317e0c4818d1c8531760cb8e8698a7065c74b4c47844e53ca61fd06f214e0b8c7b74c3d8d924c1261dcfc5217e0c448444c33963e0e245964c2f96b62e141c28b2a985305048fc432d828e0cb2613c043008200f47824c1f805e00cc0168e5495f3010c57c4be997d23c8409e8f48981b00bc018802d1c9130261868311211d301e1868311205d300e39e893895b3020456c4be782822f9a5fdc205041240a25fbc80b03992fb601f8bec97e30124108807897df0b841718fbc97db00f477249ed946227b25f4c143028204e47d849a9808a26a25f2cbe51df6032474349c58e6e27125f3c14702763c92565c44715952f9606780cb1c752f8e2288564961327dc3d04acb81c22b2a573c14115cd2c0e502915b0609069e0a081a695f300f47754ae9819a034471b4ae7828a04e47db4ad9816a1f6cb274acd827605247964acbaa6a562a3f4c26f04e63b62087c1430fd2043a564c7110c712b1e47493e128651fee1ab87fa95871dfc3c085f8957f3a440c18fea957b09747b84abb957642a410290769577081c1049070957306dc8cf4ab5a06a08048214ab185c20b948394aafaa4a457a556c5212059106e2839521288e106a555c281154708440f8400b840e0c34a4c885110a61fb4405800b023d2a8609c830d007221f643e8344953f0b449274a9b9512026c59548f1940e063c4784a918e7e14c2189c34303c20c4a477c09b11dd2a3e0bf81831c8d281e93d8a06801309c40044a6b94e6041c59d4a559d4a3db40be8ffe94a7136c9808b0694a317b4a9e4a4b8e2236424e3c9c7099a133c8c189b3057e0fb2524c70d2785291e38c874128f129068b9917c947b056c07289a6802301140084a39827a03ac170810c946706e40ed4a31828a05240a58f48945f007c05e44b181ae544c2589646945b1234a114a2981c2111caaf4a2581b601140af89a6943f5184a514a1b82ba157a50ac025003e08f2507c6ff038307043514a0ba0fe432c1718f8c85d3059417446e98b761ba244ec41311ba22748d6470f9e763f9c0c48e7a8d2f1a5c3874a05837e07d2500d66d171127f60bd81751f3527e6012811693ef1ca439287271a2d247e162891e8e1f1c3c60b49cd82fa05dc7a649a981b201e24c4c5f90bee1b1cb164899950a4d145c0483d907a22645e9494d929a3b4c72e81811d0125364a69023032e3d024a6c17d030a3e6a49dc04700920cc20e0c1c1047a007c16d49258bd2253248fc2c319e1244e024821500f115c626a96a51b190da60b283870ae20da2151c601054523960ca818f1ea9238e25f84b900f12266b988bc2909b21347469047032a3d32426c9cd03162622424c92b1741211675f8f8903124132421c935193d1536282854c85d70e2c175483d907a2f2c2e78bc0907b175c2e98bb8904f1cd4b82876a8fa72d2c1da8b308e1f2f941da8c028d2f27dc4fc46938d26354469283af19251a4e3498c6b076a33c2349c3b307623182343c3b1169119261d983af16e90c4e39483128b83)))) (q (q (ReplayFast.packedGroup 6 0x1bbc83584c1097641dc4d2807906b248c431c50778f2604646788af2a0df180c83785fca0e3111c22083fea0df41ac26094230d7a1e047aa8793117a2bca836c6bd08ca45ea835c4bb098226cc834d2310ee116ae2d385ab1719419e1a9835100f12fce1cb8bf2a08f17f43015021a61e2e1a637c7810b0a1a6c810943a954f2a9ca6e8c6ea06f3a045ed502fa9da58f445e4fef8b16161c23285fc8c07180c7f74ebf844e47fa276cebf09da3ee2813c4cb098a01e265ac0751969199610586649fdf3fbc303860b20c14086494935a9eab03ccbab46038c063d522d2cb990b4a2ed27f8c78123dd3fbe87f861320cd2b660658ad89f1b419c0c78d0315e23b4a7aac60d0c22418a779c60d0c224122777d0e50c26412a775c7b715113b765ee8b8916ea067c5db4e9396762ccc0cf8b349d032e1c08e8b729aaf327491e8d569c7f1b5426089129c732a5c57889fc9b8737ec0bb8ddc98fb31f47dc4db19f22317c13a8d969b37096419c94d498bf317c780493d8f6e24f26cbcea31ed6062481a4807ac16034c4034d619f1a40640be8ec2927b1ee449e4cdf8786484c68b95af06612c465888f551d2a05f47f741c7838e2f4a58acb15162d331e105820503fe41aa58bcb1704de09cc71c4b179dd638fa58ac7e902fa2c4e589826f04e63bba589cef304e23fe23f4c7e91ed209c476e4b1196223d040bb8e5c962306240ba8e8095e72bcc3dc87b7162d2bce58987b51629194e32987b70f7236c2329c6531b5d26c606d89b095d71afc9e886d495531af425949eb93d640f40688e9293d7034c0678eac936f0564b83493d9aae33bc64e8d2d1ba20bbe1a1865880230bbc00885570aaa259c8bc477389ae4b123b3c7b512fd19be57a8367044e2c62177c2ef0e6a49a41e9801085df019c00885570aaa0bbc8bc87b512f10bbe00885570aaa0b0415f897e8023004435d954885b72dec5a98b8d16761a9400940118022155439a82db07360bba153c273054d004649e80110ece019c5da4011a5060b6c49e873500ce155c2aa87730cea2adc93184cb127e2bac2ca87b50cde0d7c1e8835513664d3c008885d136d1dce3b9806717a11dce94184b705b60e6449e87350d32579403385570cea2adc9318ff10b5224fc3b989eb0e4a2bac55495f5205d2bae7e18d9b29512aa62fd8f9b020e331c6528c5919be0ed488049eb8b520e64033853719d2365c08389eb1f36370c6cd8fc2927f121c92f42db8e6a155416d893f07460bba49fc2db0aaa1cd434c871124be585c992927721a11dce2e692950ee51d9e3da8bae89fb447442342db8e6a2aa427e84b7127a1cd434c95e500ce155c2aa8675099624fc57583df0ece0d7c1aa89b3007654dc940801b05b635849e2902702de5bd44fe4aeb8e6a19ba49fc7b5150913f694184b7127a24fc33a8ae30996019c2aa8383074625e44d995f107da0eb45a38bd1170e2d74475920d174e2f5c48684fc95bf176416287250766211c88e8af4927f1cd40338aa9075524f639a8555127a0e6c49f82ef8d321c4417795111e7524fe49e839b0e6a155433a84cb00ca1c443b689b3003624fa49ec735127a2aa638c835b21e124f681b80670e6a1a64af285570aaa0e0c49e8aa90b9619d436a95f50d7a53541e3967f081a497a568c02129952aa62aa855700ce0eac26581d512fd24f60338da90aae1cd42aa8af3127a2b445548adf099626cc79d807895534a0c588862b0e121dd4352878911ea19d436a92630d7a2aa48108aeaa06f019c5ef502f86aa5882177c0650e22497c17793268caf195cb90502d8d0e0ed459a4d27a2520b520e8c1d11a4d0fc61f88433083111ae235925ca05321e420c50278a6a13742e2501b900656727ffc80110061fb491d952b02413fc60338a8a9fcf03bca7141c18df607027e2cb650bb22dd27e1c4dd224d26b693e8334854726b4b8682a317513ef606581a891e7069447949ed828227b2343c3af0d0d05ce04981729137052444d49e38092278a435c03d10d524ae2ef892a92f7081c4bd4f9d83fa50627b8c13928b1392606e8e4886e703fc1b94f6d82aa5a6a566c14115993d6622395dc9e9b07f4b00445d88ba5cda3e4c5510f9124fe10c893e9ae31bd46b84a5d94ba47420eac67d03a93d2e01292469e8f0dc41f64d759bce35d46fd4d9b8f0259341b88d611b353d0e8558af09e771c4433e876c9e6b086c0e14f319f2640740be8ec89e5b4c94ab085349e0b1bacb814ed7979e071cac04e379c6e065c76b4efb861a0c2c7e14eeb84e23a7a772d6ab2562162271dc4510eba158a2d9ce3b173216cc5da4ed9a09a419c0cc8f549c8f3e240c98f9a97f72fec8138207206d31966328e471aaa0ebc6954e4798ca326a63acc751c8d201e40381aa9dab05040854d75831a05d46f94d039a0635d47f78193204535d60bc818720cd340e826901502f643aa678ced519e2340c7a981791e7d340e68181871e6133c676a8d75031633c276aced51e96340c7c34ed59aea412c0ba90129d7f051c09d8fca93fb3afc4fe8fef03023d524fec9fd031a3d0275fd0231f3605d48334ea58196033c71e4df19be205e40c98df29be3386c0bd8df09d07284c45e4e71abf222f221fd4c3087e18e272bc1411efd391e72b81911f250f1e1e388f31c8e39c40cb8f309c8f06140c08e469cf7) (ReplayFast.packedGroup 6 0x2c42372c6212a723e42361c38707162ffa20fc6c3083e19c4b5f46e387460adc63046dd8e121c0c69e44e98d7e0eac1158471272a55142748264893b46d413a849c8ae71b8c36e86e5186e15ca746c77b058a1c34a024e2d9c5a23d26cccd991b0a067c68449838766260a741c38f0b6e11ea47cc5a3160e078447c450d89aa0b0c386850c9cbb33ac64c8e53870e23aa723d31f11fd31fe63f8bce9b9b168c6dfc4db0e42176c20982bb14a622d44618753234936deb29833a9b5b0b143838c378ef630da549c4db152535e63a98755219130fe3a0866d0882565a445c6bf11151f56356864709aa1f52422cc3f1089353eaf097189a9731d482e4c498f66312223dc47b2319344e2268d128343068471c4d03ad46218a4adc78312b523ae1d984fd11d5260e4c1868899cb170c1e38cf719e1273625b94f88e1f1c3c4e68e8d02ea394a4dfd05f1f2a062476548459e923a240be8fe28317062c4224983a23a26fa472c45f091d06fe0df89828317239474a818b1cb92c5e3f48189162d325e0668c9699b309cc13a908699a31c648c286f70ed9332e37786f50ed932a68078f8102fa3ae2624c3b31921310e619858a98833abc7bb817d201130e658a8ea898671e0434d845f2cb930c628285031f6930465668ae71ea1302e15e86d495cb2f245bf838916ad04d638c93930269150e572854323552b965728dac927724ec19a89ad0dfa09325fcc21903b52fae72891a91d3114fe29f85430a72336229fcccb0a7e33422bad66f0ae92c367498b4496172c2c62687b918952c2e3db87b518912bfe33c867700f12bbe22393249583111caf44abd81025a5a552d1692a4d02de05b8d4a95335cec13593970daa18cc0db8c7323a916ae39b876f0de20cda2d2c44b12251616164918489cb16ac2d242d7a1623c64138909885370ad4afb4253957a0974010960e83a7037c12980aa839f0c3478641c7810201fc72040b798660e141c98b8681231e4c05b883d09ca024414d80b715de073c0b481672c6e071c015846505ae16144f486f5150a074c9b894ec83a744945e88baf2cc62d620e7c4e52b7902de04884e5154a0a6c04884e502c6074c8758a9929da02dc54c80f321d605a4b1b954100560c049fc967328563f740e781b721b201b48528f8d061e2b0254cd0eb1de62a1205bca99060202da54cc22f195237920e7c1cf14b1074e14d80911532074c2ca4ab397a2168c5e141d382d2059cb1b802b03a64fe254cc09109ca53b454c95b51db2066472340bb99ca02ec5594af7845e3792567d35b2e764e4214dc09109ca0a6c5678aef907a5b2c0e34acf89ca0a6c0488aa59a062a1226ccf8321c10a6e272829b2aae0d6c389934918c10a6e27280910536411c26c81c7153343ac873904d29da3e24278818d15dd1366272906b13d10a6eaab82bd2e8a0fbc941835506c20f3c57186bf23ae19fa0e3c4d917a502463c984e520f202440e3829b15322a9456a8c830bf22b3c57b8b0d16163fbc6d08aef296e42145604aa59532412c872814920263c5c06581ab10021f6c9ff84910bf90a6e88685f8838f02442fc906d0bf90246afd8090816f02dc05d93291af20e5c61c8c311886302c0e38bea816f2c2c5868af715fe2b045599329038e2a92048c09120f2139405b829b29a215841dd83e8853717f4048907909ca2f445428bbb16520e5c8728fd10a0e129487140bb99ca0e541cb8bf8816f17f42488db7053602ec54c90e520963c5c86e8149019606ac1e7880104da02da54cca9918820e5c1c78c10988331041c58d4e9b6f03e4aa08e8315090a6e18485fd09223f9414d4091812217e42fe84e523c222dc7e78a849af336fc6db8dcd1a4632440e3c3b51af102462729079012217f40e385f923c217f20e3c4e5038e41ac5e74fe597a22a141c78b80812356dc7f285f901f202442fe4fe5ab6e0c242fc85fd09223f9414d834d18ed0a6e872904b02920a6a7f2d5b709220c24276829b18ee0b248c280f3012305ac0488ff098ef31dc5e8429ba0963f4478b80cb053606aa63bcc77071e0e546564c9399261ecc6484e8b9d1606147f250858dea1bbc9c7507989ca41e42fe4a99961656cc54c5079896e2b5a6bbc6811aed2ace5598393153133966208b0b07223392837c7372b61411e837904707264952837cce5195a0e345fc504798820e146a74f83a1be13bc2788f8289cb1394301503383323d42272c4e50bf13bfeac38aaf81c22aba63dcc7b20763bfc8208fb7192e40ca37dc6f30df60cd274bcfdb0622428a742d06f20c1028e06780a28c873a143218e969de73b640c58f9a9ddf3bcc777502f94e62a341da8a769f9f517c045924b11793c2e9298cb1071e33ba735c0e128450a6e14d88009c472d243248b88994f3acc735830f1d4132068619095061e3f3a63dcc7b01a6032c7854c7ba076033477f49358fa624d46534c6f97564e045de46438c863a3a579caf30a8614e46434af3990214fc63d474586aa1dc2272d0470c06139488691cd0bfa57ec63786bd20d6129483b963d15e622f481796730602298c51d92311c461d12579caf30bf941de11a83bd2b4d2bce3c9906b15e531be15e91e10bfa31ba837c18b1f2d13962729047896e411a272c60309ca17f24d2d3710dee4492272d06f0f02119425d858b2b42103427286f50dfa)) (q (ReplayFast.packedGroup 6 0x5bc25b86bd0b8e330c2698de712513e362fd884d1f1a17ec0b783a704b23e646bac4b7139a3e242e38cc30042007c6ba84629f3317ec7c48f95803e04627c6d1470bf605bc7c6882319e13e361f785fb25fe007c7c4c4c1096e02a2099c12f0266009407d948c9f0b2b0c6a88d592cb93e0e9c894c29ebb56ac2e28e4f90ba2c32620ce4f18813d6e2e38cc30d8639ea6f3cde71be605fc70d4dcb97362e5c5bb811d16c52ace5868edd076a0ecc5b049499566165c2d78bc8904f1cd42968e8b0a5e012c41389489b9337243d98dca9eaf3d5c0a081491f313d5e83281451ead3af675e903a9e6f3e3c0c490529e4b0f4445e400995d23e440048c5c993311342b34c939932324c5e74d5798d2498c3a98c648d27355c349400998fa00241888d969e2f00641a88743243e47049db80e120cd355e63287b70f72355a63bcf8318ed3b9e42e8c989d770e442d04ead9ef23ac40be900a9d0f402c7bc817f217d399e0ed96ea9cc344eca7693f3023601d478c4d558882366c35c8428935b1d0c4d641999aaa3a1c0c381991e6d327e3a98eba987708bc9974bf39eb630ec7e6830f212114ae29591450ee1182e3058b1092a72fcc4a949f983ee07e403989f898d3327c6344e358dde1be437a96ae9a5b1b5435e84d09a5702ec585839118a1313e1718c4e994734b469587b91a49327683f90b504823b0a505cf25030124f6651893d18a231945054c9b9eba07c264ccc9d1936326264ec7b70f72327204cce3501320904b4b8ee69c6b38d455e8e609c7b371478b8ead02fa399c71e8c971d393e0e1c38c5099371ed464d4f7f9a7a08244f58f21055204f4a0588369edf019c76b4f2b9e5605d47d3460b8c16181c4a94f65898e1722497ceb9125e3d764e081f89e0340f45f68fb920c241647808fed01de01ac21c80cd25d53d260bb8ecc8a97184c2a584350872415a73bc0df1e91393e7278183032a3cda727ce4f02fe39da7adcc3b061a0c2c7df4f51806600c48404f499b3a597275cc1bd2dc53abe32896229c4b017c8d84e0d8236046403695729bff3ae40cb8f809947328c3498a0a9813302477d8fca9bd73ddc757819721890a9e10482a69a3f379c7068deb1c4a347c6ff4e579e92051c72b4f49a086050c7a94e33832206347194b17962e3be27a2c2132b11249e07089269e7b14bc74586fd23913cce646900c9e4b3584b348e5504122af4b4b807d1cfd3c867dc8e6d02ee3eaa78cc4dd0a5a14bc39f91169e2f3c9c7b38edb192e3dba789cf251eca0c447bc4ad5852611c456a4f0d8e8624e2781c1572825393680281771d55147e98a94731c9907060e0851e9d9707fc104908c95cf1e0cb794acd959a2b9a75ecf7303123aaa518ca311e8931567c390c52b523152745c6eb0dde14ba73dcebd1cf6404a6aad0c51efe05fc8064c8d9f563bdc8038c971ff90606b2b8c8d030a06047274c8d9cee065c79b4c83886610d487d40099aaa48a463e8c5f0012365a0cdcc83191a066c7454c119e0240d47dc9043192e40f2573cae7182204fc7904e738eb2564a72cc42303f1392e12081ca97e72fcc72c81771e792fce0c481751cf928c65188e4b02ee3cca518c18902ea39ca4f6c9ed14623c0a4f8cffb02ee3a82361c6c313e22fca6ccd0491d96404269ccd991a71210e7c5817f202d1a5e34b838b0722210a781d0410286051c7a84ef3a8c63c0a778c2030416420a75dc20b2b253aa675490489593155c2aa8078911b19a456446718ce22232673d0111d7605f47c24ca3979e339c651811d19593b666538177202e3fec1888fa89d9705dc75d4eb58292490a756cfa31de2325c7fb4ab195623d7416f8f7897d72fac1208f5a9d533e140c48eba9d4f56a47c34ccf999e2f3a74cd09721ba09d478b4e95808600f47894127823604649f9812698ab13648578c549d133e14171907a9d0f431480481811eed367606f8d9d090939ee0be8f869ceb120473d4e5d82aa4bd26e2cf6f1d4e05f48004dbd843636aa6d1c17d1f2d363e2cb85a91b4528d629f839118451c7e38f8a348c2318343088e91032e3d426aacf9720c2062476649cb93964b1a675c38b044e026c354914898a331443da87b719d52ff6675839717f933be2d785971b892fce1c78bf28b9f173c26d8d7e99db1ed43db8dbd1aa61c9c2eb8e5c98a333bc3dc8cec982b35ec6e98d5527160b149034aa7954e0e541c78c5095c32b848f946c393e21b0c65749f187220e1c1ca8c148d8b1b144f88395180131c68bc83e688171c4433d840a815b31c40564d3d9a7a363c0c8817b1ce9363e80381771d5934f67f0903d030a3a1a682d6611a0a06440bd8e769a0b34147f14c85990a3dfc82181891d693216642818d0322393a682c1851d112ffe5ff870e99e753b445e48dd878e0dc47c8484d896e5822425c18b0f3e213218bc1e1076a1ab431582c30e4e33cc46e951d1096142418b4cf38d6a0ed41619367260531b63539248893b104c24e4c4d87365d1260cd4bf1d7128ae36987708d8b33bc1c88c4c85331b1414c4773820e1dca449ca2b112520861139003104222bc899914a85d7115c175838b0ae5294e39584130bb62c1c52988b50a76230c63692fb19e530166c7819f1a0928de60c811d18091d363a68a36986f0e1c162870d186d15ce36b8572924320044904bff8f3e) (q (ReplayFast.packedGroup 6 0x24e64ee890f9c9a31ea419c68f001a046408d85cb01ee162c2328cb48d1f0034a7684b71c6a44ec89394f10232046c2de83ef07da009407a8073075631cc01b419981e6284a01bc5fd22de0702006c16f006e00341f183dd0332535c478433babaa10520ccc037001a0f741f183d7043a1a3c19d914703310cee89d92ff02ae009407a833b06c51a3e01b80df001a0f741f185fb0d1e457c9978021002e007c97f81990f771df4231468f857a00da14ecd9f0539173e68b8b848a973b6482045159b32063e55f818f02f239f2006c03702de0af42e7868f0df600341f0854b08b712dc20ac5f72ba217ea006c16f006e173c34786fb056a0af4422870f001a5c9c90995d122ae17dc51884b706162d845b18b6b19d62c72006c68f0b9e05bc01b8845057a23c41d58785001a254c15a83c70f161bec38784ab057e17ec2fc85150a1e145c20a89390da6482220ac77d141e31947b7845b082900360b786fb0e1e0ad43ab86d318d220cc3cb972724261eec8ab890f14622154185800c906705bc2fd84b719c91bee1ed83d311e11a3e2e784ab006e0af4160816f22be1a3c4f596d310660f8415a82bd0d86282c3bf86fb0d263842505c2bd155d281ead5893c93d70b0415e915f09560fa41d588338efa5492347c2bd09560f6c1e98cf1155e1df42e245cf806e0af42e783ab07a620cc93495d10dd617dc347878c8c87184c32187530eae4112321c2490c862f52419c037057a173c1d5877d057e17ec36984a1296228cc8df45cf806e0b046b482bd1c1a451c0b785c5033513e64ee895282ff328450340b581ca338a01bc833006e05fc0b784ab016a23c41e38cab07a213e4b9392131abe57442e385f7074e4a4c25693d1269e173a27cc833006e13e405ad34d19c6056c05a972706c520cea6b803686770d44aa787431efa0cea255c6bb0d7a17ea01bc4ab006e05fc0b78833098217dc2fd95d107aa0f1c26585c29067347c01b44ab941600da124ca9b172d07061e781f30e860cda05ac4c10bf500de25581c12be24d3401b8249016a05fc0b797270d76152c1c183d52526484cae8939b095a4f440fb851f14aa173e58a8b41166e2c6459f85cf1679147e28f8b4517aa2dc45c28b1524d9147e3ab87cf162a147a3e7cf73200a05f4755454b932205bc7ad451f96660d0c59844ab838257c4b69934d006e1dfc12480b502fe5c9c35d84b71abe0f541e289b1228e05bc62086c319ce1d5c5e78cef1cf611fc3518d5b1c790706124817f02de0f1c2e1817f049205bc01b83ed0f4e02d41f783ab078e1dfc1e2808f15d21e143c58cab108a08243d283c30f2e12dc26285f722c2121c28081c1141e307c556850f17ce2be44a98757179e1eec2a5890f0a821f3a01bc249016a05fc2fd851f2da657c401b8aed02fe02d42fd80370efa4d342fc845b095612946d589e50f1a121c32044158f6e105201bc16f07561b0c6208ce70eae12dc01b85c71cf5147e12484f98bf605bc0bf868f078d10565e58b89173633ac597417b82de2f3c44c875702f6407a124cd6907de02d41d583ed04921e943be87152d5d09262fc913b1c6a17ec05a8d6907de0eac9f984b7094a14c437592de816b05fc0b791b7082a171c05a824901ca0f1a124ca0b016b05fc8db84151986171c05a816f10660f1c0d98137030259a410491e5047e1aec60595d909a2395427c84a5007a3cc428f8c1f04923b1a419c17f236e105466185c7016a05bc89d8d691a0a34f410483ed078a1e9c4f58cdf047e302c49782a9273620cc24884ad0fb63044646817727fe390a68fc0e507dd105605a817f1a3e10541ea8d5e882b05fc20a91b702de17141e34d1fa36e5cec9ad85c5091e048436a4415882a282e036811a882b44ec05a817f236e35a41f68cdf078a44ec11f816f096e24bc96a85f70a02171468293f3082a21be0bd87570c1a2f3a0bdc17b1cfa06447f5417b82f6061474844159e423dfc0778c8c816b05fc8db823f02de17ec2fc84910a0202d468f85c719860f1c0c0966923ca08242608d2d095a129427c8f31055220dc43784151d8e147e09083d51415048631a826a816b17ec260817f0bf617e428f83a722761404248823f02de35a468f85c71986341469e89eb1e42082409e82a9106e20cc25687f10fb6048400380ef016a3bda68fc4b70bf5147ea7883ee82ff038428f817f22be02bc01083ab26220eac3c5848d2c7d345e0b28bc68a3f05fc6f38d1f02de147c57284858efe0fac67883c30f4e42ac9978485015d147e3bf83ef07ce55943d3952482ff46dc6f38d1f02de05fc12c851f07be0f44ae88d750bed147e0bf8d1f0efe147c9a680dd07aa5b4ca2f9213187a345c0fb8f5c8a3f05fc68f877f07da1e9c28f80e12cb9147e12c833882ff05fc28f8ae581ba338a28fcde7033305bc2e28cf082ff347c3bf83ef07ce03743d3965d07de037468f83e72da61e9c6f385c502de06641f780dd07ce0f14a7f95f107861dfc36a84891252147cad58c5502de3ccc572817f02ca3d8c16f8b4c9bcf3834a6b8de69abf57446af4de79bce3db468f83ed0f4e3e340708f9501513e3612c877f0671379e7b694d707dd347e2fd8f8d1a3e12dc9f34d1f9a3e4ee424585c29a3f3e3406e96d319c63db42fd8de707aa098425b86bd0b8e330c55d8d1f2cb9379e7c68f6d0bf6) (ReplayFast.packedGroup 6 0x172c49c846f13d2071c5fd86131d95071e15488352476277458680a185ca071c0508e4104e23a82172cef52e1639f201ecae919562114351820913da254c3ab8bcf0c26246c776803d05ca09c451882151ab50b96979853d190d040e1e381031ab232d408d41038f02162c37796ae800b1fc400680370be259fc2f9800523ca109cad693bf287e32249a68ad10af6160c3c097270d7633043c983e703e257d43298137155e28a411f95872b562aec4f48c55154e040c1728f750a7e42b2081c103211e09c478a410395f21f940668ee302063c7a3f2cf5f256a0aa464188371f2643e47ec90fd0fca56a4a2d4653a3ca2b443c095f501ca32d4a8786d50e92048432947f1801a00dc2f885f3000a56b49df934d0af6160c3c083d5187a484c601868fa69a0f5461e8ad1242607e435d868f2b56393a002c3ef15a200342c180370f021aec1f683c50d1e0eac6a880048d1f0e9c6a74653abc208f2002c03707da00342f983c525ee1e9435d83ab181653b42f885f315d21aec2bd85830f02317400288e50c6231aa002cc85041259fc227842717da0eac65a8be3081a0014641861115ad118e8df92e903b600a4206411f94665bac19f840c820756a429f4037823e003401b8463020516b61ca838f169916063c08c332b82162c35e965d2dba45ec997446381ba06cc02f91e50f0254c42c094fb0916008400f808708c653522c0c7812b821af425b965c8a3f0eac12c969304cb3fc4ae04103820609948a34289984614fc1c88beb05c9099608f83d5020646dc0068037023e47949a6868f0f0257d4072815d262215e42de8cb52bb234b42f7944f146608c64ee87cf038208c41328209040a41d2132d697157a01f473e4231a02e3b040be8f8a83833bd4720817d1dc1061669f8e51030a3ce2081c2310d86040c01b811f0d1e00343c082550af2070412bc4ad1361070636195f502ba339c9a686c31b8a31043c08757179e2c2c6288beb298628cc35186bf03810956ad58e7a8463047c081973b272e00dc347800d0f02039404793971532070664995570ca6314408381c11e1631dc1ca87b71aa507066e28f6704e23b6a081c037023e1a3c006878107060f541d581c10af211c4081825518c63fc435c85fd27c647949a692352bea3c340ae892f04ad040e3c0857908e24d348f282650d3a08c4116923501ca023c2e58487096e17f408182891925040e08187431e1a108c49d4289925e1a4c61c42578d26147c75641c1838209547f885fd1f8632d4afa41c19036099434e917b00be57d201bc11f001a0704aca8c8b006e0e9cb8a40378382284c07f811f2b2a0374b698c8b15a200342c1934d0d1e1e04144858104ae561c8ee86b9006e0f9a2c0c00d0b061e0408f81c12b2a284c9a6868f05125c2407f80dd2be25b4c645808515a21604af68f8907ce302c2fe8037079e295467c8a908513284c00c80dd2da6322caca80850af659fc1c183d522ce3e248b782890bf9099e03895f08383099c006857b0d1e07043c986c3091f56acaab86531f0e041c6284267838200340e8c57b064d070608f800d0b061e049a6857b23ca1a3c91a96bd03a209ac13380251bca088c07f973b0f265c240b183e7181631cc31a81c1091e555c6768c510ca63c2c99d8c1483a3047c8f2934d246a00342c187812e1252cc2bd868f07aa0e9c0e885fd0b5a1a7435c82651e1a456cad58ee71dad16b61d383d5070657d402f91e5269a48d43c097092cfe318caf08289935a31cc50341d1874e0f541c191e5269a48d43c097090d7a3fc463195ab18e64604198893c823f1a3c006880d0af60a2445e832705120034406857b03a212dc35e868f117a31742328781074e57ec2528ae907da08fc6428209055220dc3f88855117a17345219709000a03a407c83cf00ae0c241a483450e96047c5f385ad0f721edc6be4be79a6a35dc3d98e531921047e08f8c7c800b08fcbab8c6301f230345f3800497db352c63a8f4f032e3a3a464c55d012120363478289001a07442f787058aba13e2144c00d03a21e0435e84b7098259720e8c68f001a07442bd82890b060fbcafd832715d23174642820907da1e0411f91b7055220dc42a9709190a0f3c1848705179e0d2432985a91cad1c16a4a8cd706e71ee45ef4327a6220eaa144c1d1142600941f683ef11920dcc006967f0bfa13743c08e6b2ca229548b78d551cea14c435c935d038107461f683ef001a17f426e868f0f0220341e3857903a216f43c58cb5193232d4655884504120f1c2bc85fd09ba1e044f689530eae2f3c309828906120f043a18327183e4b549e2853117da214442b8ae91dda0c94ab087db2a1a28c43828fe8851332ac1e7826d0d7e0a343518ae90512466c518830f1cc6149c5fa41d19956211410483c70bfa0eac2e5823f2e12131424383cf25aa0c240818ae92b320aa441b8855183e144c2b3824d00be0744015480d87de00342fe84dd101a03841d380af2d163f0a621c5bd0f1602b260fc84513da254c3ab8348957f038461944718d7e11c47c1926e955b2c3476e885d153716bc81b480d81c25a4c621400585524ad441b880d008600f40028e951de63b7a52ac743197d283e5998b61169623ac5ba49ebadc23dca347d4ed0d1d20ce5ed87b517b91a3e3478833023646dc08c8025004e01d420680731ccd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32240028371073a09549d2972724261cec9f2943f2bf656acadf81f710ba31fc57990d51fb643bc7cb90bb1d9629ac5504255800a0e74128d557020720cc3db8372810f00140438371082a12ac2508ae6810f53b4002858306e20dd43c194b102060fb497897270d7642ac043874909a1074687b90ef0eb2432a081c3710af63e442c18375073a1e0cafd94b120ee317464980a784e6005662f8e331c6d0036220822c801305945c24005801a00540818009014e383400282c11ad2066c2bc82b50f0205fe08c8025003e08f4a584121823e1d5c863411f8eaa1d4c86141038012003400280a70756046c08c801f004a01b415a825100ea1e0498886d122c21a8a053c2bd00090056a768009801a002400280e3002a029c0d9805f269a0af4b2d932f02061aec3a44103a2be00840ed965b0f0216042468e770d9e18f2053c00500120f8400a80e32be20f6c00682bd014e58c42f886c313ba339a053c005057a0ad400483e307c2005462080e32be25b4c1ed91e5001a029c3c797150dd61bc419a8ed702061a5c42184d1223e28d2081cce719521d5c63240a7800a0af415a800907c60f8400a8c4101c657c41ed86c319ce32a43ab883305c9005600280a71f3e002400280e32da60f8456880e32be20f8c1ed934d056a0af414d87930d86076c6f58289002a5c9c90981f92b563bec83e8e99189e3e1a00ac2e518a23a243068ea68013040c004800d000a005467882bd2d15040e002800d00120054053c2bd2bf10056478857b11790026002800d057a0eac0048c8f014e33dc044810280130014006800907a61c3c1ee8845056a00542f892132e4e15748ab895314621d5c1858bcf1a1e14e468c4015800a0ad41e980090e1e0f7442283830b9a005449a8c650e960d0c5074015801a001415e83ab00120f1c3c585bd07ba1e0415a82c1057e0f1c2bb88450da631a43aa8bcf0e0a17bc169842109a2120c0f984410c86254a004c00d000a0af40e840058012001457294d700120014006811f002a42ac0bf80af02421e5424281939dae3b743da90368243117c090417f800a0054006817f001217cc043811f032608b46784193800a0054006817f0be2002485586bb1f0905fe00a811f001a1e040bf83eb19e20f3c2bc970882ff00241d3811f001a064c2bc851e810f01d403b8362802b5c9c0068009002a05fc1f583ab18864c42041cb4716921ecc5a24015801a0014004811f02fe064c1a9835101c253ec0108017010e020ca9a89a7243a10c42268441088e30fcb298c27047e0fac13083a71ebe324c12a825904c6005430989ea84c72c4c3f4826f04e605d477c4259860e096485986132071096658987e904e205d477e4255979e0b9412a87532166413c7788f8b0282538212ad0b920aa3d5c66394e0832733c412c8abf04c905fe08f800507a233c418e800907860d4c1a880e129f6005ca9a89a70976113422084470c7227942fe411f801200342bd8583000a047c2f885f3010a2b44b3f833d0f025c9c35d90ab02fe508c578916f0daa197c22795431aa2109c1f594b9075a09544ee8e85032640ca12ac4d91dde333c63f8da51a1a247c9b5411f8012284c00c800d0b0600143c0811f07d6095485583cf15e21afc115958704c509561a883530267409c735411f8012284c0428ad1001a15ec00283d1064e0e9c7c4811f282a3d1490f9415155a3b5a08fc0851f1217f4a0a8f1680130014a6b8005023e5c9c8558ce3001a17c40bf84f919c65c9c2f985f10af62b44a6892e50266484ca6289e90c22002208fc005016a0014a6b8005001a095447883c708e20eac2de83d10e1e047c855853d27361ec46ab89528a7b17bc18ccd1309f1047e002800d0f02095447883c708e20eac3c589d10b7a0f442bb857906a20d4c08f85fd0e860b4c37f8bf9063230348df8cab0e1e28c413781ff0082113c9cd96112bb2031c4a98acd05264bcc4f485411675047e35e84bb095a38fc3518293023d11c600294d704aa00140068781078e32ac47885792e120f441d38c930e1e09bc5188eb918e6594a12ac005016a0952172cbcf1a6a31245e942899bfe437212ac00522e200342bd81330b061e041f5832722e231740998f91277211c4649869304de09cc1a8835304aa4bdc62f8b170092409c4eb83b30d022e6a12ac6bd0982302cbab8019134d04ce1ec8f2482430eac081c5bd2d8e4b72050c14f026500de3a987572199001608191e5000a003401b85f30d76028406e81b300be08b43c08c3322f62aba050c0370d76003408180050be61e04090857901420f9c93486eb2bea32d42de84870756318c32040a1801a00dc00281030be2048435d97270be60f541e280a083831d242e540a1a7c615e48f2943f269a1e04afa8155196a1a8cb8a8d5b01421b0c6d58ce7051227a2050c46f047e2c344ee87cf03823b2c06682a929160282090c5f3024249a437a95f5224e32d2090d1e50be60f543c981210d865a3c12a41218d764d6c605812101ca543a0e3cf4920c1040e01b86bb0daa00dc1f783ed0f4a0f1435d9727000a00342f985f1089e040c2bc81c7045b122ca6a4103889e1e040818d9b155d071e3c092d50aba00f4b2c95e7284e0fbc35181c7045a06e4b7583aa838f1a8c6ad92d5007a0fbca1381c71cce0eaa0e3d13b15d20fbc11f83a718c6) (ReplayFast.packedGroup 6 0xd3440c425f90ba2ccc59a8b49023a2d1212bc24d007a59cc1f7424d807a001438c878f11e255d445e423b84be5a2a050c05f022900f601e80a10f021dfc37c86f3158617ec07296d3094a57c429842319896026c6bd40a1814200f41ea95d109f1028612b803d07aa13e490983df07c200141cc83a504764d3461e823101425a3c12640a181421cf49f2424d849a4d34909800514da0c0c0028a6d0bee4d3461e899b23ca1aec93486f501ca2abc268912706321f3c58a8b0c849b4d3461e9213000a17cc6e383031eb908c601e84f9000a0e647cf93bf02de29b42c183e10d1d070626e91272e4505ee2988e252a6502ee38c918b0a26143c2b3824d00be48ca043c5270a42298a01ec03d000a0e94130403d800a1c640e082f1074a05ec11886ff010e00f405d90c10f46356435140bb800a05ec1d2803d0732001405d819306e505ee11d8005074a00f40e08421010e099417a817b07da123c1664265abaa12120bdc087000a0704178803d07320e940bd80050e3208c437f87a501760dcc8b6845a82f70f4c0438421000a070417d82f105ea00f41cc823b0e3257542a5817b091e12120bdcd0510de34f410495d529fa121427687a7078a1d2435192d50bee05ec23e85011ea215147804087884200141d2823b010e1e042e38cc31bf637cc0bb96091bb9021e00283a5007a070417a842104ca0f4c67b82cd010e171a2a1c6cf0d450b36a7e800504a2484c53692390599099600281c105ea00f41d2871907da09443d282650a85152e0ac844d231615922a2c6131e92407a2a1ccb52a65150615a86928a7f40dc5ef41c189f21dfc0e0823b091d064eb8d81928a735944242447196f204745d4445bae360f3a14ec2b1053909863bf8250838309840028471007a0e9427c86bb0382116c2e340bb8176171a130c471000a0e9429c877f0f02098229cc005073211c47cf803d074a09443d3853914ba171c23f86a28a7311c401e8005074a14e4b7b85c68a7300141d2803d08e209443d381c088e30f1c210c005073205bc2c188b7007a0e9412883078d761a8a179c2c122f22bfc2238638851331ec653890f13e205dc1388ef484f7328c3da87b71a51031654d8da8807b08ec01e869d0d3e2aba01ec69f000a0e641d2871909f200f417a82f129fa29b4062826304f60a7c66e92132dd2108419d82890a960c1c3098b81179a58ec15a8b40859b341419d842084f7001401e80c505ea0fb2131c69d0d3e3d52062c4f9000a1a7c01e94fd14da0bc417a869d07320e9438c87a507a60f1463595e50dfe08c4682886f0a7a098c04680c484c73c84682842118223ccc187809982ee3a8a01ec4f90d3a00141cc83a5047614e47cf803d0e1e02641ee88450f561bd439e827b08e228c204cc005073208ec1d284f90a723e7c655803d0e1e1a7c38c97272b3e0fb422782f313a2512424385c72bb2151429e84211462098c0ff831101322c6201ec005073208ec1d284f90a720f0c1e883d3078a00f4046934b059a08f201ecf9f0d421a7434f80052b3e150429f803c8a833e7c002855d0a7f29742e2453d837a326a29cc69d0d3e001438c83c72bc22b44635823d0f4a1cf439c82b52bf62baa13dc69f0422337413d81bd148e07ca28fc4870b9513e600283a504a1092e7668da3203d08ee1d18004846315dc2e240b58f02021e2bc94b0800b13e411880b5010e001428f879304761bc43c7423ba79e1e0c5ca837f0d3a08ec61d8d9d2aca092a28fc005016a4fc411844f984620e7400244d987222d72250c783067208bc5574231894202d4002823104a112860028783010e0e6c128848f8d762aba242c5fb1f8617f21dbc7832ca239ac1178338816b001496c8005010e02d4aca839b01ba30ec9ea8250816b021c00283b7090a0dc405a83bf0f260942242cc4d1e86361a1dbd5b72ca10cee19d830d061639947d081771f5d0cee19d830f1d3e40c40bb8ff886334f2c4ee4231877e4f22043c3b7010e00149d283bf0dee1cec9e491d9266e500c1c0823b018a0c648f2934d07c20f7ca1f81db2d1e08c218cc005076e021c8ec83bf274a5c9c39c93c90e764e8c35d8319090a0f7478186d4890b44ec0438005280607e421093f3090a27742a54485a7e6021c89d89dd1db23edc186904e863300141db808723b20efc9d297270e72500c0fc93c90e764e8c518870f06320f744228471861610865b88b6d0f722dca062c0c5098202f21dbc00525b209421bac78f04a10dce2fc91ef0bf90cee7d98e6902ee3e92183cc071f610b9617287230e522f72172cb710e3a2dd214dc7b516e50a2681f900a84cb1af425086a284c3208c2fd42599b6e0cd2049c0930b0605b205ac57b04b202d2043c00525b255d404342598f060efc1bb80bbabaa17ea05ac57b132a33d2043c259269a3224043800506ca2bdc3c98265297a02d416082b505360f8cb6995f103660a2409b81f104c25744ad594d901763f447c38bf31d3203ac1db40bb81760c1c2a18e9705c90c1e1ca87b917f90b962a18d1128ea3292130c0050f262bdc6448260816b099412c808701690b4e1ca839716350a2619894c103e502d605a83e684cb021c3c9800515ee096464483bf04c334ac2474259810e33ca12ac6d11485021e002837106ea0e743c180870af60cec67a4087810e0f7c1f0934d23ca)) (q (ReplayFast.packedGroup 6 0x2104239911b1a2a10040e29449199108c66bd86a50a7a08c4379937686e712f426684cf136656e44fa87c90ee210a436987912cfd062e3d1868f03163d943d184c7097a1334267861720ce0dcc91284e5090a1ecc276cb97174a2ecc5c28b450e120ecc74144e5899a133c8339225097a185c0b182910f662e945de8b85168a0e3c4c143738b1e0dcc2428b89176e2f745cd8bc117520e3c9bb86a508aa23f447d888910ee11dc04b8538890b486c8fd43738c1a1e042c7857d09da2edc5ee8b9b17822ea435284d508aa0dccb3f8b89084e0e3c27c9377148e23f447d8bd9111221dc209847709f6062482d4373860256dc242852684cb435c8318ecf21b6051c04d86d3100e42f20c5c7cf1eca1e8c26384bd099a133c30b858f0fd2099434987f10b1e57cc3ca818b101a098483b87b309c9062e0c583d107ba0dcc83b84e88fd31f3c7b287a3098e12f430b87e8901b31bc2f0824c852315fc3c887e50da20a423f4c58f0fd21fc63d98bbd17662dc43f88b85074a35323f8c4a1239e228c1cd83bd09c91fa62c795f30afe1ecc3ca8163172e2ecc5b886a50e120b9c5c2907704c213943f2c79107321b449a083e88f9f3d943d184c7097a185c2c787cf0d262f7427c839516bd1f3e2c784ed1dba2f743e791cf09420e0c27c47cf96ea1e04af9857f0ac21e543c8826120ee1b4415f94b1090a356c5738c8089430e648e7437389420dca3d8d69f17950a462bf94ed15ce4d04af9884a851b4b54148828c8f4f278c8ae47a3899a133c4d986750ee11e5606d92e48f233d1c1f7474b8bbe2e9a3a4c165170d1c1626387048e831cd497341eb83d648fa382c5690b911be635386a518351bce8e384768d3f1ecc5c246978f662e5a349c35706b248fa19ac09704c10cce16883bb20ce1d0c1f68333066a04a45f8468f8be62a32340d35f178d194e1a189148c872de41c78b9f16f22d946978b388c7b2d941618b508c23572448c460d8e061c246d745f38f662a222f8cbc917ae2efc5d38dbf17b50a7614e91bc8a8b151459c42eb82ca0baa2cac38f072e304a26cc2d309b22cb2242c48517bd160e43f959088d3008c01484692215160608c811b004e01d4206457986aa1cdc97345778732299a2b2cb7717222d8c59b82c7075e440a290c3970a41152e1148225163d15165a28b43167e36fc59e453d98960e5c6e945398a7623fc08289528a4f13e45ee44ed89da2f72290c38f163d147e3848e828a27254c3ab884489f32edc5e08bdf17362d7c0838e4726ed13965ee94e709c913b65db853b178113965ee8bdb16b62cac5de8ba51c5a4da2262cbbf0bba2f22255c2c9066d04861cb9644806f00dc6bc90f2823f047c09090e889431ecca73431986322f7a247cb090db21ad45a14485872e2cba240d30b1ba111c61c7894e88d72d6c5d982492769116e7d68e6f02ee3eea210c39918c1106e5af8bdd06862dd21dbcd011a2a32f21d2cb8507622dc21bac46b0b190dce79b8ec486831bc489e4319974e2efc5a38b73139e2f5a132c26529ad0c4e5518c9a81ff03fc6c841ed858607b2005c13b00150b3e4e489c68383035c0e042cd99ba14f2130c39b15ed097e23e8ac084af1cbc4b041ed876a0c4a0e0c04903d906667388cf08327139456b417b886a106a0bcc597068104d681487c2818b039c226922681770e34b2f40118aa2004204ac38b1041021e01e8005016a025405d80c5010e36542b040bb800a00f404a80b50176031638c878f0efe53f44e88cf1230a1bdc37e93cb026902ee06280ba826703e450940bb9f3e53f445e40b5807a001405a80950d7604cc05d82cb2ce212845ca40bb816a025435d877f141602543bf80b528be04cc0028719007a1e3c35d80e1030e2abcb2e8cf1265a029419c8489096e13142408929045602848bd85f70b2a140439d91b1017605ec7a89393232a58142768e59161a2aec7808f3302f242ba099c005007a1aec1db80c5810a1aec3bf816f02d606642c182cf1dfe0c12050c0190141025604a80b5007a001409980c5059659c41bf869d155d04ce3be87810b8a04ca062c03d000a1c643c780c50b8a064c0e0424d974a11c45b241c1818a00f400287190f1e172c0d1c4b70bf9031605a80c5007a02546788005038217ec25584b7034659740368115004e59f20e0cfc32b4259f40e0418781c2122cb2e41339be237ec6f681871bf1025605a8095000a00f40998a3b2ce627ec1f74133807a00148958a6704321c643c783592aae093409940c5807a17f44e688c8812b02d4042803d000a1c6445b8f9f02de05acb3f945f0332160c00c82cf012a331410c88c92e3617bc2858ed71606097c13082570f220312130c25d1ce1097e1e797090a72582212bcad504bd06e68c7881906621d04b8740b5807a001438c878f016a09840dc803d2ba2066c2ae825684c3001401e871906e9093612687b90f6a29a2126ca6f0f6e29920dcc24d016a00f4b3983e8816b093401e80050e321e3c05a877f0f4a46540dc819b2a2a095e18c85148373001438c87a5077e1e9c63540b584ae093401e80050e321e3c166819b04c20afc15e86d30a3e4dfc0dc80b50b89098601e800504ae0f5c15a826105fe0b2c1e742cd81e622dc12a4257807a093412b819b000a1c643c785cb099613141f7826582ae0d5ca9b811484c3) (q (ReplayFast.packedGroup 6 0x1104ae392bb09bd02b61448263015a0ccc2dd8bad2e4e019c340428984c602b4199828905cf019cb938d6c8513098c0568333051216fc16dcb77171a5c9c03382e68513098c0568333070a1004b4888b5111205942dd85bf0b1e4e7cb93952f05120dbc16d440182ca2c045d5939f2e4e019c26d8a9316a62d9c5d983870e5e36b21c2d72716f61de435d8b010b7e1df42c78b7d16c24e7ca978067169a2c7cb6c8b85020e0b0c04d853b1bb65d621b7c3870136089ca3842eb96ee0b9e5b1819f172d0a2658f8b23163a067c0f7c067165502b613185bb066602b45418263066602b42df85bb236e1de49cf8067151a29fc53d8a7914ea29c46b68a89076e135c46b870d058a0e1438e88b3274223ac54381ef14e502b62dd8289179646dc2dd85bf0b1e2e4459386a901362dfc113838b0eee2eb40b7877d273e019c5ab8bc70d02041c38682c50e3a4a3c0e2871528de5bac31d80ad178a1004ab0858107ee18ac2b88513285238245dc42898b7e16ec2c78289236e4e7c03382e709ae0bac5bb8b4f06de2c845cb8165271a1c746d642eba73e019c17384d705d60594b4888b5117222243ff82db070e30dc38e846a85b70b6c58d42eb963e0bac2ef8369897a2de2175c4d71afd0b9e5bd8b53171a2c8c173845705d61e741b4428982de163c5c48a01176e0a241d4842b16bd0a265db8a0105122e6a215c387020e4ec415e83a707de542479c4289a19e22cc43b84d7273e019c9fe842b020e13ec14488b31082305c625874d186d10ae9cf90cf116a222460082db81361aa416d88ee876f12f456e436f8bbe12f45c542dba28e1c5416d8383015a39f427985a086674b6413142e78bbe12f45ce42dba3965834b21428981363aea131c18701fe185c131962723e21cf46b642638c2e14cc07f42318afe472c236418f92a60dbc5884187831e16e40c3861701fe4c8c3bf858f25c64b54173939904623504234842f04c6133c35d91e32cba0eb45868c6f06e60edc3818333085601cc0fb82db0c8614e429d88970a2a230c1e983d11f921d548d2828916dd0b6e5ce82db171910ae0c7861701fe08c42dc8469099a10348f886eb1fe648fa16dce8316f5098e1df87ac8463185c07f939905ce061c971818f0b724c8c3bf858f2be615fc2998291099a2c0435d91f123c610b420685610dd61bdc6378373161a0eb456881f925aa0edc21586a32bc2098c11e816104620b6a215c3ad099a48fca15917908561a4c16dc3d10b5a0b6c29d8ea888572b3430083ef08560eac16d823f0a7631ec7e488071d7910ae4ab8638876f2e945d98b850a3e2e5a1b9cb8717b64df45da42e781fe250c0c7c18f030e185c07f93230b1e0b9c58085f086df14142818f2b1861063e0c3861701fe4c8c3bf858f25c60b9c2678b010d76478c2999727098e59741d6816f06de1c0c19983b706e6063c22c8b8f16fa2cf41c781650ae646321dbcba117222dfc59f838f08f5063e1b7870306e611646b985db116a15942a2937308b6223c35b9131031d0dce5c58b7916721a9496b436f96e22e145d28bc7177a0e3c0b282c70bb64d5a199d541293a144a173c0ff0b92132426189b30e22285a0c3c61701fe12e425f818704cb36cca9e8ad326464b8c1df930d052210ac1b74187896a172207fc0ff1516131c0c387a305ce03fc30b84bd0b922f6c5cc84cf099a0ccc2678bb509ba1ddc30b8b73206e0dcc7308b5d0686041c1db8ba70b1e57cc3ca826120ee2cb45a386a92386026c11288851bae5d2a0c3c4c708e61e8c17380ff0c2e18042e48781097a133c266906717322ed45df8ba717b614ec2f090db04ca1b340c3447381fe1c1494687a305ce1ddc07f86170b1e172425e8bb516e640dc5df8ba717b613541b985e10a762d74715889314310cce090833305210ede2c688a3239e30cc1e8884486e7185c250857f09090b9e07f8bde852359fc23442318d26062e15e961881ff08c43d9818b098e03fc2e48373151108c654680ff8316131c25e84cd099e185c2c785c909ba0dcc07f823108d23c642c6840d024253f422986a10d364adc6198bff11e21ecc37d8383156e2e5c14883cf052e4acc93a949b0a8e1902148c4a104c223dc352878911fa22241248476846303fc0c584c70b920dcc3c086170b1e058c2bf82312cfe04843d984c70522358c67f8d31076e1c244b78a36852312f435282910d6611541db859505ce1b5c36d87090dba311c61543b7898e12f4b8484ec85cf1a942ca878911fa22248e18b2a8523341c6c08d370e120b9a118c4bd098e17242bf95f309ba1334267861706660a441308485261214b4745852f2ac21cfc21480292c7d03fe0c584c70b920dcc26e84cd099e185c2c780ff08d23c642c6812129fa114c61989531dba23c4451826107a221143ab82311b5d03fe0c584c70b920dcc30684bd099a185c2c795f30afe1e545ee83b72cfe0484b2480ff1a71048626e84bd099a1d0ca4d852f085204a40f540ff8d4a1e0407f9709024103fe1e78473057a0fb41f5930901fe14b4745850b085111ce352812182421e2447e888923862cba1dbc4c7097a1334267833304c241dc37c8473090a1b143c488fd11f6222442084e523860edc6b344e5985a303c68a8c00890b1a4c3f244739b0a35746848c2118f20e5ca63809b044a23f447d8889104a) (ReplayFast.packedGroup 6 0xa14639403581622f4c35d8a85057a5c9c36a8b6d2c3a2e0401a82c724d245341d68b4103aa218c57a838f070e2f441d48b5883ab197c4619297179a19ac4f4403581622f4c37593b117a21ce45e686bb057a1b5432f972716da2a145c0838f03aa130c01a8b4083ab2a140588bd30dd64ec45e88b81071e1cc45e787030e722f3435d82bd0daa197cb938b6d082a22648768b40816302c44f48967091e095c39a81d524b2155c81342578f2e095c247849d0bf61cd434c871124be585c92c8c1d09c9127615e849c891f0af49418bcd0d32095c5e18a8500ce25243cb8bbb107a123c5d1849d8d7a5522247c4db0e4a2c1c54a88b5075a223c4618289093a2d0212bc4f71776095c8f08ba3057a56dc9418b6d179a130c4e78b4084af2e04542806717a20e3c27b82bd2506130cb0b8b41076608a45e686ad17762db458281e110c64834461890d04ae123a27bc7810f2e259c39a84dd09ee5c6c53189bd2e120f3c15e835b23d113de0338bd1150a2d641ca84f7045e2d6454282bd073656dc52c928316da278c5e684c3168207845d785a1a7da041c7b344f780ce2f44542839517020b1415e928309862d0465d886110822ebc9f78453838a0192058c9e900ce222c5e88b410d6a2ca411286a7150a16843bb8baf279a23f441788c32c2e2db41da883125122f3431581e109ee233413c840f092a114c0588aa9174516862e68b29150a019c5e8961711162db45a08729076a1ad43d089050f8a4f345d74599933e4dc434c95e48b2b019c4f4441597860f1497192db0b9a10545dd9373096e2e4a1c8c391072e2d649cf8bd08b2303e499e42f9829e4dbcabb812c826303c409895fd05f1091e12392be8afb1af4a6a457380e2004489a4571a502195229ec48b0a7915bea238fe68acb0c3c09d940085f3144417c4547889e244a2a1c4a5263114f6a7f92b72e124f6a29cc221228905e60b281790ade1b7c37387c7123a1a5434694208a4306c40d7807887af16c49bb43b78e620a14934436986aa011c02485aa867f272429083ee857713c42a44285857a099213bcba5033e2e72132c265067e0f5c1e983c507860efc1ed829f075a0aec1b48c6f161a1cbc142858f0da609dc8ab93d726461ce4acb80292ad909de11496830a3e49b435881e12c760edc13b853910561d549cf87c517662cac67083728a7330bc0cf834316a50ede35881e123750a161b4828505760efc1e183db13d2157430180871ad90a161b482bb076e3914289836907b60f0c1df83d3070a0a121dbc265077e0f0c1b4833f058e144c1e983db075a149c2e685e708b60edc1b991031ad91486834855b0ab245e215dc265067e144c1e983c507860efc1d68ad3290e5c7c58085cd1c4e27a422d82bb1766451c4f487b906e50aee163819f0b22135c5d28b2b057622e4906866f228e0e341b9451f97aa067c5d844ed8a42397a213cb4124da2f321fcc7b918ad0e261c4838d17c109961e183f906d2109c1b4826507f20cfc28983d307860efc1ed83ad057a2db425e851f0b9a2dac5b28b1d08b21a9c6da8a7684cb13b4b1384ed0a260f4c1e183bf07b6099428fcb6d0a4e0e1426682bd22f20564142c1991ad90996276851307ae0f4c1ed851f0d8e36cc23282850966039c22082648a3f13b41e1851f2e3e1b4c1eb8b7121b62da42ea8b648a3f1804b8f855c89db144c71385e707862db41e183f9084f1ee45b843b78d760eda1fcc3c307a6451c5b9433f87860efc19f8b60876f1e3c3c986eb076d0cfe19f83698a26389a19fc3bf06d22e0c99182bd0a3e1dd43c283d707a60f141e183db170a2cd42a587b917022c04a4185e716fa2de45bf86b709b60cfc0ee847309da2d3405b882d0686381c511433f8e721aec3bf96830cba0fe43368427067e150a1b4c2bd0a3e0f5c1e983c5077e0f6c1b487a5170a2cd42a587b903c21ac42768b81105a4b2c58088c116f24bec5be4369857a147c1eb83d3078a0efc1ed9487170a2cd42a58b7d0f72078435884ed170220b446092fb06d1149e056862888e70844239451f87a60efc8a38b868a270efc4aa83d707a60f141e183db0a262544360851f0a4e0e241c6838f14e614e44e9818b133914e614f82bd04522664b1d81e10d6213b441687552d4d14be4dd819f1369149e8a389788a3f019c4bc838f14e60e3c1c487310452147c39681e10d6213b441688c10c8e197c3b687191295147e36089328a270f1414f851f0a26251228fc3c312a1144e360926d12d5142e95391f6821703ac27a810a8a071dd463644fb8c3218540c344f98e322a7c26f44ed87d20fbc1d6928489cb558479685550a59137e1cc93ae8993075c03244c38d7e1e046059709051245bc23283c11a89126e065849a897f41dc95b88d48943019c9cf800527310ede3d480ac83d74e7c3bc856905ce019c53c89171ada29d453f8a8914f61c1c162859909ae07ac54393a111660edc96741eb835e07aa173d3a305cd12162aa80110aae31c20dcc34d037111ee17b8115004e2882239d473125911b6b6482d488d7476c1e744698a9e154c8bc445b8d022eb222bc615015910be10990d2850b0fa414283ee88571c24b50938a88031e84483889f26390cceae2833310910e1631080ac86df0b244cf83378c9e0cda199d5c5125617745cf4289ae124adc90f4263a552)))) (q (q (ReplayFast.packedGroup 6 0x13fca2f8ace87af07ac5458415151a1ecc3da8a89091e00d20f5c415151a07ac01a80671dd507ae98885bb150616fc1eb84bf03d60e121ebc415151a019c544871d262229fc2dd8a8309ae163c25e8a7d25b2541c54a433f8bf629ec1eb8383082a2a343d987b5151200d4247833f14e20d6c2f843d787ae29fa2fdc415151a1ed426380348be30e4c53a441585ce2a2c2f88a81160200d415b84148be317c401a8a7f05ce2a2cb9382b7151235b49d283bf0a661ce452885cd0bce2a1c53e8a5b150517c615b82e7151610563dc8a88802f005c20a433f802e0cfa293c0170a4d148600b85208bbf005c3dd44f9802e13e227dc01709f5121600b84848bb7005c3494469802e11a2148c0170521048600b812081ff005c07f40ad802e02b21c2c0170709061e00b818686eb005c1ba40c5802e0312179c01705e5175600b8a3c8b73005c33845ad802e2b222d5c0171e7914be00b86e28a27005c57f44f7802e44fa048c017012113b600b902689cb005c83344c3802e2902259c017149512ae00b88e2859f005c167449d802e2722247c0172581120e00b910e8473005c11c446b802e3d821e5c01713fd0f2600b89a686d3005cb6f4367802e4a6a1a7c0170cfd0cee00b88a2856f005c71342b3802e44e2157c017239d09a600b8268852f005c938423d802e454a0edc017247d05b600b9220816b005c8a140a1802e480203cc0170565018e00b82b680c3005c6b2405f802e468202ec0172305012e00b91788093005c8864047802e4622015c0170055011600b8078803b005c4d9401b86fe0f641a04017802e08f431380b506d208f4300801d00be0174030806303b625fa00cd5e52309005e024929d002e006402580450d7a11942594019802e245c02e804b008e006411e829700364b3429680a109062a5a00dc297003205b400d895d12c613dc00b8917009622844b58413014226fa14bc16d2df208f402587c90169088e3da8034803308f426394f8802f01242bd823d097a178c14b80b5098e005c48b805d0152012c4508019009205ac02f895d12c625ac4ac841317da3b2408b809b05960d3c4a08223266d0a5e48b801b0b6e16d411e84c7142108f60b6801b0f6a02c40b6c01d00be0174030806312fd012600e805f00ba0184031897f009205b40ed4223803a0abc13083ce83b7006c0258951006a1ecc4b988a1098e264c4b58959097a006c352862b12c61e1448b804512ba5be44e78945055e41dc255894112aa13b41d68ebe82db006c00e805f00ba01840318766809302d4024804720dd012624e801d0036017c02e806100c601241c1897f12d6255405a8725069e252c8848369128a004447587b52df2047625e80348093012405ac01d0036017c02e806100c613dc4bf4049893a007400d891700be017400c806100c60d3c08b88f1139a53e4b1484c7055e257401a897f12d625544a585ad15be251200ec11d0092007448b805f00ba011c0d980b4823b1aec94885132a91012600e86c10036245c0258019002e179c2f585ed02da01244b5896312ba25544b284130b46059430b901c809300742f385ed0bd61b0400d83c90796245c4a8896b12c625744a288f912c900762998917003a12f48f183ad2c4e006c4ae897312aa123c3818945098e3a0c4ac401dac4e006c01a87b912e5006e00d92d912f1006e08e8979003a006400b939f02d646dc00d9727128225544a2894b12e6245c1c5805f00ba0184031897f0092063e3db859480931c7447585cd097a1ba4b7a401ba36e4e7c00e891700362604111898d130e26744c286c1070e0d0c32c89988037254448b939f00ba005c11f915f12aa0e2c030805f06c600640b581170092011402382c700362fcc0c783e103b630e429741db875e25120c7c9170092011c19d884480374e7c48b805d002e08fc8af8955044e0e2c00d806103b608f400c816b00be045c3be804b008e018c1d683cf06ce1aec43186a32622451c38a96eb0b1e11fc8b0846b07aa580c23a818f171d007624784ab055e0f04111801d12a9088e4d589a3130e019c261401d89560f04247801d14de27cc0338a69033e291200ec01d023b019c4bc401d895600741e0811d0b2a1edc4b9401d89560abc1e0805f00360184111811d273e00747334223856a011402486bf052e12f411184ab075a019c2728a2689ef1ecc4b9411d93de282408e8a648987263408e899c855f08ac15786bf255d0f2e1e584f6869f1cdc1a743c98e7a0f2426144f7adf65c02272c04b1142297c31584c7132628745278a3f12121a221a7c049008e0d3a261c2d1253d12ae02480452e7d0d3e1a784aa893b012c02486b92c25123eb9386bb0d82011403082b5078a4c1222bc72d131d109e38696ce882b186422b43a9a27627921c8c6cb0d210b366758b2a84cb2b9cbab41d5983a14749aa403581622f4c542803504ca2e040ea8b4122aa00f497142658d7652842998399000900d60588bd32e4e2db4542803516520e4435d896704ae2d040ea8b81077e52842999165279257449b08005010e0b348f2959517e6346c60c809b1725095e8aa8cc125c6001404383592be907560588bd32e4e2db4542803516520e4413681d50cbe095c14f82652426109a12bc0b125262f4a0eac0b117a65c9c5b68a85006a2ca41c88b0510c6230c94b8bcd2426) (ReplayFast.packedGroup 6 0x378c017862d25a637bc07687bf00fe37646ea945e82631134a18412b861218bc31580551c02079c40f88831baa18b428087430a2e04ac288851b2726387470a841d0922125c6ef9415256e1e5496a94bb0b1a0f3456e4085861218bc31580551c02079c40f88831baa18b404285010a2e146c70e8e15083a124424b89b11bbd0216184862f0c56015470081e7102e01040278de3005e375431693bf1bde03b43474055809e378c184831f06520cbc70380851bee015409884490267189c50d41319c264efc6ea81310dde287a098cdef0262188c30e8e190b0e387427a856b175904c60268dd50c56157450d874727f610c41a48e1f2b1a215a02ac0851bee0c7c703832f0652013c6f1802f061201346ea862d0c561404288851b0dfe385402181331c2610cc20c887b10f221cc3e18055018e13d40984133889204cc3188e1e826700bc0a98057021e22040638859008a25ec1078dfc821f146c70a8043009a015c21b957c810b013c18f8e071bc6054c18480850656043c70984490266069c400880510f221544bd8dfd00ae051a099c1530292158a087c15306560214087831f1c0e013c6f1802f061213d470c8133065a0c8c3a3804329923852191c32b009a0c8c8fc843b1c3d0cae0698e03042211aa099c04f1bc600bc0268dd50a363854021843323f2033c0658dd90a7a377a042c04f06560ca46f18175031a06246f78e191bb203e49698133010a50b42888379297a5224a4b802b0d4212341ff410f863e381c027832f0652378c0a983091baa043c1718dfd08861bfc48c86330c6e532470f8e131c2a25dc438887900ae581a221c1530dde14448fb432388a2244c2b180c702931d1c19641478c6a387a0a0cdd5040208341038e011c3e37f4194832f12bd04c6af886231c31015e316862b0a02146c70a8437083101560a9862d080e25dc218843b1c2a387c31380e50a360d3ca1f404f80aa013c7038dd50402015a02ad13b06123754317862b00aa20540f380579c020cbcaf24055809e0b747038309009a59da027cdd506465792026c62f0c5601540268df70282051c09d8de31c0e37a402783090cd9013e0268df7027637a40a08de3028e381c0a48e17026e3754098404d888601342c88de9027258ac6f1404d888601347038143027a378c9b78de8809b37bc027804d1baa18bc31680571bc605140768e1709c61a4446285298d1a1ef2271c1391bd2051470b84431baa1c640ea42ed8c56198202bc44300ae3754316862b0ce221ec2718de9196e44ec280871905da10642948e1489c7013c026805700aa04dc317862d027e03bc70b86930a72202440987bd10da020403f8ddf1bb2035caa2846f080a384c22484e31b720112349c671118e1a46221805700aa18acab786611c3d19c602a880b29ae14e6317853888870154317862b0612110c70b8145027e052c6f18de91c0e19b618f8e0103ce205c405913b0a730b7417b853888870c24027804d00aa3754317862d0c56110c6f48139027a378c70386711c02079c40b880b0cda37bc077868f8f7e1a36040807f0cff377ca2f8dd88cdb18bc64488d30cd919c62218de9027a381c09c8de31baa0c8619095e48cdb0b7429cc1cd1bf9110e184804f009a0154317862d0c56110c6ef853901d203e40788def1bc602040a187bf1c0e205c18f81e71c0114e6184805700aa04dc6ea862f0c5a18aca51942d232214042888e1527261064440881d03ce14e2221c05700aa04dc6ea862d0c56035c22194a3285a464428085111c2a4e4c20c8881103a19b429cce01063e381c89d81431bc5110e02b8055026e18bc316862b004e007c0958a2f01e202fc1368de30922050c703831f064638040f2881f1106105c70a84430a722a92336c62f0c5607940f3826d061202f400f91ae8cbb26242c5869b08ca58b42fe42f18dee0bc497a46598412248a2b9c6690ae514c626e949b13a214c2278c4f1032e50ca2a6c0ef0a9919563b6876f0436156c290806307dd191e31280ac8c8322bc89996950c81190e26b859d1491190626b859d2da918662638a971cd627f230ac067172d18469f994f1015918362e980348aab13041a74485890a00442aa94b5003900260049015070e2e122fdc4d50c561cac44e45f38d96251a2f8c44f181516e606d87ae86630d34ba783310e8655022b9c71124c25b5c32d457189ca4892259c5d52b3d124e2f1862123310cfe09d9241024904be1aa83bb025e0cfc0d880e307ce15cc249433fa0de04bc1aa873705a21e0c259833f27d512ce1aa87371e7641bc097814f11ce0d5439b83bb05a21e0c259838128061a740f985b90ae21d12259c737067f4efc7ef8918825f585419f835507760fa4837878309260044a33812e89270d5439b82d10f0618421ebc2c1069d0cfe83787370e224a9a0f5c15308d5047620a8a8d09662a1c39285f114e607ac545833f11fa230c1eb811d0be6263c53b43d7882a17c42f9902e823b07ac545833f11ea105454685f114e61ad41eb8a710d4e08943bb84b3150e18ac46789010db2124c3da811d14f917ce0f58a8b082a2a343d99617151112ce35c8415151a07ac54587b315121ccc25945f1882a2a340f58a8b044607ac5458415151a17cc1eb8a7103d62a2c19f88f522661054546849d221229dca1c8a79077a0b3a27fc3bd0556)) (q (ReplayFast.packedGroup 6 0x4cc06c80fd1c2e13cc6f181552856013c6f740fd82ba21d440e813310e221e445d803b1bd218ac072844d0c4e01142b38a1b03f61d1c280866307e2387c70a85d5122603f2099c03b1bd218ac21c843b0866385c70f8e1502ba03942a385d501fb54fc076ce011c0e3e746fe40d990da1fac4388879006600ec6f4803f0c5e18b431580d91bc603aca1987bd00f603b46f780fd1bb201f46ef95ad0922105c2338e1481fb036443687eb007637a46f194330c5a00cc438803f0c5e03ac3de8f7101da37bc43988a7009a3754a2f95951bbe03f40ad8e0705c637f412e8e030412033402d40fdad3603f43138e1681fb5a6c300803b1bd201342a485050c3e3872076cde31baa05f4040867e81b321c4019803b1bd200fc6ea862f0c5a515407480f30f7a1a346f7404f90e200ec6f4803f1baa18bc31680ef0a5100ee07e803b2d02378a01dc04f01fa053c01d8e13009a18ac9f2850101b221ec45383f11c2a146c70b843909e6152430095f481b3013c07e85911bde03b401d8e13006618bc3168873042a385c28d8e15008610cc3df8405010201fc2378ddf1372376201dc03b1c2e03646fb8627088e4d3491a403b807603f2087c62d0c5610d409a40fd9bee0366027936f01b1015e070804480ab037c0d3404187e6129ca748651037a127c351403b888e00ec701804f009a18bc316814f246a164407281fb1bde4f9499e936f0a02007c07480fb1bc600bc02a8e07090645a470f8e01087a010402b8ddf019a020490b40578c5e119c1fa8e1480ab378c00f81fb0c56015470f821b0a8e37f470082e3062a09b413880bd1bbd01566f1801f0a023754316862b087a04c446288c710f2202c20c81411c2a37f431b8f4a8077013c223803b1c0e015c6fb814f246a02d40fd82171c3e37f402a8e170262231c405814126de378a02ac0550265015e0278057196e03666f180df0239015e01d8e07088e015470b861300ad0156073815303d602d45f881fb042e387c70080551bf900ee10e803a80af111c07e8de30a02069402b810f087a036470f410f8a6e0134b4382bb015a386206ccde301b201346ea8059086a38541f984a70c6a37f40a0880b10063ef412f827d1bbd015e29b844701fa0364280804d115a22a440888bb100a04c470f805700a606b202bcde301b2069402b8051039903f628080e7009a053427b80b5008a2fc47038e1f03f6085c7008dfd00aa385c078c759087a160c09840df831205d40c68dd91bde57cc70c40d9a9fa378c0c48175031a37646f78e1901be28b202bce171bee01346f192571c3202b4b4388a9100a34ea02ac0310c56015c08787d91101013e02a8e0103c60544027820303fe387c05a8e028077111c073803a809f078c0278219061218bc31580551c02079c40a880101e2378c06c8e13088e48d401d8df701c256746ec404f861218bc31580551c02079c40b880b01b2384c0f18151009e385c6fe8f4d047e03f421e8e1f016a08847018acb048237620f4c80b2476578cab08dd908de268207ec3090c5e18ac02a8e0103ce078c078881f119620746f1802f01b2384c0a88041009e385c02687cd018e120c70f87530cc503c60f180551c020c24317862b01e244eca2582dd1bfa07f4a0e40d981b253f46f140d9809e385c21c81e3063a383c0a880551c020c24026862f0c5a18ac27980fd10ea21c4436881d10f21fac0f381e9040607fc13682751c3e380c6ef89a901b211149868e151bde105ca12849129ee37620f1c0551c02013c70b83090c5e18ac703820103ce205c43994fd1bc6078c7098215887203f20f1c3091c0e015470082010c5e18ac0f38817009e385c40f88cb0262387ca7e8de3101607360a081498c6a37f20a0c62f080504c63158759041a04ae21e866280ab0c7c703804f1c2e0c24026862b00aa387c3ac820d087a198c465885b069103f6316956a80ab0c7c703832f06520c246ea862f00aa050419783291baa1bbc09881490256380c02a8215063e381c0278e17086a010c026844f246a37dc06980fd1c260fdc31a846f090e12246fe8e191bb2064490241318256380c02a8215063e381c0278e1706120134316862b0a02148c70a8043086a1064440887910b245d416e913b1bc6078c6fb844f246904ae0958055063e381c197832906123754317813102831bfc9c98633227637f46f182e3039a202c429897a82630cbc1948dd50dde050409881499c2a11141fd4141842a113c91a8df7019e032c6ec8ddf050253fa098c04f1c2e10d40218055063e381c026862f01fa384c31a88191bfa44ec0188de30f960b8c5fb40fd809e385c21a804306120134316862b0066543402d8857110621b420c84070a7613cc1a38de305ba44ea02ac31f1c0e0ca46ea8141040e082407e8dfd1c0606dc141812b00aa461c0a680b4825704a405a4055849e09a41fe404f82a6013c02a812b1c020c7c70385850282083410382090dde144470f8dfd1c06114448994c3036e18d42b182ad111a4752095c0551baa08040fe82030256381c6fe8e1f0e86144418d895e8257080410180859c0e55a470f4055809e378c017815306120134317862b00aa380402081e7102a20040428df7025605246ef80cb0f8610c42af860102a601340988e19031a3ef20a4c12b061218bc31580551c02079c40b8041009e) (q (ReplayFast.packedGroup 6 0x3c70c84872bb6509c70a8027086a0034a2a8879110637dc45287f71fce37bc05685c32d0e15ec02d4041808e001c709803b1bd21224af18e491cd638546fb8def086a15bc006400f808237f402c80411bfa001c7098e07001e051c023804d01e2183ca2a8df6801f00c40038e13007637a401f862f0c5a03a407986351bde387c03f800f0261016617b94d68083001c7098447008208141038e031c0e039c27b40418082183c6fb962b00b237ba020c047009a010470f843d01e2381c04088ab2af5020601880071c26111c01d8de9007e01343268923018e13dc70140418062001c709803b1bd200fc317862d0c56020470380411bee03940aa962b0b4a37bc70080ef00fe5ab47ce4041808e00c40038e13007637a401f804d1baa033c0c8810f067e3854184830f00823802040c0470062001c7098447007637a401f804d02ae17541b480b51bee031c7018191021e06a470a81e9100501660238031007637a401f862f0c5a03bc03f87bf0fde01aa023c501000e384c01d8de90a0a141c70e85431c2900c60038e13005e378c0188dfd005a376401c8e1701c212243158969088e00ec6f495e31e0e2bbc31a8e15008e2a4470f85071c0e56e43ac8a4c8073038422381591e0e0112019c62f0c5a4bb2006c62d0c56141c20c40078072385c01d8de90c56001c6f780ef00b200cc70a4007800e00e470b82151bc600340aa8df70c5a10e420384ef1c32101423780ad0b96170c95194a50af62f3c02dc6091c39016600380391c2e08546f1800d02aa37dc3168439080a11bc01d8de900b6221c65a8ddf0922129402c405b800e00e470b82151bc600340ab8e070c5a10e420384ef1c3200ec6f486010c2e38743ab854c801b00e470b862d000e10e420384ef1c3208546f1803b1bd218aca158def01de013c0198e15015a0032019d521288e0532006c05b000e00e470b82151bc618b421c840508de101c2778e19009e37dc01d8de9285637bc0778033007e01343178887088200346ef84d11bb23a9404080e702ee1efc3de8e030fba1f2c3eb809d05420b5202dc0070072385c10a8de30c5a10e4202846f080e13bc70c804f1bee00ec6f4942b1bde03bc315849102f6385444384a51bbe016670e85052819013e31295f48073001c316804f1bc6113401c8df702ba189c02c8405080e11bc27a85671c3252942e54059889a00e46fb815d01ca01140fd804f1bc610ec21981331c3e385440b85d52a7e202c70381411bf900e601d8de9009e378c07580070c5a00e430086211c3213d48ce8053080d00e62268033007637a401f804d0072381c0af80c50ace380c3a3876901a6387c21d86648073013c6f180df000e00ec6f4862d0072386427a840712ee0724563843b1c2a0c2418785011c3e149470040398c5a001c02c8dd9007211bc202843b1c3e11fc067804f1bc6037c01d8de901d601346ea917701460b74171823f1bfa1b346de4039819e00ec6f4804f1bc603ac0198039086638544438ddf013e406a02cc04f1bc6037c2268033009a57cc245822d1bde124402d8039086638544438ad91bbd00e606f803b1bd200fc0268d0b00b2380c106803880b71af46ea80d30196380c6ef84a303a5016606f803b1bd200fc614404f809e387c31680070876101423781591baa54e46b893f32bca113402a86210c3638642c39751050d01562af87350acd013e0ac8dd5009e3854af280b51c0601343158e3b0eba1404b0883f10c02189c43c8df71002034c0d5404f82b23754a1795e48053056422880291bbe289406d8e070166283440a89211c3900a60ac80b51c06114401d8de900520da44898e07192e3802014c62f0c5603846ec80291c0209c423681e4805303846ec803b1bd2013426086512ae2319c014850129d23abc184826d1a4e0492003c87510e221cc40e87db1006013c6fb8007086201640298439087610cc70b8e1f1c2a016c70180551bc602cc06d80e11bbe376416a954b04da09c42488e012ae200a475740b3807637a4317862b02b20da44898e072a16380202dc007087600e63698e1e800f013c6fb88710fda21d4408803b1bd2001c70b80391bc6056402d80c701a60cac09a8e031c0237bc06285651c0d016e01c8de3006621b40038e17007637a401f804d1baa016c0598e03041207fc10582051c0e380470f8dfd0ed2454417b8321215502ce01d8de9007e0134436803300b607ec0038e170072378c028c15908d500e6019886d000e385c43887ed007637a401f804d11d21404028805b00da380c01c8085818a381a01cc03b1bd2540c1848207040200e46fe8e011572383a028c04f1bee21b43f58875102200ec6f4804d00a2034c0678e031bb2037c06281090216381c16e8e190282122c1298dfc80db08241058084800f013c6fb886d0fd600ec6f480071bc603ac27980df1da9001e315803b1bd221c443c814d1c2a00cc436804f1bee03646f787ed0fb621d445d8811007e013407e806d02ae381c0988e1f026a016c1038201041237f47008e03036e1944757827f04da0a047078ddf039e001c059414d8a0e0fc209ac62f00a2034c0678e031bb22bc44fd823f039637f207ec03310e2013c6fb80d9285637ba06cc7ed007637a401f862f0c5a3f9c077889b0a0e1ef470e8e15010201fc6ef957f1bb1013e43a881d0066) (ReplayFast.packedGroup 6 0xbc021913b00be03bc0e787f510b204f4186806b040e0d24036c75727e6071a021c041033600bc16e82fb05ea34140358207008653f402f406ba05605dc74d405f9cda05dc7dc405380a6280202dc01126f101662288912808703bc186813d10fa073a020c02f02aa035c6b48041008e015402c8a010086044cacd80530e3253c202cc0d71ad22944b4480be80ab035c6b496ab2562568a029c5cf0f66014c3c6874880a71e345e44043808612741d2404d8e922f22023c0d702aa44bc08b801f05b24f1c05e40438e8e1ecc81b871729e10106a7e802f878e035c017804707c20f7c1ea9669030235840268041029e06cc0298309061604b49f28043003e03eca478adb017a5ca414585e9070225343cf8a0080a70f1c01780d7008e0f84b3483df03020f546b0804d0082053c0d9820900aa092c3ab814b06922144434861f129a3b94029879f2cda1e7c1dc4055878e00bc06b804707c259a41ef818107aa35840268041029e49ca029ca5125c62b6c46d404d84120f1c077813d061a073c3fa885906921d5c12586272be1011e73d8d330306396a021cea302fa3daa020cf2f02fa39b2017c0411e7e39fc0ca8e7b005e0f1c06b83e107be0f54b3481811ac20134021844f2049010e1e380d71cfe3cfc0178041032a39ec1f0966907be06041ea8d61009a10c403b80471f56050c068802d0eaa466c3e8826d04de010c7fe81c11e6101360a1820901a201140268ff512f6090442b883905510136107821b1ffa409413787552335011e79f83c71cfe065473d83df0302050c1f096690412010401780d7007e03ac02382e31fea242ca8190250fe6086c49184310089011e79f83c71cfe065473d83df03020f84b34820907aa2a846b040419e7e39fc0ca8e7b005e0f1c09b814f02b63eac0c0803f01d6010409187f3008e0f8432c9668808f0f1c0ae824b1be610d479884a9136101061e3815d0496053c7d580750a021414283902309623cc2017c105012e065473d83c702fa01346b0802f1f560c341ef8180805f041404b817d032a39ec0208047049601346b083c701ae0c240a7812d03664f9400f83e10a022b6cb9496690bd203444a6802f0f3e25f2023c04d1ac20f1c1848df3008e3eac4ef81d527ca253438c83df293e00443cf841b0301011e0268d61008e0c340c0404d87aa0f1a023c3df078d010604b81051caa041404b81951cf6025c1e383e107be0f54b348181054e3582017c1450c02041404b81951cf60f1c0be802f07c20f7c1ea81b1035e59a40c08d6104121d5c739830b2d8240947fe85a51d8d00ee10081b505be23848f3834480731e3c2e24033926e0472018c357199a0bfa014cdc9179d003e10b805e801b122422380e10afa02aa003c029001e385c023803b1bd200346f180eb0062001c709803f0c5e18b403587ef0f7e00cc03d95431bb100ce0078e17007637a40068de30fc613c43238e18805300ec6f4800d1bc603ac0078e17008e01ac3f780071c2618ac014849102f6385401995e31bb100a6316862f007637a40068de301d600c401f87bf0fc6003c70b80071c26111c5148dd909e201f470c8ddf090e575a007c029001e377c6ea89b08053003c6ef80391c2a00ec6f4800d1bc618b43158491095a3874284841d11061fdc474400f8c5a18bc01d8de9001a378c0758031007e003c6ec807d0f7e1fbc3ee87bd00723854026802911d2540c16a850108220c24136886b03be3804a398dfd00da081c0428e02805300ec6f4800d1bc603ac018803f001e00a46ec4039801e376401d8de9001a378c0758031000e384c01f862f0c5a0fcc01995470a0200e46ef807d245d00e602080071c260fcc0078dd92a5a387401995470a02576c70c956108de00e2020c00f1bb2001c70980331baa034406495611c06377c23e80c1296100e60068de3032e00ec6f4804d11d23ffc3f78605247637dcaac95ad1bdd00ce01d8de9001a378c0758031007e12442548ddf0053032403e8032801f001c7098f590046001caa18e12801b001c70984470c5e00340ac800f0052376424480e100723d640228dfd004e548cb2a823f26da072ca0d80b28053001c709800d02b2111c01d8de9009a01040148e03018a039c05a846b17e2085c02c8e071c3e38046fe8817103a10dc187880b0fea3854a048a0305ba140408b80e9024500a602080071c2600346ea80291c3e10dc70a85192bc900a6007800d02b2001c70984470c5e014c3f08029008a02cc10d88171bfa202c7254053801e001c709800d02b200c4223803b1bd200fc317862d103a02cc06d8ddf00fa00a43ef87c101d20452014c00d0082014c00780e51bee00a470a80db1bbe001c7098159088e3754aa582d5092e09b413982711c3a383c700861b122226dc02a850f27f61d8c19281be8083003c0068031000e384c223803b1bd200fc026862d0c56010443c87db102a016470180d10f9a22ec02d8e1f0166039406d8df71bbe00a4aa58e15092e106470e85010c36244202dc00f05d901660068159000e384c223803b1bd218ac06280e708d62fc410b80ec8083003c0068031000e384c01d8de9007e013431588c50f86033c0688df71c06189c1e589b71c3e1d1c331400f800e384c006815903f611ac701820b040a052470f400d800e384c01d8de9009a385c02380411bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x422c01f80e316b601dcaf8803680ef2d6c075813907c20f6ca5e803f07c60f2c86492a3021a1f9c40782bd2c1e565483993f71d6101661708b5b0eaa1d5c02c830f1fa60f2c7eb405f8dee1bc434e878f0f56094202ac02907b60f84184800b001e52f41f18577003e00bc1bd8379266e565466e960f17e6014c5ad80551d623f1c839908b032a091a02acbf30eaa016418780771fad00a61f1803f01c657c4515400f8b220152005c2b507c2451c00f83e107c60f6c00790bf00fa007c1f183db001e0f8485f800b0612017c8ab908b03c20af45c1803f005201ac8238cdb0f6a31146744029970600a4585838d0902373a02fc3e3007e038c15f82512b7222840ae9280801f002c00f8309007e0f841f183db053e003c02f807f058e2bd4431882f010a02040ee94732372014c35a8b5e8103038c04040858612038c909915701035b4c5f9407f861201fc909915726862e0a03fc30901c60204029821728e601fa040ccad195e1ed4658407f86122fcc848814f27ca078402293b71705003e005800f057a02da03bc2e107963f4c3ab867516b5003e00f802f061200fc1f083e307b611cc17c82fd00d601dc7e0820103c2003c3698fd6801f0b840a187550696214c42b87e310fe27847d294b31dd204ac7e9815d001e5a6c21894eb1cd101de170814301d60c3c02c8bcf0da64284106834b10a61f8c51c950513c216a40ca8ff904ce010c4fd957528f501663aa875721420f2c84d400b805e01fc005808100ee0b8402c8b348103007c184803f07c20f8c1ed805f01020214029947317e64cf401282bd2c1d021662c8c5716b61ed49488c5a81030d0c1fc8c5880ff007c01783e107c60f6c85f807f010229cc0b781952e2a322c7584081803e0f8c1ed83e1217e01dc5538a7280ef00fc1f083e307b601da03fc01f07c60f6c1f08e8714e501de8c286f700d649a4649406b87c20f8c66883cb1349016662c82bd0711007e15a83e300d60f6c1f0807725b215dc00f82bd00b101de1ed83e307c201ac15a801f00ee01f61f083e307b60af493496310dee461405b407b970a019c5c34077861201da00fc07b003e2fca03dc3091546455ca5e921300ef40b4711401f8612038c2c893e5267a009400f80fb154602f41bd90891e2209d459a95d10d0d017e1f0830907c60f6c17c805f17e501ae15a806a80eb001408e406b861a00bc18483e107c60f6c03a82e100d62fbca398bf280eb0c2401f83e307b601d42bb87d325b200d45af8b5d0f724a445ad407587c20f8c1ed8077075e1a1c03a8b3080ef0f841f183db166a0ed45a68b8900eb24c48c2402f805e01ae0a78069807e49fa017c02f0239017e1f083e300e900be1ed83e307c201a402f8309005e01ac03ac2b508e501ae1ed83e31ef2337401f83e101c657c47c58757228e01ac1a08379057a1b0a035c005179e181c7c7402f87b60f8c1f0806900be0c24035914707c20f6c01794bd00db0ad4551402f87b61b0c1559157242600ba035c211007e0f841f183db14ce0c0c909939f0d061502034cf771f020c34793405f9e26017c7b4830f1e51017e186830b1e45010e604804280b3136408e405586f60b6499e40539562276a020c1851cf500fe0d784cd009500ee26385b2805f388c810902d071e2d82016c5590cf61dc2005c3e1228d000e37687830efe1e046f9869900a500060009545096e5052000c0411cfe00b401794fd1f5600fc00080d71ad2000c7fe800b200e03440ff805507b20f548069013027a0c3c121803b1fea017c136805927c5017e41d82a5086220dc290885504360d243aa902480ab0104017800100063ff4005900701ae05546b4805529fa3eac80c831104de017c011801f011a045c198806927c60a54a2e86c90c3e189cae390230a5a0cca034c0691665017e020800b200e00bc00080031ffa4064a7e8fab062207fc73f80d101ae35a4b9480598922189c254806b203d002e017800101ae05546b49455003e5ca405e84b900f1000e06b815529fa000c1f083db050202f4010801f155606e408b400381ae05546b494fd1f5639fc016900701a2180401f861f0c4e151c811901f204a04fc2828c9e8003010401794fd1f5639fc7f6819b00be0b7417d82f51fea40340368001000634f4120800b20320a3c96a400385024942000c06d008200bc0cd805f05ea403417d8ff5040e53f47d580db09520004184830d20320a3c05e802103f252e49a340019f5612b481184a9203a142406d84911cfe3fb4067813b0006000480f843702b20164812406d808200bc0cd805f05ea403417d8ff505ba3fb4a7e8fab02763ff4187806d095a12a4811901d0a120494a8b87f4800739fc7f680cf1f56124400184a92039017e0178f9500bd01b66f989b080d7000c80e405faaf200bc02093f320463fb480f86090c5200d2023c6030069010602f80471b860a34020405f808e370c02f8040808f00bc02396892e51011e02083d5008e017e25785b8808f37740c18e1a808742746048fd5061e432a020c02f00823b0c0bb905129e201040178ec302ee41440c190dd05f6011c02a83e10746327441f8b1e80830104017819b0086592c6824043808200bc021913b00be03bc0cd833d061a04f40e787f510b201ac03683490402082469e825b01322ad2036c041005e010c036406b8082) (ReplayFast.packedGroup 6 0x1dc431a925e8037006c1be4023abde56dc70580dd045e1e0c062837d2ce20dfc15783bf07b21bc437b82d925b2397499e85ab005602a404480232c6a086c2e4828723ba0ccc86d90eb01862d6a011ce0b005608bc062837f25b20df41df80dd0152008c37880a5014618e2052c10313d2113c290402babde08bc062837f0dee56dc16c933d0b561bc437e94571c160294261802b0812117431c864b096e30d2062ce0b018a322c263934c818b382c06e822f2a7603146458055077e451c08189e9035e08f2062d5b702b60f6410c933106c5030e7cd82e121b102b62a584fd06d5025628f8b8280bf0474028c01f0016024c06180cf012a01441ee83d30126017c15e82bf0582007c00586d32b063e446428e3917ca1e7c3aa8bdc812b0b0415e932f2cb6457c23080ad00be024c04a95f9001603142c4884d13fa131c15140c58016024c00f80c38c36021a056c77f060d02560ac968c80a3024c02f82bd057e002c02881988127017c15e82bf0582007c0058095010e131c26696090da2076c04984f7015a044406182bf0016007c04a808700be076c15e84c72c121b4404980ad0e321b4c17d863a8127002c0cc83c707ba22dc0b080f901260992061c3e9033622dc52140ad815a002c00f8095010e12f436886d3098e04642c08025257a49e2056c00b003e0254043805f098e0af4b0494ed0232066c07a80f707a6162c3508381064d025602f801f001618a430189e880bf017c005801f018a033c065405f818608ec06380c3073a02b4005801f018a033c02f85bd096e05bc1518b1080bf031c01a80c30f160e741e980ad0016007c06280cf056a0af414f80950522017c9cf82bd15a2590a02fc0c10e1e1574559874300be4f1204ac16f0129031e061839d07a602b4005801f018a033c15e829f098e16ec063965b012b2ffc04a40c3815a002c15e80c325b247142dd965b19f9030e3be82b5057a030c06889910afe1b44a5892d901910346b8a92d902dd030e056800b057a5a2c47840ad8016007c06282bd018603449f9913b015a034c70680d90a2a1e3c74589dc81b3002c00f80c501a24fcc05680d301860ad415e839d01b2037a04acbcb17122e6c04a8b2e81c32e5c03d82cd178d037e08c811b0b8603dc8b58cb481b31df423f817e81a7002c00f80c5019e03449f980ad04a10346005801f018a033c9cf80cb81960942067c28523c5032e00583848187002ca9c80ad01861df491140c3801654e4056801f13d259cc00595390da203cc06183e92bc2275413240c38016007c06286d1015a0f4c06594b1018611fc2bf96330462177c2e340cb86ee01b2064ca1500d9031e1ce962e818b005c04340c38c0605cca5840c1807a182a05ec01f07d902d62628bde8167163c64a84c70161029e1af80a6816316cc08e40a786c2076a051c4470819027e3d98b5a812f16743b9408f97ba48445e340858c3e001202dc0c30d7a023a00cc69906b6016c0428737003102161ad801f00b60fbc02a849d056e09b41e7968f0aed016e1ad871904da0e6402d92610ee2007c15b83cf07da0b3cb5d405b80b60e641c182b704da19ac04b80850cd6027c5ba4085873219ac136805b012e007c1ad82b7079e0fb424e8067010a088c5c3408587060e64335826d00b6025c00f835b056e0f3c1f6849d00ce0ecc11180b1014619ac4fb86b50cbe029c94b80851b762c142eb8866814f1ad445f88c110be241c5828d431611028e02d806704da0a6c04bc35b0e321a6439b82c9012e142c19b409f8cbe027c45f929717b1027e42f8b051711027603b80a718b9026684f90b704e23c7200cc2c900324dc204bc7370b31023600f8420810b197c335951e80530a1c2f38192803f0edc014893f003d02063c0853080ff0594320407d8b6210aa03bc8dd117901b645b975680d71bc417840698ba605e2030cd7112b5017e37e837480b31884323405587ce002c1f44053829639ca025c5ad0a55010e3bb8316805f24a4557402985820afc02a8059151e007e16082bf00be015402c8053003e244492f401f803e0af40058028803f017c0178153003e012a017c06b0d7a018402a800b005e01a41e982c1057e585c02c82b500ce01b4418804280db1a6415a95ce8087064c021811d1b622cca035c06900c20f4c16082bf00be002cb0b805500b2014c15a80670bfa01ac65995471142455c036402f80d201841e982c1057e017c005961700aa016402982b5138600bc8ab8153096e270c03381a300db047401a83191f222a5c2d78c091f8901ae1e3811c80d301841e9800b05820afc02a805900a61a6415e8d87265e33dc55795d50d9e332c893865d03420472030c05f057e01540ac800e80bf0154515405980c228aa02ac36107ba014c15f80670016076c23584ed0b960242029c2bf05821cd42d69258807f23c408e402983320472005c02907c2451c005803f07b6094403a91e2801700fc1f080e307c6002c6b485848017002c01f83e101c60f8c1ed939f00aa014c93486f71ad2461202ac3e300d60554017c02f0095014e13d8d232aaa3492017c3d70ee2007e224925e801f02d423587708017002c0aa806880170f841ed800b297a0c24036800b07c20f6c1f1803f005e007c2bb802900aa017c1be800f00a6085c15e81ba801f0f6c1f08309001e0f8c5f980591f8e)) (q (ReplayFast.packedGroup 6 0x14d42118059010d022604680890a3a178c03884dd02ce0164043829681130224046c5e300b24662044c4bd0bc6137403f85350a9e10a402c8cb280e3153c2f184dd0522022439d92cb2646350421495191e0a01c2044c5e30522153c26e8089092601fc29a808d097a10a2046c46918e50226044855308d2023402c92a4811b2adc0ed95ef044248c2044c553011202341e783d3097a124c35f81db00de4b9402c92a50d42362c55b408d88d2189c1f640898e7e154c2a883d107ba022455984bd09262bac5f481da8113592c1ef83d1023a02242a892cd092658f4a1183a321550226372870e810f133426792a50d361a842f1963722461374042855303b6022404386f71382571c29a40898d361a840438ab70a8e3cd2043c6d317e2085c32b86f7038502162f19637224613746e095c70a5901fe2c895190a4d01c62f58c2480cf029404c405b8cce456c33b84e4804b00240c7811d00f616549888025236e5a2a012c05b2622451c3c583a700ce18049cf800525b201fc012805b08de4b6414891e5081a4d349cf877d08c65bac51980e5289e11949cd40258c020014148846f2c8600945688119018201c4226855d223e134203fc46f15d901ee02c931080b74b6402d939f05b601fc03d82e71b4e12845b0407f9b4e01ec1738067000a4c8c6c18b83169a18ac00487230612019c1a182c308b62dec96888ec80f70b9c004806700f60c240cf93110b7e001499192e316a60254749838705dd01ee173800900ce1c54988931725ba01ec00293231696116c5b3871f16dd01ee25080172731016e5cd8da700b646dc66a939f00ce27a42b48009023a363c44a8cd3176e2d7c26b92a3058a041c03f922c80b74b645c4404985d62e32004c06700b64e7c96c8085009247143c78bcf0dd6047400285cf02de00245e38b5b170a2f741c3926b202a17445d2400982de173c5ad879729b640541c380091a8d012608e808500b64b64033939f0f0a173c988858f0b7e2f3c024807b044e2f1c1c18b5b058a0db443287fd0f8e218443b8bb30e1a041c26b819c810b20a402dc05b0f0a4b6403d405b80b6047430a86a900ce026c988939f17662d6c162858f0716089c1b2810728e21c3494785cf038a16ec8df96eb000a112c148840c80b7451c024c3a703dd011e639864e808b1544293403b813600ea01cc783256e036c46a805a80631c643c78045011a0b2c01891850bb60942018c039059601240398031008e50ac159404980920554044404980721c643c78045010a1e0c04385db0a4e03fc0ed805507de01240888254810f1c643c78045011a0942023c2cb018500e6043804501261c643c78085059600e48c980550ff652d41ac83c909da567c0058046807302dc04380450e321e3c04282cb018600e41ac83d909da02a201cc0b7010e011438c808514ce5a3c01c809081874d3401840b7810e01140498085059613342ed852714ce0bfc0058521035e086cacf942b06fd024e2fc84bd0bfd011604382cb077e4e949ea853326ca01543fd94b50dea1a841ac85db008a12ec83882390bed011e29385c7008d021e043873b2749021e0468087099e0e841284087859602dc1bf808706ae00c4b158a66810f024c16580b706fe137c95c808d010a076c02284410a5a57d4043811c816f024c38c82f305961a7404980c32c36031407283d9016e0112062c69d0126030cb0d80c700de0312063c69d0f0608bc55782cb06ee13b41f780c708f60c12063c2f7007d0316165809300620112061c0930186076cafa83ea8187024c03783e50366176c02a40b78d3a0bfc10d86d4814b3364784826f1e1d024e04283590aee05541f7809302390236052835d14ce055404640a586b60292054c5c70121029605280e501190296042834f0ee102161658085224a0b2c042918502be0c1410c8366810b05640428367059651940184085a8ca0232034c085262201a42b48b5b014a05bc2e78085170a16fc00b861117662e5c26b8107219e3d043cc8c36810b2d6c0428068814b4b64042cbdb072a1e5c2b484bd011e021405286e105ca1e6cadb9103170902965ed83950b4612f45d28085014a23d49c584c7172d029645789010b824fd42758b8502c644b2042cba517b62cac35389d9176501a65ad8797006a183400282510b2e15a43c292d902de173c03d8df5058a01a41c39015074e03843cd84b71766272c5d2402b82b600aa036c0a70ee100ee01d87570ea63ada01dceb30eaa3b4201bc79f006d00ae01583df07b2002c259921d2bea013c07284cd059e02143c9916923c6020c01d885c8083187cafa402b80820f7ca5980d72b5a00ac0d98351095501060208ae507be131c0ed93e70432134a020c3df07b2002c05294d700da12cc1be80b7009e0102052c3df228d02260ed95f480db0f7cb9d85d50da900ae1ec800b00da08d40528363011200ac14940a580de10ba036cad1116e002c1ec80a519c64d3406b90ab052607d48d187331b1a01b2052c3d903622b44005804f0baa0294149821303ea468c8b4836308825afa052c16f2b5a022c890810102d502261b180d7093a06ca015c00b07b252f40f881f5046a47ac14c95ad01ae107c02240239eea3dac1388ee28037382c11795ef0046006c06e8c8b00560154205801c8057382c11795ef0046006c06e953b07b2) (q (ReplayFast.packedGroup 6 0xa2027c0010efe169c03d8067075a484c38484d50eea2dc4586804f058e0a24b428b2b11f635ba033c07b0b4e00043bf870916e20b1c05d8067161a0a245954067878a2c32000c001058e2dc2024c02504a10006000870909aa2f7439383a500922b141c785b5228101265ee83a51a9a0472000c7b31dba1ee44f480490bce033c000404980ce1ee44f4819f0a761c84024838d163a0af400040678f663b72024c70909aa1dd402485cd0bda1a1460285fb1a3a484c1d69141098e16c467d40498e12478c1d684c7228216c42cd8cfa8053000401284c716022f6c5df8049097a2e9c1df85332426179c0148bd71b7e2f22024c0252e4e0dca000c025098e2c04b93811d016201241df8533242629442f384fb0eb6000404281f910ba1512024c025098e02c408e9727160231bc02486a5097a02640338bb316ce2dec381838f11b21e245d688f50bce44cc9718b051619019e63980250922131cb938049160231bc058811d011a013c20980670bce13ec0b78681203a36fc2e74067804a1abc395862b08aa135438486a501620474b93877525c6478c58683ad1d06294c5c28b6126be4bec2128291117e2d34468967d0a95013e04a8b6e809b2cac3d98b2e808b2d7c1c98b2e8077009449b8045097a0144039804d18e6498c26386d50122023c04186ab009e1ec438187b308b22edc5cd8bd909ae1a9431591d3171200ec29b807d015a2d7a01dc025008a12f449b804d0122023c3d9805118e62f6431580730daa1aac02787b108b2498c0418703098e2e6c35291d3171200cc02c806703b62edc26784cd14ae18a4064826300fe1bacb048b2f2a2200ea064c74306021394a4094f11ef501162a889250e2235ac02240738066264c33b86790a420e14314836700cf06bc2a98628809b0094033804d174d01ae03892a52c6e2adc09084cf0aa6144a033c03300d601c43a180592c6e019c313812080d70134027cb0101a10136580804f02de1244019806b008a0132025c0250a7d011601985510e6a01149c181af036200ac954882700961dc4222812d0ce64c1a035c06b0aa215e2035c04f02de00cc026c04d00b2408a026c025140201343d985ce80cf00cc71886292bca1862027c04f00a231ca027c4bf00cd00061de823500a247b483b81f5298a01cc1f6804f0001019e01289af092200cc035874305a20c041dd812f024e1d6c041825902520324028812f2b6e4f8c033962303e6567c26391fb009e189cb28910504923b4a035c03300d6032c056802527c600cc03389930105019e012800b00ce0f5416b801b09b1032e0198527015a4fcc064c0590c3101ae0fc81f7004258ccb06875b00de0f541cc839b13f2457c5884069804a59aa001c8b7000500ce2f585e90bc600cc03589930196009427d85cd01061ec40648ba508b201a2064c5a3010a014442e87030f662ea406b816f1402032480382731ded035e22c85a30eb6035c59794c701a623f45af850307320e5c00340d7ab6e0c4a069c45926d223f447a94cd0a05032e4c980330bd617a406580d1974a1ecc5d440cb804a00cc2f185eb13261ec40358083075a173422c80690f6603241dd80ad05ca2dd45af839505861a145db40c98b4628045c4838f0452453c1b5406997ba01a405685cf170a0e3c57040ad873200c2035c61f00d50006ad6800080d700cc2f585e90bc617344c984c7015a12fc1268dcb08aa1a943d8806b17ba28045c4870308e101ae3d983a51b6a2e12019c0250bd213ec4c98051019200cc065861f015a133c069878320ee08d41de80d10f2a15d41f6838102ae01aa069c025206d034683b941500ed032e01285eb17bd00ce1d68032815b025c9124033804a03242638051132617ac2f484fb0bc6187c01980ad17be28141f583ed1d020e64855907725ca0002064c025132617ac06480ad16e6020c1da8bde819300942f18bc9004a17ac2f485cd174e00cc5ef86b30e3a1e8448288b113162ed2063c0251791031634b8b9a806700940198bda815b009430f85eb17be00cc5ed871d0bc6173402880c516ba13e41a6804d170e0fb4912818b1cf20eb40568b46818b00945ed871d012e009402883ed244a0eec5a38e53170d025e1a9835103b500ce01285e9174e17ac5ef85e317922ed44c588b310ee22d444780330e6a15443a384590d6613ec2e685010c024de430f8b5d0e1a041c04b86430872126420780c509363ad2062cdfb1ea60ea4b5740c38d7e0ce49cb40c18d7e0d3c03c86d4816f0094ad540a58bde501a03dc0b700f61ee45b8811d161e02dc05286bb0f722c1443188c300a231cc36a937b17a902de15b80a481530a7c142926d24262f52052c0a906ca01ec13683cf014a12dc00f87b50c0209b43c2806524be278c24392d51b522172052c01f014a01ec324836504da0f3c3da860100ca497caa481c5088e1af426880e5017a0cf44cb8b5e815318043c28250814b1e14300801904a101eeb9386010f0a585c128402580f6009204dc2c52de102665bc827716c902465e4874b17bd0236266842c801300245ed4089ae3601c203fc39b00fd021697b800080ff149c005801a80e3023403885e300fe0164042408780e2178c4d792d9010e466419d82af07aa03fa043c0710bc6149c02c816700e24cf404240718bc6137403880890e7e023403f816702d2) (ReplayFast.packedGroup 6 0x33c08e8055012a03ac0b880c70f0201841e787372bca0d5426a872728d619a439b80c9011e18ac746836f00f9018601683ad0142026400780a90aa2033c08e8055012a03ac0b880c7009e089c1e080bb09ce022c4318001104a179425a829100ce1c44868911b038a05b433e863e80ab00b41de80c9025e003c2a8805500c2006403e40618176033c05484d50142026416e870d0086023c388865b25421ccc21f4055805a0ef4064812f0176003c2a880cf0152135405080990eba1d8c3b480612b7601f438680430d06023a016c01f005a0b3c007844d0ea2286c1f6402d890a003a00ec1dd251201a2007c00f0e6a4b9c00e80a101320d5405d83b50057222c064400f81420264016835501760d6c03e82c3001e00d406780a3011e1c943158777005500b6b0b801d075a015403c807d019e028404c800f006a028c04787250c561ddc05d82c30057047438d80a8801f033c00e83ad0142026401587710682015403c807d005a0fb410f92e7001e1cdc05d83b1076a0254064823507021584a76816080f3007405080990e260e6405d83b1012900b63b8865f068200741d680a10132028c04787250c561ddc01680bb025e35aca07809501521c040ee82c50fa900b60d781b100161dc41a0801d075a028404c83b1076a025406482350702434c016891280570074051808f06aa0d6c1af836100fa03d405d80cf014202643bb852709561734000850d01510076051808f014202643bb801d0ee21d141ad80bb00fa0b0c08e802b00f2033c040811d0b9a175c00b803480f3007439a8478803b19ec00e85790175007605080990146023c3568309003a1dc4ae4865f0e82033c03c86d912122414461885f2b864a5c03480a500fa036408e84e70d16013a052c01d0e82033c05080990eee0b0c051808f2b9201e4040c0db0db101e606780a10132175c05a80f1006a0164890401d8612028404c80a3011e1ab4392862b067a0d6c1b0801d00fa0b0c065865f0ebe1d949b580c900f2029448489071186191420780a90102362406340a586c2028404c80a3011e1ab439287a10b9a1a640538cb901ae02946c9407980f2197c05080990146023c35680cf01722c242aa80f08173028404c86ad12122414461885f234a570c00081dd017217cc06840cb8e221dac39a80cb019d036e4838427015103461c8804f28ee0252065c01d0146023c050809900da00d426584c10bae019c00086d91122441a051c7330cd211e2050c06f2e4e0adc0734021804200a200bc0e90c51000600b80cb00022ea43da80350f662e9433a80a0802f032c3ba800117521ed401a87b3174a02cc4c984c717162e7c24e83852c2e034431e8b650e5e2d443858017174258dc051925e802f15a42ee84db259e17fc4598e2f11bd000606d8035002e0f0c00040db81961ee415b8ba4800300045b283bf056e09dc5bc40018d760002069c3c50d920002068c0cb0f6603445d2888b1671034606587b300322e92037c06f2749030e39b83550e320e8c53087130ab2195205fc22b018502c603f80071d19022e1d8943d236501d6388925f0cea4964224876d099e007202dc2bd097a08ac35f8ae304664e5c267805b2e4900f601e825680430a1400b4001802e1eac03a87310e7600d463780e70f722ecc0008b84802f005c15a801712064b849098a5115d6036c05f861f004208dcaad946c802f005c39e9268802f03448f185e7002e2b6c9098a5101164a441f6934f25aa02c2068c61f23c502c606880b10239034659e8b4301922cfc59c8b451b7e168c20a408b8d765534948808b01ce022c8f185e701a2173435d954d2522484c56d8a5101a62cd459e8b43167e2ce45998b4509b60b1c3818dbf27421d3c3c38861057a19ba069d2130d7655348ab91e30bce005c528925101621052045d26900df0efc8f18075082a022c37b8a5100de034c39e87390bce005c3ad81f90163014426380df10b9022e037873100ea2944058873901922d0c59c8b451b9a5ae4299406f80ea294439c86f70d9208d4b3391f50bce03cc04592e5240601bc3ad8d9e81e701d48fa85e70eb608d43648739053901d61df91e30e6202b403a40b181621cec37b83bf266e2c92069c0f325ee0e02058c7390dee0efc06986c9046a599c05892e314a2179cb0680f91b3e25d207cc06f05625aca058c6f701a64bf4058873101f24b8a069c0b1006a1cec06984c7171d034e058803501621cec29980ad0b9a17d42f38b55019e2cf45dc859f01a503e601e8da081631cc405686010a660014058873b0f722bea058c6010e621cec0568533000a02c207bc6bf0456249c93740f58056047202bd5ed04d60ae436a844f00ad03ce11a933280e3133c26684e500e200ec08e409196ea02ec3d98b70804b009404840b5804a02d2078c0252555020e012808281df009426c40ed804a0c62075c0251cf103a6012818681cf00941b940e5804a13a2071c0252041038601285b281bf009450240dd804a36a206cc0252429035e012923681a300946a440cf804a2efa065c025174d03260128b46817700945b940b1804a2bf2054c025176902660128bde812b00945c3408f804a2f5a03fc025075501f60128b5c80e700942e54067804a2e62027c02516590006000804f179d00060008b7100ce00a415e8b2b071a02a2033cb0d056a)))) (q (q (ReplayFast.packedGroup 6 0xe5447e801d11122cbc19a84768013131c00184bd0002003c93180830022017c639800901322f745cd8bd90e0618ac01440098006498c25e805f25aa13340078011098e020c00086010766005400b80250c3e189429080f5023a03840fd802b07aa00243d9811f070e01f2004c00900262e5a015d0b521de074487b90f51e36432c4b8896d0bc203340294017899a12f438c86390c76047402c81d70a42005c0198e290bfd00560019263097a017c96a84cf098e003c04186270c42009438c936d0bb618ec08e80af07de0bec02380e11b2e31741388014804b017c639800f0006498c041801104521dec26384bd0002009406280230f6632ec22a86a51a062f52012c00300be133c266800f0022498c04184bd0012012c03e80250e3a139496188ea8023004404a4029a31a0472010c11d003b00ac007c2b70041000e001805f0cea00a2001c11d001e19d401680230e1600740088003009a0e34015402d80be007433a811d0cf219dc2908719001e0044001804d044e0e3426381db018a0d6401585b707da11d436d948480571a9c26384bd018a00042db87f923f9007603786750006003c02f84c7099a133c06284bf010600ac00e84e52c4100ae01c84cf099a06bc312811d122616dc42e83d500620b4c857401d80de19d425f80830d9a131c0018783099e02ac01c805f070a02b400e83ed023a3c0c04e401d815a0e1436684c700061e0c26780ab075a0074293811d27e601da00ec00f0cea01bc05680230e160e1425e8001097e020c35b84c7018a1a9436680030f06133c05585cd005a0074015402d815a1b3426380030f06133c055806f0cea017c1f780711e06024c690803e80570eb4172838306e20f443c4811d11ea341448087a10835000e02f8003056e585c34c849d014e02f41f7839b079e1afc07b85b90f4d000e02f80030f060e6c13096350d9a00ba001c003035e06c4289400383b2017c25e8001001e00ac1c1811d005a1afc26384cf0be201642b880e501a6372c04883ad0022008c35285b708aa4e2c163870b000623f447d88f501ee22244209133038a11dca089358805b04740ec805f097a000400780210022020c1c280230e16131c06285b71d0646340428e0504e63782009c6a50b6e3a0c009870316b500ae0ec800f00be0fac1f7805b00520cf41d6801101060f3c1a98057038a265c011c09f16bd003e0038023001e02841cf94930095003e02f84bd0142026400380090e3a01f40158095001e020c0128e530239009605080990b9a03c4012805900d500ae03e80230142026400380090cbe1e0cadb822f097e09840488083076a194c04786b9124d008e011800f0191008e02780a10132001c004871d00be09b435a8225001a01f4056809501c604740758023108e2424482885f2d9a028404c84c700ce28fc25e80008047028404c84bd01e20224012401d8b6e0472008c69f1711003e00380a1009212fc93184cd099e012c33c85210ae10036006800700120b740508049023a03bc0078011012e0fba008c0f5035e06c428995ef023d003e05080070092002416e809900fe0eec00783df035e06c402085132bde00dc86d400f877602840038049012e0fb2006c04f0192001c05080bb0096017c056807d0142001c0248099044a00243bb8c73011e18ac0f6884f097a131c00084e100cd001e007804f008600b41d680a10132585c05d87291116032435a8225001a1e844848007003a469a006c0a1006a02642eb85d901ae033c0009123096e01ca003c00f00aa0b7400380ef0239001e461882f001e013c01680551116032411280a101321ad4b0b80bb0d32007c00882dd00860eb43bb80070cea31cc92f8065011e01a4945800d2986115c13c80011d3a12541229248801f003cb0b801f089a4a0c015855700461afc8eb80c08047010c0078023006a00b41d69617017601540508099015215b4063844d079e4784a6a82608047010c01a802d075a585c05d80550142026400780a90ada031c00f9283089a004416e84b708be45bc06483cf023a4fcc117917d016e0984083917f01aa08b4011402b803e4a0c04786992c2e00440218035005a0284067802b00ce12dc05f80ec8057028404c83ad0bae1b6448288b11212223c2c99107018e000423291e11539004602a8043006a00b400780a10132004406787270bae01841cd811d012a394c015406185ba00d403083bd00fd01860508099019e175c39383ad01921ad43d0811d120e21dc4f380a880ab01f444580190191010e007855b0ab20154031804300c201f41d18e2080c300b402183c101760ef404a82c7001e01542a880cf075a0474054870d012a08ac26a80a101321c9c1c382e90136031c48287810d12000436584650d45010e00785590ab60154031804306aa563c02a8043018601f409780950192003c2a880cf0152135405080990e4e00b41d683831d1a23ac31580f1011e12d42b94043801e15642ad80552bde010c297807c8087003c2ac8055014200b41e7839b0ab6018caf783ef06be02ec04c80c90d6a154406780a909aa1c34021808f00c205b40784061801e154406780a909aa028404c8727005a0eb42004055801e154406780a909aa028404c8727005a0eb402a8095023a03ac03080c9079e01e44e280b100f901e6007802d075a028404c80a90aa2) (ReplayFast.packedGroup 3 0x262000c003001e12f493180010012585c4c9806d0166131c247801f093a0e1492f8075250602342ad85590c360b3c02e92d5081a1d846299523079e13240138791022e23cc08e4009823a000c93184bd0002003c04186b70012002c056807d001a0144acf8c73275e03b4043803a801b0e6c02f800c80170024056800f00461c2c00887b300160e0c1cd80211655002e02f800b001202b4007802300221ecc0019263010612f4000959f18e60fbc9d78bd500e202444e78bbc80170024056800f00461c2c005861f023a0e5400e804d0736006a008c00f0132131c5cd86a5097a000422a8bdd0e06002408e85b72626)) (q (ReplayFast.packedGroup 2 0x1c5af82c3165e01145db80dd25de23ec420811d08a60e549f7400f800e00d4001804900f6003a008c0070016012400c800f91162d22006c0030f722e1403d8b4480170adc037803500061ee45c2807b168a4b8c01e811c8007000c000800680131e0cadb839b09fd001e3cb803500921ed400340038142) (q (ReplayFast.packedGroup 1 0x1bc971800c800f0adc001c00700be01240088b7500264a0c5ec800f1712296411780090736278c5a481e100062d7c08e83950b422eda009c0490006) (ReplayFast.packedGroup 0 0x4001800b2c2e0122001c003002200d4003811d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33722 : (runProg 6 (evenMask 217) (s33722,get4 s33722 0) p33722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h96 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u114 Z2780 114) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33722 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7333,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z4393,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z5087,Z1712,Z1712⟩,⟨Z2454,Z6409,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z186 1),Z3649,Z7542,(R u1 Z186 1)⟩,⟨Z1161,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1161,Z1161⟩,⟨(R u104 Z1954 104),(R Z5274 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2710 120),Z6776,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,Z7844,(R u65 Z431 65)⟩,⟨Z1337,(R Z4878 u78 78),Z1337,Z1337⟩,⟨Z2189,Z5453,Z2189,Z2189⟩,⟨Z2946,Z6942,Z2946,Z2946⟩⟩,⟨⟨Z659,Z4124,Z659,Z659⟩,⟨Z1499,(R (R Z4972 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2334,(R Z5714 u106 106),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7128,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7389,(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z4510,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,Z5147,Z1799,Z1799⟩,⟨(R u104 Z2491 104),Z6581,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z251,Z3721,Z7603,Z251⟩,⟨Z1183,(R Z4768 u78 78),Z1183,Z1183⟩,⟨(R u104 Z2005 104),Z5319,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2751 117),Z6813,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3990 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1376,(R (R Z4909 u15 15) u79 79),Z1376,Z1376⟩,⟨Z2228,Z5489,Z2228,Z2228⟩,⟨(R u57 Z3002 57),Z7038,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z677,Z4182,Z677,Z677⟩,⟨Z1533,(R (R Z5004 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2357,(R Z5766 u106 106),Z2357,Z2357⟩,⟨Z3237,Z7175,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3566,Z7439,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z4585 u106 106),Z1088,Z1088⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5176,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z6726,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩⟩,⟨⟨Z330,Z3787,Z7689,Z330⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4806 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5364,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u117 Z2843 117),Z6851,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4052 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1397,(R (R Z4930 u15 15) u79 79),Z1397,Z1397⟩,⟨Z2253,Z5552,Z2253,Z2253⟩,⟨(R u121 Z3040 121),Z7065,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4250,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1584 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2395 u106 106),Z5822,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3321,Z7218,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,Z7479,(R u68 Z162 68)⟩,⟨Z1119,Z4706,Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z5215,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2689 u50 50) u56 56),Z6748,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3839,Z7744,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1300,(R (R Z4849 u78 78) u106 106),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z5396,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6896,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,(R (R Z4085 u15 15) u79 79),Z595,Z595⟩,⟨(R u96 Z1439 96),(R (R Z4952 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2291 u106 106),(R Z5665 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3088,Z7090,Z3088,Z3088⟩⟩,⟨⟨Z935,Z4334,Z935,Z935⟩,⟨(R u96 Z1646 96),Z5057,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2418,Z6085,Z2418,Z2418⟩,⟨Z3388,Z7295,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,Z7343,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4416,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u114 Z1744 114),Z5094,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2461,Z6497,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z7578,(R u65 Z208 65)⟩,⟨Z1166,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1166,Z1166⟩,⟨(R u104 Z1963 104),Z5283,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2725 53),Z6782,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z461,Z3884,Z461,Z461⟩,⟨Z1341,(R Z4884 u78 78),Z1341,Z1341⟩,⟨Z2207,Z5463,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z6968,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,Z4133,Z663,Z663⟩,⟨Z1507,(R (R Z4978 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2345,Z5718,Z2345,Z2345⟩,⟨Z3183,Z7134,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7400,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z4549,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,(R Z5152 u106 106),Z1814,Z1814⟩,⟨(R Z2503 u128 128),Z6673,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3727,Z7639,(R Z276 u78 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4783 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u104 Z2010 104),Z5329,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2763 53),Z6820,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z529,(R (R Z4009 u78 78) u106 106),Z529,Z529⟩,⟨Z1381,(R (R Z4914 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2235,Z5506,Z2235,Z2235⟩,⟨(R u57 Z3012 57),Z7044,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4187,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1544,(R (R Z5011 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2361,(R Z5773 u106 106),Z2361,Z2361⟩,⟨(R Z3258 u128 128),Z7183,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3572,Z7448,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z4593,Z1098,Z1098⟩,⟨(R u68 Z1859 68),Z5190,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6734,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3797,Z7700,(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R Z4815 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2071 104),Z5372,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2847 117),Z6865,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4058 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R (R Z4936 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2264,Z5564,Z2264,Z2264⟩,⟨(R u64 Z3058 64),Z7071,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z885,(R Z4273 u106 106),Z885,Z885⟩,⟨Z1592,(R (R Z5034 u15 15) u79 79),Z1592,Z1592⟩,⟨(R (R Z2399 u78 78) u106 106),Z5845,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3341,Z7243,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3606,Z7484,(R u68 Z166 68)⟩,⟨(R Z1127 u118 118),Z4728,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1914 117),Z5227,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u114 Z2694 114),Z6755,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z387,Z3860,Z7761,Z387⟩,⟨Z1311,(R Z4857 u78 78),Z1311,Z1311⟩,⟨Z2138,Z5410,Z2138,Z2138⟩,⟨(R u57 Z2929 57),Z6908,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z645,(R (R Z4101 u15 15) u79 79),Z645,Z645⟩,⟨Z1470,(R (R Z4957 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2295,Z5673,Z2295,Z2295⟩,⟨Z3098,Z7098,Z3098,Z3098⟩⟩,⟨⟨Z943,Z4358,Z943,Z943⟩,⟨(R (R u96 Z1655 96) u128 128),Z5065,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2432,Z6193,Z2432,Z2432⟩,⟨Z3418,Z7299,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7357,(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4476 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1770,Z5108,Z1770,Z1770⟩,⟨(R u64 Z2470 64),Z6536,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3686,Z7588,(R u65 Z218 65)⟩,⟨Z1175,(R Z4753 u78 78),Z1175,Z1175⟩,⟨Z1977,Z5296,Z1977,Z1977⟩,⟨(R u53 Z2731 53),Z6788,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z469,Z3902,Z469,Z469⟩,⟨Z1358,(R Z4897 u78 78),Z1358,Z1358⟩,⟨Z2219,(R Z5471 u106 106),Z2219,Z2219⟩,⟨(R u121 (R u114 Z2974 114) 121),Z6982,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z667,(R Z4149 u106 106),Z667,Z667⟩,⟨Z1517,(R (R Z4994 u15 15) u79 79),Z1517,Z1517⟩,⟨Z2349,Z5730,Z2349,Z2349⟩,⟨(R Z3207 u128 128),Z7148,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3542,Z7414,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4559 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z5158,Z1818,Z1818⟩,⟨(R u114 Z2600 114),Z6692,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z281,Z3735,Z7649,Z281⟩,⟨(R u96 Z1213 96),(R Z4791 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2021,Z5339,Z2021,Z2021⟩,⟨(R u53 Z2819 53),Z6830,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z543,(R Z4024 u78 78),Z543,Z543⟩,⟨Z1388,(R (R Z4921 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2239,Z5529,Z2239,Z2239⟩,⟨(R u121 Z3026 121),Z7053,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4198,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1566,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1566,Z1566⟩,⟨Z2365,(R Z5788 u106 106),Z2365,Z2365⟩,⟨Z3263,Z7191,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,Z7457,(R u4 Z153 4)⟩,⟨Z1104,Z4621,Z1104,Z1104⟩,⟨(R u68 Z1864 68),Z5194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,Z6738,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z346 4),Z3803,Z7708,(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R Z4825 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2078 104),(R Z5379 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6876,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4064 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1425 96),(R (R Z4941 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2274,Z5571,Z2274,Z2274⟩,⟨(R u64 Z3064 64),Z7077,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u114 Z897 114),Z4302,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1633 96),(R (R Z5040 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2403,Z5868,Z2403,Z2403⟩,⟨Z3355,Z7253,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3632,Z7508,(R u68 Z170 68)⟩,⟨Z1135,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1135,Z1135⟩,⟨(R Z1945 u40 40),Z5249,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2700,Z6764,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z415 65),Z3866,Z7788,(R u65 Z415 65)⟩,⟨Z1320,(R (R Z4866 u78 78) u106 106),Z1320,Z1320⟩,⟨Z2149,Z5424,Z2149,Z2149⟩,⟨(R u121 Z2934 121),Z6922,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4111 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1476,(R (R Z4963 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2319,Z5685,Z2319,Z2319⟩,⟨(R Z3103 u128 128),Z7109,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z964,Z4366,Z964,Z964⟩,⟨(R u1 Z1663 1),Z5073,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z6256,Z2439,Z2439⟩,⟨Z3425,Z7305,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7366,(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4502,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z5135,Z1789,Z1789⟩,⟨Z2484,Z6553,Z2484,Z2484⟩⟩,⟨⟨Z236,Z3713,Z7594,Z236⟩,⟨Z1179,(R Z4761 u78 78),Z1179,Z1179⟩,⟨(R Z1998 u40 40),Z5310,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2743 117),Z6796,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3977 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1369,(R (R Z4904 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2223,Z5478,Z2223,Z2223⟩,⟨(R u121 (R u114 Z2981 114) 121),Z6998,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z671,Z4172,Z671,Z671⟩,⟨(R u96 Z1527 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2353,Z5751,Z2353,Z2353⟩,⟨(R u64 Z3217 64),Z7165,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3548,Z7425,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4577 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z5165,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),Z6718,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩⟩,⟨⟨Z317,Z3741,Z7658,Z317⟩,⟨(R u120 Z1221 120),(R Z4798 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u104 Z2061 104),Z5356,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6839,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4046 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1392,(R (R Z4926 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2243,Z5541,Z2243,Z2243⟩,⟨(R u121 Z3036 121),Z7058,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4242,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5021 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2376,Z5801,Z2376,Z2376⟩,⟨(R u64 Z3276 64),Z7198,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,Z7464,(R u4 Z157 4)⟩,⟨Z1110,Z4670,Z1110,Z1110⟩,⟨(R u53 Z1885 53),Z5206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2662 u113 113),Z6743,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,Z7727,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z4844 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z5387,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),Z6888,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4076 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1432 96),(R (R Z4945 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2285,(R Z5653 u106 106),Z2285,Z2285⟩,⟨Z3072,Z7083,Z3072,Z3072⟩⟩,⟨⟨(R u114 Z908 114),Z4310,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1638 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2409,Z5989,Z2409,Z2409⟩,⟨Z3373,Z7274,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3642,Z7522,(R u68 Z174 68)⟩,⟨Z1155,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1155,Z1155⟩,⟨Z1949,Z5267,Z1949,Z1949⟩,⟨(R u120 (R u114 Z2705 114) 120),Z6769,(R u120 (R u114 Z2705 114) 120),(R u120 (R u114 Z2705 114) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,Z7799,(R u65 Z424 65)⟩,⟨Z1330,(R Z4871 u78 78),Z1330,Z1330⟩,⟨Z2158,(R Z5444 u106 106),Z2158,Z2158⟩,⟨(R u121 Z2940 121),Z6933,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z655,(R (R Z4116 u15 15) u79 79),Z655,Z655⟩,⟨Z1495,(R (R Z4968 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2323,Z5705,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7119,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z969,(R Z4381 u106 106),Z969,Z969⟩,⟨(R u65 Z1698 65),Z5081,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u79 79),Z6312,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3451,Z7323,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,Z7334,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z4410,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1723,Z5088,Z1723,Z1723⟩,⟨(R u64 Z2457 64),Z6453,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,Z7573,(R u65 Z202 65)⟩,⟨Z1162,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1162,Z1162⟩,⟨Z1957,(R Z5276 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2721 53),Z6777,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3881,Z7846,Z436⟩,⟨Z1338,(R Z4880 u78 78),Z1338,Z1338⟩,⟨Z2194,(R Z5454 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z6952,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,⟨Z1500,(R (R Z4974 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2336,(R Z5715 u106 106),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7129,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7392,(R u65 Z30 65)⟩,⟨Z1023,Z4542,Z1023,Z1023⟩,⟨Z1805,(R Z5148 u106 106),Z1805,Z1805⟩,⟨Z2493,Z6585,Z2493,Z2493⟩⟩,⟨⟨Z254,Z3722,Z7623,Z254⟩,⟨Z1185,(R Z4769 u78 78),Z1185,Z1185⟩,⟨(R u104 Z2007 104),Z5320,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u118 118),Z6814,(R (R u117 (R Z2752 u113 113) 117) u118 118),(R (R u117 (R Z2752 u113 113) 117) u118 118)⟩⟩,⟨⟨Z517,(R Z3993 u78 78),Z517,Z517⟩,⟨Z1377,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1377,Z1377⟩,⟨Z2230,Z5492,Z2230,Z2230⟩,⟨(R u57 Z3003 57),Z7040,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z678,Z4184,Z678,Z678⟩,⟨(R u96 Z1537 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2358,(R Z5767 u106 106),Z2358,Z2358⟩,⟨Z3254,Z7178,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3568,Z7440,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z4586 u106 106),Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z5177,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z6727,Z2623,Z2623⟩⟩,⟨⟨(R Z332 u79 79),Z3789,Z7692,(R Z332 u79 79)⟩,⟨(R u57 Z1239 57),(R Z4808 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2067 104),Z5365,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2844 117),Z6852,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4053 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R (R Z4932 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2254,Z5557,Z2254,Z2254⟩,⟨(R u121 Z3041 121),Z7066,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z859 u113 113),Z4254,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1586 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5830,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3325,Z7223,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,Z7480,(R u68 Z163 68)⟩,⟨(R Z1124 u118 118),Z4722,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1909 117),Z5217,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2690 u50 50),Z6749,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z377 68),Z3840,Z7750,(R u68 Z377 68)⟩,⟨Z1302,(R Z4850 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z5398,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6897,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,(R (R Z4088 u15 15) u79 79),Z599,Z599⟩,⟨Z1444,(R (R Z4954 u15 15) u79 79),Z1444,Z1444⟩,⟨(R Z2292 u106 106),(R Z5669 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3092,Z7091,Z3092,Z3092⟩⟩,⟨⟨Z938,Z4338,Z938,Z938⟩,⟨(R u96 Z1649 96),Z5058,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z6129,Z2428,Z2428⟩,⟨Z3413,Z7296,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7344,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z4417,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u114 Z1750 114),Z5095,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u64 Z2464 64),Z6513,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3677,Z7579,(R u65 Z212 65)⟩,⟨Z1167,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1167,Z1167⟩,⟨(R u104 Z1965 104),Z5285,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2726 53),Z6783,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z462,Z3885,Z462,Z462⟩,⟨Z1346,(R Z4887 u78 78),Z1346,Z1346⟩,⟨Z2210,(R Z5465 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2953 57),Z6977,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4134,Z664,Z664⟩,⟨Z1508,(R (R Z4991 u15 15) u79 79),Z1508,Z1508⟩,⟨Z2346,Z5724,Z2346,Z2346⟩,⟨Z3203,Z7140,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7407,(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z4550,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R Z5154 u106 106),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6677,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z277,Z3729,Z7643,Z277⟩,⟨(R u96 Z1210 96),(R Z4784 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u104 Z2011 104),Z5332,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨Z2806,Z6824,Z2806,Z2806⟩⟩,⟨⟨Z535,(R (R Z4010 u78 78) u106 106),Z535,Z535⟩,⟨Z1384,(R (R Z4918 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2236,Z5507,Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z7046,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4188,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1551 u78 78),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2362,(R Z5781 u106 106),Z2362,Z2362⟩,⟨(R Z3259 u128 128),Z7184,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3574,Z7449,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z4595,Z1100,Z1100⟩,⟨(R u68 Z1860 68),Z5191,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z6735,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z339 4),Z3799,Z7701,(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z4817 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5373 u106 106),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u117 Z2848 117),Z6866,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4060 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),(R (R Z4937 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,Z5565,Z2266,Z2266⟩,⟨(R u64 Z3059 64),Z7072,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z887 u50 50),Z4281,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1594,(R (R Z5035 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2400 u78 78) u106 106),Z5846,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3351,Z7244,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3611,Z7499,(R u68 Z167 68)⟩,⟨(R Z1128 u118 118),Z4729,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1917 117),Z5228,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2697 120),Z6759,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,Z7763,(R u1 Z389 1)⟩,⟨Z1313,(R Z4858 u78 78),Z1313,Z1313⟩,⟨Z2140,Z5415,Z2140,Z2140⟩,⟨(R u121 Z2930 121),Z6910,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4104 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,(R (R Z4958 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2299,Z5675,Z2299,Z2299⟩,⟨(R Z3099 u128 128),Z7103,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z952,Z4361,Z952,Z952⟩,⟨(R (R u96 Z1656 96) u128 128),Z5066,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2433,Z6220,Z2433,Z2433⟩,⟨Z3420,Z7302,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7358,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z4481,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,Z5112,Z1782,Z1782⟩,⟨(R u64 Z2473 64),Z6537,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3707,Z7589,(R u65 Z219 65)⟩,⟨Z1176,(R Z4757 u78 78),Z1176,Z1176⟩,⟨Z1988,Z5297,Z1988,Z1988⟩,⟨(R u53 Z2732 53),Z6789,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3966,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,(R Z4901 u78 78),Z1363,Z1363⟩,⟨Z2220,(R Z5472 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2976 121),Z6985,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z668,Z4157,Z668,Z668⟩,⟨Z1518,(R (R Z4995 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2350,Z5736,Z2350,Z2350⟩,⟨(R (R Z3208 u118 118) u128 128),Z7154,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3545,Z7418,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4561 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5160,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2601 114),Z6713,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R Z302 u15 15),Z3737,Z7655,(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R Z4792 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2029,Z5352,Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z6834,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4032 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1389,(R (R Z4922 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2240,Z5531,Z2240,Z2240⟩,⟨(R u121 Z3027 121),Z7055,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4214 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1568,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1568,Z1568⟩,⟨Z2366,Z5789,Z2366,Z2366⟩,⟨(R u64 Z3265 64),Z7193,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3582,Z7458,(R u4 Z154 4)⟩,⟨Z1105,Z4637,Z1105,Z1105⟩,⟨Z1871,Z5196,Z1871,Z1871⟩,⟨Z2658,Z6739,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z351 4),Z3806,Z7713,(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),(R (R Z4839 u78 78) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5381 u106 106),Z2083,Z2083⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6878,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4066 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1426 96),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2275,Z5584,Z2275,Z2275⟩,⟨(R u64 Z3069 64),Z7078,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u114 Z899 114),Z4304,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1634 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2404,Z5872,Z2404,Z2404⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3633,Z7513,(R u68 Z171 68)⟩,⟨Z1137,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1137,Z1137⟩,⟨(R Z1946 u40 40),Z5251,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2701,Z6766,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z418 65),Z3868,Z7789,(R u65 Z418 65)⟩,⟨Z1325,(R (R Z4867 u78 78) u106 106),Z1325,Z1325⟩,⟨Z2151,Z5428,Z2151,Z2151⟩,⟨(R u121 Z2935 121),Z6923,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4112 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1479,(R (R Z4964 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2320,Z5686,Z2320,Z2320⟩,⟨(R Z3104 u128 128),Z7113,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z966,Z4368,Z966,Z966⟩,⟨(R u65 Z1689 65),Z5074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6280,Z2441,Z2441⟩,⟨Z3427,Z7310,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7373,(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z4505,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,Z5137,Z1790,Z1790⟩,⟨(R u104 Z2485 104),Z6556,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z248,Z3715,Z7600,Z248⟩,⟨Z1180,(R Z4763 u78 78),Z1180,Z1180⟩,⟨(R Z2001 u40 40),Z5311,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2744 117),Z6802,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3978 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1370,(R (R Z4905 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2224,Z5481,Z2224,Z2224⟩,⟨Z2999,Z7005,Z2999,Z2999⟩⟩,⟨⟨Z672,Z4178,Z672,Z672⟩,⟨(R u96 Z1528 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2354,(R Z5759 u106 106),Z2354,Z2354⟩,⟨(R u64 Z3218 64),Z7167,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3550,Z7429,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4578 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),Z5167,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),Z6719,(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩⟩,⟨⟨Z323,Z3756,Z7678,Z323⟩,⟨(R u96 Z1222 96),(R Z4802 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5361,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6843,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4047 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1393,Z1393⟩,⟨Z2245,(R Z5544 u106 106),Z2245,Z2245⟩,⟨(R u121 Z3037 121),Z7059,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4244,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1580 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2377,Z5809,Z2377,Z2377⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7199,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3587,Z7469,(R u4 Z158 4)⟩,⟨Z1113,Z4672,Z1113,Z1113⟩,⟨(R u117 Z1900 117),Z5207,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2663 u113 113),Z6744,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3833,Z7730,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1282,(R Z4846 u78 78),Z1282,Z1282⟩,⟨(R u57 Z2095 57),Z5388,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6891,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4077 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1433 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2287,Z5661,Z2287,Z2287⟩,⟨Z3076,Z7085,Z3076,Z3076⟩⟩,⟨⟨Z911,Z4313,Z911,Z911⟩,⟨(R u96 Z1640 96),(R (R Z5054 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2412,Z6009,Z2412,Z2412⟩,⟨Z3382,Z7283,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3644,Z7526,Z175⟩,⟨Z1156,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1156,Z1156⟩,⟨(R Z1950 u40 40),(R Z5268 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u114 Z2706 114),Z6770,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,Z7808,(R u65 Z427 65)⟩,⟨Z1331,(R Z4873 u78 78),Z1331,Z1331⟩,⟨Z2159,Z5446,Z2159,Z2159⟩,⟨(R u121 Z2941 121),Z6934,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z656,(R (R Z4118 u15 15) u79 79),Z656,Z656⟩,⟨Z1496,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1496,Z1496⟩,⟨Z2325,Z5706,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7120,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z970,(R Z4382 u106 106),Z970,Z970⟩,⟨(R u65 Z1700 65),Z5083,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u79 79),Z6336,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3454,Z7327,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z7338,(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4413,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1735 u50 50),Z5090,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2458,Z6477,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z206 65),Z3671,Z7574,(R u65 Z206 65)⟩,⟨Z1163,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1163,Z1163⟩,⟨Z1959,Z5278,Z1959,Z1959⟩,⟨(R u53 Z2722 53),Z6780,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3882,Z7849,Z440⟩,⟨Z1339,(R Z4881 u78 78),Z1339,Z1339⟩,⟨Z2196,Z5456,Z2196,Z2196⟩,⟨(R u57 Z2949 57),Z6964,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z661,Z4128,Z661,Z661⟩,⟨Z1505,(R (R Z4976 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2342,(R Z5716 u106 106),Z2342,Z2342⟩,⟨Z3158,Z7132,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7393,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z4545,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,(R Z5149 u106 106),Z1808,Z1808⟩,⟨(R u104 Z2495 104),Z6588,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z264,Z3725,Z7627,Z264⟩,⟨(R Z1203 u32 32),(R Z4777 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2008 104),Z5325,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2761 53),Z6818,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z3996 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1378,(R (R Z4912 u15 15) u79 79),Z1378,Z1378⟩,⟨Z2232,Z5493,Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,Z4185,Z758,Z758⟩,⟨(R u96 Z1539 96),(R (R Z5009 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2359,(R Z5769 u106 106),Z2359,Z2359⟩,⟨Z3256,Z7179,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3569,Z7442,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1092,(R Z4588 u106 106),Z1092,Z1092⟩,⟨(R u68 Z1854 68),Z5185,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z6732,Z2634,Z2634⟩⟩,⟨⟨(R Z333 u79 79),Z3793,Z7693,(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R Z4810 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5366,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u117 Z2845 117),Z6853,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4056 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),(R (R Z4934 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2256,Z5559,Z2256,Z2256⟩,⟨Z3050,Z7069,Z3050,Z3050⟩⟩,⟨⟨Z864,Z4257,Z864,Z864⟩,⟨(R u96 Z1588 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5835,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3331,Z7238,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,Z7481,(R u68 Z164 68)⟩,⟨(R Z1125 u118 118),Z4724,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1911 117),Z5219,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2692 u50 50) u56 56),Z6751,(R (R Z2692 u50 50) u56 56),(R (R Z2692 u50 50) u56 56)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3841,Z7759,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1305,(R Z4851 u78 78),Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z5401,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6902,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z609,(R (R Z4092 u15 15) u79 79),Z609,Z609⟩,⟨Z1447,(R (R Z4955 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2293,(R Z5670 u106 106),Z2293,Z2293⟩,⟨Z3093,Z7096,Z3093,Z3093⟩⟩,⟨⟨Z940,Z4342,Z940,Z940⟩,⟨(R u96 Z1653 96),Z5059,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2429,Z6149,Z2429,Z2429⟩,⟨Z3415,Z7297,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7349,(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z4418,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z5097,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2466 64),Z6520,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3679,Z7583,(R u65 Z213 65)⟩,⟨Z1169,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1169,Z1169⟩,⟨Z1968,Z5291,Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z6784,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z464,Z3886,Z464,Z464⟩,⟨Z1347,(R Z4888 u78 78),Z1347,Z1347⟩,⟨Z2215,(R Z5466 u106 106),Z2215,Z2215⟩,⟨(R u57 Z2956 57),Z6978,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z665,Z4136,Z665,Z665⟩,⟨Z1509,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1509,Z1509⟩,⟨Z2347,Z5725,Z2347,Z2347⟩,⟨(R (R Z3205 u118 118) u128 128),Z7141,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3539,Z7411,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4553 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,(R Z5156 u106 106),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6681,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),Z3730,Z7647,(R Z279 u78 78)⟩,⟨Z1211,(R Z4788 u78 78),Z1211,Z1211⟩,⟨(R u104 Z2012 104),Z5333,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2817 53),Z6825,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4017 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1386,(R (R Z4919 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2237,Z5508,Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z7048,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4194,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1553,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1553,Z1553⟩,⟨Z2363,(R Z5786 u106 106),Z2363,Z2363⟩,⟨(R Z3260 u128 128),Z7185,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3575,Z7450,(R u4 Z145 4)⟩,⟨Z1101,Z4609,Z1101,Z1101⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5192,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2646,Z6736,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z340 4),Z3800,Z7703,(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z4818 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5374 u106 106),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6874,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4061 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1421 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2267,Z5567,Z2267,Z2267⟩,⟨Z3062,Z7073,Z3062,Z3062⟩⟩,⟨⟨(R Z888 u50 50),Z4285,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1597,(R (R Z5037 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3352,Z7248,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3613,Z7501,(R u68 Z168 68)⟩,⟨Z1129,Z4730,Z1129,Z1129⟩,⟨Z1919,Z5232,Z1919,Z1919⟩,⟨(R u120 Z2698 120),Z6760,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3863,Z7777,(R u1 Z392 1)⟩,⟨Z1317,(R (R Z4860 u78 78) u106 106),Z1317,Z1317⟩,⟨Z2145,Z5416,Z2145,Z2145⟩,⟨(R u121 Z2931 121),Z6917,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4109 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1472,(R (R Z4959 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2316,Z5680,Z2316,Z2316⟩,⟨(R Z3100 u128 128),Z7107,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z954,Z4362,Z954,Z954⟩,⟨(R (R u96 Z1657 96) u128 128),Z5068,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2435,Z6236,Z2435,Z2435⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7359,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z4485,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,Z5113,Z1787,Z1787⟩,⟨Z2481,Z6541,Z2481,Z2481⟩⟩,⟨⟨Z225,Z3710,Z7592,Z225⟩,⟨Z1177,(R (R Z4758 u78 78) u106 106),Z1177,Z1177⟩,⟨Z1990,Z5305,Z1990,Z1990⟩,⟨(R u53 Z2735 53),Z6790,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3970,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1364,(R Z4902 u78 78),Z1364,Z1364⟩,⟨Z2221,Z5474,Z2221,Z2221⟩,⟨(R u121 (R u114 Z2977 114) 121),Z6988,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z669,Z4161,Z669,Z669⟩,⟨Z1519,(R (R Z4997 u15 15) u79 79),Z1519,Z1519⟩,⟨Z2351,Z5737,Z2351,Z2351⟩,⟨(R Z3209 u118 118),Z7155,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7419,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4562 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z5162,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2602 114),Z6714,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R Z303 u15 15),Z3738,Z7656,(R Z303 u15 15)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4794 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u104 Z2058 104),(R Z5353 u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2821 53),Z6835,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4041 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1390,(R (R Z4923 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2241,Z5535,Z2241,Z2241⟩,⟨(R u121 Z3028 121),Z7056,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4216 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1571,Z1571⟩,⟨Z2367,Z5797,Z2367,Z2367⟩,⟨(R u64 Z3267 64),Z7195,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3583,Z7459,(R u4 Z155 4)⟩,⟨Z1107,Z4665,Z1107,Z1107⟩,⟨(R u53 Z1874 53),(R Z5198 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2660 u113 113),Z6740,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z361 68),Z3809,Z7723,(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),(R Z4841 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6879,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4068 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1427 96),(R (R Z4943 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2276,Z5585,Z2276,Z2276⟩,⟨(R u64 Z3070 64),Z7079,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u114 Z903 114),Z4305,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1635 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2406,Z5914,Z2406,Z2406⟩,⟨Z3359,Z7261,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3639,Z7517,(R u68 Z172 68)⟩,⟨Z1146,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1146,Z1146⟩,⟨(R Z1947 u40 40),Z5257,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 (R u114 Z2703 114) 120),Z6767,(R u120 (R u114 Z2703 114) 120),(R u120 (R u114 Z2703 114) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,Z7791,(R u65 Z421 65)⟩,⟨Z1326,(R Z4868 u78 78),Z1326,Z1326⟩,⟨Z2154,Z5430,Z2154,Z2154⟩,⟨(R u121 Z2937 121),Z6927,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z653,(R (R Z4113 u15 15) u79 79),Z653,Z653⟩,⟨Z1481,(R (R Z4965 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2321,Z5691,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7114,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z967,Z4373,Z967,Z967⟩,⟨(R u65 Z1692 65),(R Z5078 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,Z6281,Z2444,Z2444⟩,⟨Z3428,Z7316,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7379,(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z4508,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1791,(R Z5138 u106 106),Z1791,Z1791⟩,⟨Z2487,Z6557,Z2487,Z2487⟩⟩,⟨⟨Z249,Z3718,Z7601,Z249⟩,⟨Z1181,(R Z4766 u78 78),Z1181,Z1181⟩,⟨Z2003,Z5312,Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z6808,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z493,(R Z3985 u78 78),Z493,Z493⟩,⟨Z1373,(R (R Z4906 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2225,Z5483,Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z7006,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z675,Z4180,Z675,Z675⟩,⟨(R u96 Z1530 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2355,(R Z5761 u106 106),Z2355,Z2355⟩,⟨(R u64 Z3220 64),Z7168,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3563,Z7430,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R Z4581 u106 106),Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z5170,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u118 118),Z6721,(R (R u114 (R Z2609 u113 113) 114) u118 118),(R (R u114 (R Z2609 u113 113) 114) u118 118)⟩⟩,⟨⟨(R Z328 u79 79),Z3763,Z7679,(R Z328 u79 79)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z4804 u78 78),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5362,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6844,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4048 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R (R Z4928 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2247,(R Z5548 u106 106),Z2247,Z2247⟩,⟨(R u121 Z3038 121),Z7063,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4245,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2382,Z5814,Z2382,Z2382⟩,⟨Z3317,Z7205,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,Z7470,(R u68 Z160 68)⟩,⟨Z1114,Z4698,Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z5210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2665 u113 113),Z6745,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z371 68),Z3835,Z7737,(R u68 Z371 68)⟩,⟨Z1288,(R Z4847 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5390,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z6892,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4080 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,(R (R Z4950 u15 15) u79 79),Z1436,Z1436⟩,⟨(R Z2289 u106 106),Z5662,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3086,Z7086,Z3086,Z3086⟩⟩,⟨⟨Z917,Z4314,Z917,Z917⟩,⟨(R u96 Z1643 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2413,Z6016,Z2413,Z2413⟩,⟨Z3384,Z7287,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3645,Z7527,(R u1 Z176 1)⟩,⟨Z1158,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1158,Z1158⟩,⟨(R u104 Z1951 104),(R Z5269 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u114 Z2707 114),Z6774,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,Z7823,(R u65 Z428 65)⟩,⟨Z1335,(R Z4874 u78 78),Z1335,Z1335⟩,⟨Z2161,Z5447,Z2161,Z2161⟩,⟨(R u121 Z2944 121),Z6937,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,(R (R Z4119 u15 15) u79 79),Z657,Z657⟩,⟨Z1497,(R (R Z4970 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2328,Z5707,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7123,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4389,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),Z5085,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u79 79),Z6361,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3456,Z7328,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3472,Z7339,(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z4414,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1736 u50 50),Z5093,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u64 Z2460 64),Z6493,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3674,Z7575,(R u65 Z207 65)⟩,⟨Z1165,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1165,Z1165⟩,⟨(R u104 Z1961 104),Z5282,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2724 53),Z6781,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1340,(R Z4882 u78 78),Z1340,Z1340⟩,⟨Z2198,Z5461,Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z6967,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z662,Z4132,Z662,Z662⟩,⟨Z1506,(R (R Z4977 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2344,Z5717,Z2344,Z2344⟩,⟨(R u64 Z3174 64),Z7133,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7399,(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z4548,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,(R Z5150 u106 106),Z1813,Z1813⟩,⟨(R u104 Z2498 104),Z6589,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R Z275 u78 78),Z3726,Z7633,(R Z275 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4782 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u104 Z2009 104),Z5326,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2762 53),Z6819,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z523,(R Z4001 u78 78),Z523,Z523⟩,⟨Z1379,(R (R Z4913 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2234,Z5501,Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7043,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4186,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1541 96),(R (R Z5010 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2360,(R Z5772 u106 106),Z2360,Z2360⟩,⟨Z3257,Z7181,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,Z7444,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4589,Z1093,Z1093⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5186,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2635,Z6733,Z2635,Z2635⟩⟩,⟨⟨Z334,Z3794,Z7695,Z334⟩,⟨(R u57 Z1248 57),(R Z4812 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5371,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u117 Z2846 117),Z6859,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4057 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1418,(R (R Z4935 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2258,Z5563,Z2258,Z2258⟩,⟨Z3052,Z7070,Z3052,Z3052⟩⟩,⟨⟨Z875,Z4265,Z875,Z875⟩,⟨Z1590,(R (R Z5033 u15 15) u79 79),Z1590,Z1590⟩,⟨(R Z2398 u78 78),Z5837,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3337,Z7239,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,Z7483,(R u68 Z165 68)⟩,⟨(R Z1126 u118 118),Z4726,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1913 117),Z5223,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u114 Z2693 114) 120),Z6754,(R u120 (R u114 Z2693 114) 120),(R u120 (R u114 Z2693 114) 120)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3854,Z7760,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1310,(R Z4854 u78 78),Z1310,Z1310⟩,⟨(R Z2131 u106 106),Z5402,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),Z6903,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z644,(R (R Z4096 u15 15) u79 79),Z644,Z644⟩,⟨Z1469,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨(R Z2294 u106 106),(R Z5671 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,Z7097,Z3094,Z3094⟩⟩,⟨⟨Z941,Z4350,Z941,Z941⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5063 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2430,Z6156,Z2430,Z2430⟩,⟨Z3417,Z7298,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7353,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4473 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z5101,Z1765,Z1765⟩,⟨Z2467,Z6533,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z214 65),Z3684,Z7584,(R u65 Z214 65)⟩,⟨Z1172,(R Z4751 u78 78),Z1172,Z1172⟩,⟨(R Z1975 u118 118),Z5293,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u53 Z2729 53),Z6786,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z466,Z3889,Z466,Z466⟩,⟨Z1349,(R Z4896 u78 78),Z1349,Z1349⟩,⟨Z2216,(R Z5470 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2973 121),Z6979,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z666,Z4141,Z666,Z666⟩,⟨Z1510,(R (R Z4993 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2348,Z5729,Z2348,Z2348⟩,⟨(R (R Z3206 u118 118) u128 128),Z7142,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,Z7412,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4557 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,Z5157,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6689,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z280 u78 78),Z3733,Z7648,(R Z280 u78 78)⟩,⟨(R u120 Z1212 120),(R (R Z4789 u78 78) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2013 104),Z5338,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2818 53),Z6829,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4021 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1387,(R (R Z4920 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2238,Z5525,Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7049,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4197,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1564,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1564,Z1564⟩,⟨Z2364,(R Z5787 u106 106),Z2364,Z2364⟩,⟨(R Z3261 u128 128),Z7189,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3577,Z7456,(R u4 Z149 4)⟩,⟨Z1103,Z4616,Z1103,Z1103⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5193,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2648,Z6737,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z345 4),Z3801,Z7707,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R Z4819 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5375 u106 106),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 Z2892 120),Z6875,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4062 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1424,(R (R Z4940 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2273,Z5570,Z2273,Z2273⟩,⟨(R u64 Z3063 64),Z7075,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z895,Z4301,Z895,Z895⟩,⟨(R Z1605 u79 79),(R (R Z5039 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2402,Z5866,Z2402,Z2402⟩,⟨Z3353,Z7252,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3620,Z7502,(R u68 Z169 68)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨(R u120 Z2699 120),Z6761,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3864,Z7787,(R u1 Z398 1)⟩,⟨Z1319,(R (R Z4861 u78 78) u106 106),Z1319,Z1319⟩,⟨Z2147,Z5417,Z2147,Z2147⟩,⟨(R u121 Z2933 121),Z6919,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4110 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1473,(R (R Z4961 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2318,Z5684,Z2318,Z2318⟩,⟨(R Z3101 u128 128),Z7108,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z961,Z4364,Z961,Z961⟩,⟨(R (R u96 Z1658 96) u128 128),Z5072,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2438,Z6253,Z2438,Z2438⟩,⟨Z3424,Z7304,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7365,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z4501,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,Z5114,Z1788,Z1788⟩,⟨(R u104 Z2482 104),Z6549,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨Z228,Z3712,Z7593,Z228⟩,⟨Z1178,(R Z4760 u78 78),Z1178,Z1178⟩,⟨Z1995,Z5306,Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z6791,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1367,(R Z4903 u78 78),Z1367,Z1367⟩,⟨Z2222,Z5476,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z6997,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z670,Z4164,Z670,Z670⟩,⟨Z1520,(R (R Z4999 u15 15) u79 79),Z1520,Z1520⟩,⟨Z2352,Z5745,Z2352,Z2352⟩,⟨Z3211,Z7163,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z7423,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4570 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z5163,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2606 114),Z6716,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R Z306 u15 15),Z3739,Z7657,(R Z306 u15 15)⟩,⟨(R u96 Z1219 96),(R Z4797 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5355,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2822 53),Z6837,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,(R Z4042 u78 78),Z546,Z546⟩,⟨Z1391,(R (R Z4925 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2242,Z5539,Z2242,Z2242⟩,⟨(R u121 Z3029 121),Z7057,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4228,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2368,Z5800,Z2368,Z2368⟩,⟨(R u64 Z3270 64),Z7197,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3585,Z7461,(R u4 Z156 4)⟩,⟨Z1108,Z4666,Z1108,Z1108⟩,⟨(R u53 Z1879 53),Z5201,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u113 113),Z6741,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z365 68),Z3823,Z7724,(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z4842 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5383,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z6886,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4073 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R (R Z4944 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,Z5586,Z2278,Z2278⟩,⟨(R u64 Z3071 64),Z7080,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u114 Z905 114),Z4306,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u96 Z1637 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2407,Z5957,Z2407,Z2407⟩,⟨Z3372,Z7263,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3641,Z7518,(R u68 Z173 68)⟩,⟨Z1151,(R (R (R Z4736 u15 15) u78 78) u79 79),Z1151,Z1151⟩,⟨(R Z1948 u40 40),Z5266,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u114 Z2704 114) 120),Z6768,(R u120 (R u114 Z2704 114) 120),(R u120 (R u114 Z2704 114) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,Z7792,(R u65 Z422 65)⟩,⟨Z1328,(R Z4869 u78 78),Z1328,Z1328⟩,⟨Z2157,Z5443,Z2157,Z2157⟩,⟨(R u121 Z2938 121),Z6928,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z654,(R (R Z4114 u15 15) u79 79),Z654,Z654⟩,⟨Z1487,(R (R Z4967 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2322,Z5692,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7118,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z968,Z4377,Z968,Z968⟩,⟨(R u65 Z1694 65),Z5080,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u79 79),Z6309,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3430,Z7322,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7388,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z4509,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1797,Z5139,Z1797,Z1797⟩,⟨(R u104 Z2489 104),Z6561,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z250,Z3719,Z7602,Z250⟩,⟨Z1182,(R Z4767 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2004 104),Z5313,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2750 117),Z6809,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z3987 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R (R Z4907 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2226,Z5487,Z2226,Z2226⟩,⟨(R u57 Z3001 57),Z7027,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z676,Z4181,Z676,Z676⟩,⟨Z1531,(R (R Z5003 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2356,(R Z5763 u106 106),Z2356,Z2356⟩,⟨(R u64 Z3221 64),Z7173,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3564,Z7435,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z4582 u106 106),Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z5171,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6722,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z329 u79 79),Z3786,Z7688,(R Z329 u79 79)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4805 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u104 Z2065 104),(R Z5363 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6845,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4049 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R (R Z4929 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2248,(R Z5550 u106 106),Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z7064,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4249,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1583 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2388,Z5821,Z2388,Z2388⟩,⟨Z3319,Z7217,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,Z7471,(R u68 Z161 68)⟩,⟨Z1116,Z4704,Z1116,Z1116⟩,⟨(R u117 Z1905 117),Z5214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z6746,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3837,Z7743,(R u68 Z372 68)⟩,⟨Z1299,(R Z4848 u78 78),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z5395,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6894,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2290 u106 106),(R Z5664 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3087,Z7087,Z3087,Z3087⟩⟩,⟨⟨Z922,(R Z4330 u106 106),Z922,Z922⟩,⟨(R u96 Z1644 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2415,Z6061,Z2415,Z2415⟩,⟨Z3385,Z7294,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3647,Z7535,(R u1 Z180 1)⟩,⟨Z1160,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z1160,Z1160⟩,⟨(R u104 Z1952 104),(R Z5270 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2709 120),Z6775,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,Z7843,(R u65 Z430 65)⟩,⟨Z1336,(R Z4876 u78 78),Z1336,Z1336⟩,⟨Z2162,Z5451,Z2162,Z2162⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6941,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z658,(R (R Z4120 u15 15) u79 79),Z658,Z658⟩,⟨Z1498,(R (R Z4971 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2330,(R Z5712 u106 106),Z2330,Z2330⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7124,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4390,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1706 u113 113),Z5086,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2453 u79 79),Z6388,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33722 ok33722)
