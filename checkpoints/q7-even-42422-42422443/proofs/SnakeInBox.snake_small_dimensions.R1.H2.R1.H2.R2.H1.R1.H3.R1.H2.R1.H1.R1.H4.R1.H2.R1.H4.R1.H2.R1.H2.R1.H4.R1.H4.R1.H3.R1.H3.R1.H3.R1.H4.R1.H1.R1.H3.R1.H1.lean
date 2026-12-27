import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s27265 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3440975) (lf 936839987327385638) (lf 548869)) (node (lf 8486322021408760414342) (lf 1135033558995271782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 8264979110216524578862) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 1022424878290599968) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1384601) (lf 3539325) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 1008918473160097820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1035926877858742324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 7674512144379207122956) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163456660) (lf 113261912113206) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1549291054346977352) (lf 8486466156383682871372) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1007675) (lf 8191048004439824875540) (lf 1007675) (lf 1007675))) (node (node (lf 51129237069845) (lf 981886982274367546) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 9371729710346070769708) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479630) (lf 1144040757645934694) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211553) (lf 747682204699901978) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3440987) (lf 8117504237917893689392) (lf 1597575)) (node (lf 12416524455) (lf 14362001436) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 9371927869829187059758) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 112155286536197) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 123152819290140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 8412634131997808754742) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 8191075021639542636556) (lf 958563) (lf 958563))) (node (node (lf 10182836929063844724740) (lf 1026915281966759980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685277862) (lf 117661435084876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675162) (lf 8265105228598277226574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523604031) (lf 846758097967349780) (lf 8523604031) (lf 8523604031))) (node (node (lf 85837127663781805736230924) (lf 112157702848517) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12349472928) (lf 819749697698054188) (lf 12349472928) (lf 12349472928)) (node (lf 53332287299617) (lf 124803965714444) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408175) (lf 8560136011600552755226) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3457383) (lf 936852082492309564) (lf 1105927)) (node (lf 11611234443) (lf 1144008871808172060) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 8486322028001467220020) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 1022425979681292348) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 139646903238684) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 119858310889516) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 9372080996614564446262) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 999876089398935564) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 1135002771930857477) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515689) (lf 126458199326806) (lf 1515689) (lf 1515689)) (node (lf 14832853197) (lf 9298140915524447191126) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 8191093041535610290198) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 117656670568534) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 963864885774172204) (lf 15369576645) (lf 15369576645)) (node (lf 1859779) (lf 1022431474555158548) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 7674674284960909033504) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3539313) (lf 8560280156475442823248) (lf 598033)) (node (lf 90673421238057828838834188) (lf 981883680853491740) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465358) (lf 9371864822732938641460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1022439174492110918) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 14362402902) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 138550143057966) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 9298140900131284402234) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023607) (lf 8117360104038119899150) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 837769595174993974) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 15301738596) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 9371972930014716657754) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 8191237156723686408214) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113556504708) (lf 123154362925152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1144008871808729132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1022420479841370138) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 6936768495413189017636) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 7231970450385677025328) (lf 548871)) (node (lf 2751782949) (lf 139646433361925) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9371783754641110941742) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1130524463487221792) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1144027563506122780) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 9372080995515052818484) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 8191029985643268849676) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 819749699107340332) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 8265123241897275113548) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 8117288049742616723476) (lf 2056379) (lf 2056379))) (node (node (lf 18143888187405) (lf 102262098051077) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 7896017206044386557996) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338141) (lf 1022398488668962828) (lf 6510338141) (lf 6510338141)) (node (lf 3195173) (lf 8191147086930162090010) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3277151) (lf 936849883469054008) (lf 1335443)) (node (lf 15637749925) (lf 15435874332) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1026916380069101614) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731))) (node (node (lf 80999653353768227677749252) (lf 123154228576284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1144039658134208540) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 927841586313281590) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 747674508118507532) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 94565516541959) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 13691125836) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 9298122896727891165262) (lf 1810525) (lf 1810525)) (node (lf 140204511772894) (lf 990873288056487956) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10625756950164750401552) (lf 1135019264605519877) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 8043618180232095678508) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 1022399588314824718) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 999883785980330010) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3359083) (lf 999902477678215228) (lf 581639)) (node (lf 12550758563) (lf 927837185984806940) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 7600896326860307644468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 1130524465366270012) (lf 8389533805) (lf 8389533805))) (node (node (lf 783705509597364358) (lf 11677319173) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 138550008840236) (lf 12550840499) (lf 12550840499)) (node (lf 14832787653) (lf 918836586081779770) (lf 14832787653) (lf 14832787653)) (node (lf 8389566517) (lf 6124985643284297842702) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 918833285130780677) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 123159932829786) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218701) (lf 9298167937122211463254) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 8191102048734865047574) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 1008926169741606917) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 8486484153190006341676) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1022420479572934678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309881) (lf 846764696781946912) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3473779) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1144013269854748700) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 8265105214304626065460) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 124809468690520) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 15033171973) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 9298167921729048674362) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 936826793187852302) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868939) (lf 1008906378532012037) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 138553901154406) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195727) (lf 8486529217773582450784) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 8191291199919214952470) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 1144037459110920197) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 7527082325669036064814) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 6936804524210208047140) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 8117414165925346115632) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144052852273938437) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 8265060175009817395246) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 1022413883442593828) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 1105925) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 117655261069340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 8043618185729653817398) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 7674539165976971395084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 918828890909671468) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 119859250413626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 8486511192379956658252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 8117306064141126238228) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129505521677) (lf 1135009369605242938) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685090993) (lf 810742498443296812) (lf 12685090993) (lf 12685090993)) (node (lf 6510338129) (lf 1022407284762116108) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 8191183115727181119514) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3391845) (lf 891816085010497596) (lf 106501)) (node (lf 1400875) (lf 783720896249823260) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1135002771931398190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958115) (lf 1130506872374657072) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 126452897726492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 139646433361948) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 1144008872412823596) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423310975000) (lf 119860592590926) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 51133398229021) (lf 9298140911126400680014) (lf 51133398229021) (lf 51133398229021)) (node (lf 8523849825) (lf 8560226080294565445652) (lf 8523849825) (lf 8523849825))) (node (node (lf 15100813457) (lf 1026933971449659397) (lf 15100813457) (lf 15100813457)) (node (lf 11953832472922519257092) (lf 8265060173910305767468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714698912) (lf 1022424877082640398) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 999883785980543002) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3506539) (lf 936857580050448454) (lf 1630343)) (node (lf 33538393350181) (lf 1026916379263352860) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 837768494254080052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 1022425980218163268) (lf 7315693645) (lf 7315693645))) (node (node (lf 927837190347636870) (lf 12214255621) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12282388643) (lf 102266258800686) (lf 12282388643) (lf 12282388643)) (node (lf 14765670548) (lf 9298086856935755857978) (lf 14765670548) (lf 14765670548)) (node (lf 8523800663) (lf 6125012664882062114830) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1008905281503756340) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 138553095848026) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 1035945569556414550) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 8117396137233185439766) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 119855693824090) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 1008900882047959084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 1022431474689376278) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 936836689329520672) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 100063074762780) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439695047) (lf 8265123228703135580212) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584210991) (lf 6936615359831718608908) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 917509) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 1135009369001164858) (lf 135804653068439) (lf 135804653068439)) (node (lf 2015464) (lf 8117504219226196017166) (lf 2015464) (lf 2015464))) (node (node (lf 119859250946186) (lf 1135007169977434117) (lf 119859250946186) (lf 119859250946186)) (node (lf 68723570810909) (lf 139654889193596) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 1144037459111051360) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 8560289131788860375062) (lf 3293463) (lf 3293463))) (node (node (lf 88859811120685952419553286) (lf 1035953267681312868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 9297969756748374245422) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 8191291207615796346916) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 936845484885524528) (lf 1597573)) (node (lf 7046832169) (lf 12080021532) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 9371864819434403758126) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1022425978070679588) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 95666571690012) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 1035947767908483100) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461164236816) (lf 9297996782744185028662) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 720652910354235404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 981879285692973100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 12483166266) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 9371972922318135263308) (lf 122610379350171) (lf 122610379350171)) (node (lf 139104999932092) (lf 792714902438805524) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51131384569877) (lf 981896877879017548) (lf 51131384569877) (lf 51131384569877)) (node (lf 103366442483872) (lf 7896026213243641315372) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510321753) (lf 124803965501452) (lf 6510321753) (lf 6510321753)) (node (lf 3440941) (lf 7674692296060883664922) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3539301) (lf 999902477678002236) (lf 1155205)) (node (lf 3959775243) (lf 981879282806915100) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 7600878312461798129716) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 1022438073504071728) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 9060614172) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 102266124582956) (lf 11879686313) (lf 11879686313)) (node (lf 1794259) (lf 9371972910223507357750) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 8191201122429109239820) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 1008901982968873006) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515703) (lf 138552290541646) (lf 1515703) (lf 1515703)) (node (lf 68725718491165) (lf 1135020364117442638) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260675) (lf 8117261029244364079126) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 1008923973201428566) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 8265069181109560524844) (lf 13490495683) (lf 13490495683)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 8191093047033168429088) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335879) (lf 3408241) (lf 8191345269503022563398) (lf 335879)) (node (lf 59926403915789) (lf 1144009971319816220) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271347279) (lf 8265060178308352278580) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315497005) (lf 1022439174357893188) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 13825064965) (lf 3288473615) (lf 3288473615)) (node (lf 6863008549520194945170) (lf 119858445107246) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 963872582355566650) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 6936723447322287325198) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1135006071070359604) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486385306) (lf 15033303136) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825498701911) (lf 9298167939321234718810) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 846759199223808022) (lf 3260687) (lf 3260687))) (node (node (lf 125906229502117) (lf 1026943867054456837) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 9371972904725949218860) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062977070778040516) (lf 1022405086678351898) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3350935) (lf 999887084515426336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1008908577555300380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1008905280094470196) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 5903624713299868942348) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 16912449541) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163571364) (lf 138550545711156) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553951382) (lf 8486430127586663841868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1900728) (lf 6493947549655459119124) (lf 1900728) (lf 1900728))) (node (node (lf 33537319477275) (lf 927843783054671877) (lf 33537319477275) (lf 33537319477275)) (node (lf 16980091067) (lf 7895990184446622285868) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579599) (lf 1135032458745348196) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440925) (lf 8117288053041151606810) (lf 3440925) (lf 3440925))) (node (node (lf 127005875298467) (lf 1144039658134208517) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 8264961095818015064110) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1022418281220735008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 6936804525309719674918) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 990883183661137958) (lf 90119)) (node (lf 8486322024707362447494) (lf 138546787516421) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027399365) (lf 8412553062806469427246) (lf 14027399365) (lf 14027399365)) (node (lf 13282160193960348811304) (lf 1022425977802244128) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1646745) (lf 3359103) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 1026932871938015260) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 9371981916323250487348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 8117234002149041668108) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 963882477960216652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 6493974571253223391252) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025421) (lf 1008908577555300357) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 6715425585324827770924) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621446862) (lf 9372081023002843512934) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244321) (lf 6936768489915630878746) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3473755) (lf 8560280138883256778800) (lf 1204363)) (node (lf 15637749927) (lf 14630469660) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 8412724199592309817390) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 124805710331942) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 117656804573212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071953480082866318) (lf 1135030259721961500) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085556881) (lf 8486421108292781178934) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 6493992581253686394892) (lf 958547) (lf 958547))) (node (node (lf 12147925139) (lf 1026915279751708679) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675685277846) (lf 119860458373196) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029609626) (lf 8412679181188222074958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 7674692292762348781588) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1318945) (lf 112159112429644) (lf 1318945) (lf 1318945)) (node (lf 103366442483872) (lf 9371765739143089799212) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510288929) (lf 1022438071088152588) (lf 6510288929) (lf 6510288929)) (node (lf 3457327) (lf 936833390257618970) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3506535) (lf 8191291220809935880252) (lf 122887)) (node (lf 11745452195) (lf 810743593928343580) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629957) (lf 819754095744565300) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023323630321834) (lf 1022431477239513148) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961593105863934074886) (lf 139647037456412) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 7600977394952135344186) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 936825694213242892) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1135002772535476270) (lf 1677910037) (lf 1677910037)) (node (lf 1515673) (lf 14362214486) (lf 1515673) (lf 1515673)) (node (lf 16980353243) (lf 9371927891819419615318) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 6936723451720333836310) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 1135024762163740677) (lf 12013887651) (lf 12013887651)) (node (lf 15369609413) (lf 9298122878036193493036) (lf 15369609413) (lf 15369609413)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 3178809) (lf 828750298272432160) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335897) (lf 3359091) (lf 999920069864292440) (lf 335897)) (node (lf 90673421238059478307602444) (lf 1008905279020367900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 8265069185507607035956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 124808529117264) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 14630469637) (lf 3288604689) (lf 3288604689)) (node (lf 93089501971846011145191444) (lf 139649654702126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 9371927876426256826426) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 846754799432466446) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 918834388467810358) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418639) (lf 1135026961187209306) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855876) (lf 1135030259721961477) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093574) (lf 9372080991117006307372) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 1130506870898262042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 7231916400593078714404) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 7305757426680649449520) (lf 155659)) (node (lf 3288670247) (lf 139646903238768) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 7600977388355065577518) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1022439171941974048) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1008923970718318620) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 7527109351664846848054) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 5903651734897633214476) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 837764092583575557) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 139650191573046) (lf 34638307680295) (lf 34638307680295)) (node (lf 1549291054346862616) (lf 981896876469731404) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2072701) (lf 8191075026037589147668) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 102263507779642) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705583) (lf 8043591158634331406380) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1022399588180606988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 8560081968405024210970) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8191291218610912624696) (lf 1597587)) (node (lf 12416589993) (lf 917532) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 9371972905825460846638) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056429) (lf 124805710544934) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 126451354222620) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322190992) (lf 8265123229802647207990) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 6936768482219049484300) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 1135001672419213317) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 138552156323916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817037) (lf 9371909873022863589454) (lf 53332555817037) (lf 53332555817037)) (node (lf 140204511707358) (lf 999880487445446676) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1297089471455625232) (lf 1135019265209892940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 8264979109117012951084) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 1022405085873045518) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 8117459189826991996954) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1171591) (lf 3391851) (lf 8560289152679581302844) (lf 1171591)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 7896044232040197341236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 124807723647038) (lf 7584194637) (lf 7584194637))) (node (node (lf 927820697673220230) (lf 11678048302) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170915) (lf 139649520484396) (lf 12148170915) (lf 12148170915)) (node (lf 14832787605) (lf 9371864826031473524794) (lf 14832787605) (lf 14832787605)) (node (lf 7852564533) (lf 666610814337318926) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 963869282075574277) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 125358956118106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 9371954913417183887446) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 6936768487716607623190) (lf 3260681) (lf 3260681))) (node (node (lf 55528357437477) (lf 1008926172224684122) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 981879284283686956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 124804636590102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 8117414157129253093408) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 837769590141796380) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 963869283820683316) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 127558583386200) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 15033491552) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 113261777895476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631447) (lf 9371954898024021098554) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 990869989521604622) (lf 16577781943) (lf 16577781943))) (node (node (lf 102264984453258) (lf 1008906381015384118) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860061) (lf 139653412798566) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862875) (lf 1026943867859796064) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 990874387568328726) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 1144037459580928096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 8043591159733843034158) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 1130517866014703642) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 846766894060372004) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 8191201142220318539824) (lf 1138821)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 8412634127599762243630) (lf 13893214411) (lf 13893214411)) (node (lf 1007725) (lf 1022420480512458788) (lf 1007725) (lf 1007725))) (node (node (lf 10403029131) (lf 1105948) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 1144031961552699420) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 8264979114614571089974) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194609) (lf 8117261023746805940236) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161207443) (lf 918828887084204039) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 9371954907919625748556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104127525053) (lf 8191093040436098662420) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384602653) (lf 1144016568389681157) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685090977) (lf 9371756731943835041836) (lf 12685090977) (lf 12685090977)) (node (lf 53332689952801) (lf 1022408384273760268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 846761396502233114) (lf 3211559) (lf 3211559)))) (node (node (node (lf 172037) (lf 3424613) (lf 936852081955291196) (lf 172037)) (node (lf 3154485291) (lf 810742494416699420) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 9372080992216517935150) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056431) (lf 1022424879364341808) (lf 2056431) (lf 2056431))) (node (node (lf 7527046280383705464964) (lf 7516422149) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 1144052852273938460) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 9298167919530025418806) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 846753699920838668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118207768879251) (lf 810743593928343557) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 123159127523406) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605853) (lf 9371927887421373104206) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523751521) (lf 999880487445659668) (lf 8523751521) (lf 8523751521))) (node (node (lf 123156108083344) (lf 113258624057422) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 918828889500385324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095008) (lf 1022431474152505358) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473717) (lf 8191345245313766752282) (lf 3473717) (lf 3473717)))) (node (node (node (lf 57349) (lf 3539307) (lf 8117504250012521594950) (lf 57349)) (node (lf 26941055082509) (lf 1035923578652311580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9371783757939645825076) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 1022431477776384068) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 112161863598126) (lf 12282388627) (lf 12282388627)) (node (lf 14094467220) (lf 8043744288718243676218) (lf 14094467220) (lf 14094467220)) (node (lf 8523800631) (lf 693632412101591054) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1026919677798285317) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 139652607492186) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 1135024762163953750) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 8191183113528157863958) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 1135026961187028997) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 9298167914032467279916) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307766132901) (lf 124804636803094) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 8117504229121800667168) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 1144014369366392860) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 981883682330198068) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735143) (lf 639588117061419020) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 1089648) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 125356405981236) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1144016568390123578) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510681272) (lf 8191345238716696985614) (lf 16510681272) (lf 16510681272))) (node (node (lf 981886983751221386) (lf 1135007170581987382) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570745373) (lf 6641611587432091074604) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610245099727) (lf 9372081019704308629600) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 6493974574551758274586) (lf 3326231) (lf 3326231))) (node (node (lf 100617059377319) (lf 125351842578437) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286981) (lf 9371756733043346669614) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 1022407286104293408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 999889283538681892) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 990888681219276848) (lf 1138823)) (node (lf 7046897705) (lf 12214255644) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 8486430111093989425198) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1022431475628900388) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 98959536390149) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 119854284357660) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573325) (lf 9371783759039157452854) (lf 123709085573325) (lf 123709085573325)) (node (lf 7583965233) (lf 7674566187574735667212) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 1008900880973791237) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 138550948364346) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 9371981929517390020684) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 7674638249566820237332) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569869) (lf 1008918473160097797) (lf 51131384569869) (lf 51131384569869)) (node (lf 12617973936) (lf 8043600165833586163756) (lf 12617973936) (lf 12617973936)) (node (lf 6510321745) (lf 1022424876948422668) (lf 6510321745) (lf 6510321745)) (node (lf 3457325) (lf 846761398247063578) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3359079) (lf 1044938474622795836) (lf 1220741)) (node (lf 11745468587) (lf 1008900880973791260) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 7896026217641687826484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 1022424879901212728) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 138546786828293) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 112161729380396) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 9371981917422762115126) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 936825693676224524) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 95665028186117) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515701) (lf 139651802185806) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 8265123247394833252438) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 8191048005539336503318) (lf 3326211) (lf 3326211))) (node (node (lf 11476967587) (lf 1008923973335646294) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 927836088755142700) (lf 13758931139) (lf 13758931139)) (node (lf 843875) (lf 1022405086275698708) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 8191102054232423186464) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598023) (lf 3441009) (lf 990906273405534288) (lf 598023)) (node (lf 90671650296583557193433100) (lf 819754091852234780) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784527) (lf 8412634130898297126964) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 1044959921273897028) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 9371909862027747311674) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089207) (lf 8117315068041846112270) (lf 2089207) (lf 2089207))) (node (node (lf 10805780629) (lf 1144013269854748677) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 138553498501216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 9371954915616207143002) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 8191201127926667378710) (lf 3326223) (lf 3326223))) (node (node (lf 6641602578041397330052) (lf 1026943869269082208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 1035922479812231212) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062977070778040484) (lf 1130491477735243802) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 8191345248612301635616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1026922976333217820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 9298167918430513791028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735087) (lf 6493920523659648335884) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571348) (lf 139650057355316) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1108003719927611542) (lf 927853680941187148) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 6936669407425293664276) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521691) (lf 963872580610506757) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399665325) (lf 8043564137036567134252) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 1144039658134306916) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3473693) (lf 8191075029336124031002) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 1144039658604183652) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 9371765740242601426990) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 1022420480244023328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539277) (lf 8117396146029278461990) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155655) (lf 3490127) (lf 6936804530807277813808) (lf 155655)) (node (lf 8486322024707295297670) (lf 138547391594608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 837765195719196718) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1022431475360464928) (lf 15638257893) (lf 15638257893))) (node (node (lf 1646761) (lf 3383707) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 112157702848540) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092016033906830) (lf 1135006070466281524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 8191020978444014092300) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570224147) (lf 810742494416699397) (lf 5570224147) (lf 5570224147)) (node (lf 34638441930791) (lf 123157516910646) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549291054346977304) (lf 9298122895628379537484) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2089211) (lf 6936696429023057936404) (lf 2089211) (lf 2089211))) (node (node (lf 51129237069837) (lf 1008908580038639674) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429913260) (lf 6862999537914772619308) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144036915530088654) (lf 1144052852273938544) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277089) (lf 792718200973688858) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3490139) (lf 846777889176649784) (lf 1335435)) (node (lf 11879653541) (lf 15033171996) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 9298167915131978907694) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 24740957921293) (lf 119852807454725) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071953480082833550) (lf 1144037459110920220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322191048) (lf 918834387058524214) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958515) (lf 6936714439023520940044) (lf 958515) (lf 958515))) (node (node (lf 12147957909) (lf 94565516541957) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675685179542) (lf 123158993305676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224362949183415074970) (lf 8486466157483194499150) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1148555360443678942) (lf 8117414150532183326740) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 53328528777233) (lf 112157702848519) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 7527109346167288709164) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 1022439170599796748) (lf 6510223393) (lf 6510223393)) (node (lf 3522863) (lf 84668301426714) (lf 3522863) (lf 3522863)))) (node (node (node (lf 188423) (lf 3539303) (lf 8560226102284798001212) (lf 188423)) (node (lf 12550791339) (lf 819750793317302300) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 9371765743541136310324) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1130517868296405052) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 11543814188) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8265060181606887161914) (lf 14698569923) (lf 14698569923)) (node (lf 1126035161941164210) (lf 8560226075896518934540) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214797335) (lf 1144009971790233646) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 8412724221582542372950) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1135024762768031830) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 9371909854331165917228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1022408384944848918) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 8191183119025716002848) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 1035926877187244060) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 9298086853637220974644) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906480301) (lf 1022439175163199568) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 14630821978) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 100067638165556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 8412724206189379584058) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 8117414147233648443406) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368996933625331722) (lf 963870384741597238) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913153249393756520526) (lf 1144034160576168026) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293461) (lf 8117459187627968741398) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1135030260326170720) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 6715425586424339398702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 1022424877887946778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293509) (lf 7674638258362913259556) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7674692308155511570480) (lf 286739)) (node (lf 3825541159) (lf 139646433361927) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 7896125293534955274286) (lf 5167996995) (lf 5167996995)) (node (lf 15638241449) (lf 1044959918857977888) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 1026938369496236060) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 7600896327959819272246) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 6493947545257412608012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 837764097616855084) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 112162668904506) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9371927886321861476428) (lf 1794139) (lf 1794139)) (node (lf 8389566557) (lf 6936714443421567451156) (lf 8389566557) (lf 8389566557))) (node (node (lf 51129505521685) (lf 102262098051079) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216672815) (lf 8264952087519248678956) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338137) (lf 1022401787203895308) (lf 6510338137) (lf 6510338137)) (node (lf 3260709) (lf 6936804518712649908250) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3514795) (lf 999900278654959672) (lf 1597603)) (node (lf 15637815465) (lf 16912449564) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 1035923579323858990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 846773493613166640) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 123154362794012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 1144040757645852700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322158224) (lf 981884781841825846) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811091) (lf 792710504392294412) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 1135001673023848492) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511025036863824265240) (lf 139651667968076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555816989) (lf 8265123242996786741326) (lf 53332555816989) (lf 53332555816989)) (node (lf 1148555360443678942) (lf 8191246162823429537812) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10625756950164750401552) (lf 1144026464464650316) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161600707) (lf 837764096207568940) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1022408384407977998) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 8560226083593100328986) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3441003) (lf 999913472794427454) (lf 1237127)) (node (lf 6862972516324592599178) (lf 981880382318559260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 8043618184630142189620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 124808529051710) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842263877932630150) (lf 12080021509) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 98967723868206) (lf 12148170899) (lf 12148170899)) (node (lf 14832672917) (lf 8265069188806141919290) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 7305586271203111387150) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 981883680853491717) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 126458467762266) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520908) (lf 1026938370301657174) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293449) (lf 8191147084731138834454) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 1026940568519524357) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 9371927868729675431980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 1022424877619511318) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391803) (lf 8191237162221244547104) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 981884780365135900) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606508239) (lf 9298122882434240004148) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523751535) (lf 5903597691702104670220) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 15435874309) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 117659824472116) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1026922977138868282) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 891790797451083790) (lf 16577650871) (lf 16577650871))) (node (node (lf 119857170497674) (lf 100063074762757) (lf 119857170497674) (lf 119857170497674)) (node (lf 33538661785629) (lf 16912449648) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162959) (lf 9371972933313251541088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227927) (lf 999881586957287446) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1144037459715145824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 8264952088618760306734) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 1130524463084568602) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 8191201135623248773156) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 8560136023695180660784) (lf 1204357)) (node (lf 7046766629) (lf 1144052852877934716) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 8486421103894734667822) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 124805576114212) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 94560953008133) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 1008926169741606940) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 8412553067204515938358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161873) (lf 6493974566855176880140) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 963864887183458348) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 125356808634426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 8486529206778466173004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105000063196) (lf 747678906165018644) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 33537050976269) (lf 1144016568860000314) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685025441) (lf 6863008545114027376684) (lf 12685025441) (lf 12685025441)) (node (lf 6510338081) (lf 1022413881831981068) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 7231970438291049119770) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3457381) (lf 103359999098940) (lf 303109)) (node (lf 3959791659) (lf 819749693805658140) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114897932) (lf 6863008549512073887796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958091) (lf 1022431476434206768) (lf 1958091) (lf 1958091))) (node (node (lf 918828891447050372) (lf 8926396444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702697) (lf 95669054717996) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 9371954895824997842998) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 7674692288364302270476) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 837765192095219717) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 126457662455886) (lf 12416639157) (lf 12416639157)) (node (lf 53332555702301) (lf 9371954909019137376334) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389533793) (lf 8191345242015231868948) (lf 8389533793) (lf 8389533793))) (node (node (lf 1335331) (lf 1135020364117164037) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 9298077842039919706156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709957996704) (lf 124804099932174) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506485) (lf 8560289133987883630618) (lf 3506485) (lf 3506485)))) (node (node (node (lf 139271) (lf 3285391) (lf 8191291226307494019142) (lf 139271)) (node (lf 33538393350157) (lf 95665028186140) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 7896125296833490157620) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 124807723810884) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 12483354682) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 113261375242286) (lf 12550824099) (lf 12550824099)) (node (lf 120960373522580) (lf 8265105217603160948794) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986798679) (lf 7674566188674247294990) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 98963563118597) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450858) (lf 125359358771296) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825498701915) (lf 8412724223781565628506) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 846759197478977558) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 1135026961791287386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 9371954890327439704108) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 1022439171270885398) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 8191291205416773091360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3375485) (lf 1253509) (lf 1253509)) (node (lf 130304812884109) (lf 963872580610506780) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491847) (lf 9371927873127721943092) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927759) (lf 7674485122781442850828) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 917511) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 126455917625396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 9372080998813587701818) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2015416) (lf 8191029990041315360788) (lf 2015416) (lf 2015416))) (node (node (lf 18143888236565) (lf 918836583665713157) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 6715398563727063498796) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 1035953266137808996) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244315) (lf 6936696432321592819738) (lf 3244315) (lf 3244315))) (node (node (lf 100617059360931) (lf 125353251962980) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028805) (lf 6863008546213539004462) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 1022408385615937568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 6936768496512700645414) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 999895880608235568) (lf 1204359)) (node (lf 11342766245) (lf 13690830876) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 927837188266770478) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 124805576327204) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 100064618266652) (lf 13624270987) (lf 13624270987)) (node (lf 792729753094504590) (lf 1144034160575987740) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573321) (lf 7600977392753112088630) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225344864161882050265136) (lf 720652912099065868) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83417800140907063963435012) (lf 1008900883457245228) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 139650460008506) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1144026463994773580) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800687) (lf 8191147083631627206676) (lf 8523800687) (lf 8523800687))) (node (node (lf 85837127663781805736280076) (lf 1008918475643289676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12617973920) (lf 8264961094718503436332) (lf 12617973920) (lf 12617973920)) (node (lf 6510321697) (lf 1022425976460066828) (lf 6510321697) (lf 6510321697)) (node (lf 3506477) (lf 8117414153830718210074) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1351813) (lf 3408231) (lf 891816086218522684) (lf 1351813)) (node (lf 11611234467) (lf 1035922479140667420) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 8043600170231632674868) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 124807186726972) (lf 2056395) (lf 2056395))) (node (node (lf 9961448974183116652550) (lf 138547391594524) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 797232803100295312) (lf 113261241024556) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728659) (lf 1135007169977909302) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 76971720032268) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 95666438012974) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622761) (lf 119861129461846) (lf 12416622761) (lf 12416622761)) (node (lf 123709890977997) (lf 8412697199984778100822) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 8191075027137100775446) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 1026938369496236037) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 8265105209906579554348) (lf 13758963909) (lf 13758963909)) (node (lf 1876195) (lf 1022420479438716948) (lf 1876195) (lf 1876195)) (node (lf 3473719) (lf 6936768493214165762080) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204817) (lf 3457393) (lf 999913472794493008) (lf 204817)) (node (lf 90673421238059478307651620) (lf 837768490630152220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 8486421107193269551156) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 1022431477910601798) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 14362001413) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 126455514972206) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 8265123232001670463546) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023655) (lf 6936768483318561112078) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 1144013270325116980) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 139653010145376) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909938767) (lf 8486529214475047567450) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 990874387568115734) (lf 3178773) (lf 3178773))) (node (node (lf 8412490009117514285188) (lf 123152819290117) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 9371981911925203976236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044961022799544484) (lf 1022407285701640218) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424579) (lf 6936723459416915230756) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 102262098051100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 9371954894725486215220) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 6936642381429482881036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 102266795671606) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568553853078) (lf 9371873843126332932172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 15944730714125) (lf 963872583764852794) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 8264925065921484406828) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008928926708973774) (lf 9372081021903331885156) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 6936714446720102334490) (lf 3490077) (lf 3490077))) (node (node (lf 6715398561535624495238) (lf 1144039658738401380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 7527109347266800336942) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1130506871300915232) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 846767993571999782) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286727) (lf 3244369) (lf 846773491130138672) (lf 286727)) (node (lf 1384489) (lf 138547525812336) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 9297996778346138517550) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 124805307891744) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767374980) (lf 3408255) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 1144026463994478620) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1144013269855240244) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6936651388628737638412) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 810742499852582956) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 12214730806) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549287205854838808) (lf 9371909871923351961676) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056411) (lf 7674566191972782178324) (lf 2056411) (lf 2056411))) (node (node (lf 51131384569883) (lf 1026922976333217797) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638576148527) (lf 7527082324569524437036) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1022395190134030348) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 7674638252865355120666) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3539291) (lf 990893079265787960) (lf 1597579)) (node (lf 12416524453) (lf 15301640220) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 123151744991237) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 125351842578460) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 9371864823832450269238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 6936723446222775697420) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 94566926385196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 126457528238156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 963883577471844430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204511772910) (lf 8191201126827155750932) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1297054836503805968) (lf 112159246647372) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97322144410151951708749891) (lf 7896044227642150830124) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025212113) (lf 1044959917515800588) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 990876586591371290) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3228009) (lf 990895278289256508) (lf 319495)) (node (lf 11745452171) (lf 918829986595848220) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 7527109350565335220276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 124807186939964) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198713999) (lf 11543085063) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282405043) (lf 11543642156) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 8412634134196832010298) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 999876089399148556) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 837768490630152197) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980386013) (lf 1008923971792142422) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 8117315072439892623382) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1144031962022789206) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8265123224305089069100) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 1022413882503069718) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 7674692299359418548256) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 98963563118620) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945543) (lf 8043744285419708792884) (lf 122609573945543) (lf 122609573945543)) (node (lf 1135037413527748780) (lf 124809334456408) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436219409) (lf 14630838362) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 102266661453876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1008908578629353530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 8191201123528620867598) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868947) (lf 981884783251111990) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064438813) (lf 15435956326) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195735) (lf 9372081016405773746266) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326229) (lf 8191246163922941165590) (lf 3326229) (lf 3326229))) (node (node (lf 56628540153895) (lf 1135030260460388448) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 6862999539014284247086) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 8191147092427720228900) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 846773492874969136) (lf 548899)) (node (lf 7046766631) (lf 139647037456496) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 8043699246124900122670) (lf 6107537483) (lf 6107537483)) (node (lf 1049465172316979368) (lf 1022408385884373028) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1035945568885194780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 7896044233139708969014) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 6936669403027247153164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 918828887084204037) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 8412724216084984234060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389500989) (lf 7231862348601457147924) (lf 8389500989) (lf 8389500989))) (node (node (lf 33537319477261) (lf 1135009369000722437) (lf 33537319477261) (lf 33537319477261)) (node (lf 1432179320012849198) (lf 8486313016404165951532) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690018337) (lf 1022405085738827788) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309861) (lf 828746997992718362) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 882808885621538876) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 17046683676) (lf 15637881001) (lf 15637881001)) (node (lf 100344237589254090412032012) (lf 9371981913024715604014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941675) (lf 1022420481317765168) (lf 1941675) (lf 1941675))) (node (node (lf 774698310208405636) (lf 125351036682245) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914795094032) (lf 138546787516444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008921229187940496) (lf 9371927874227233570870) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 1144008872278605868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445192728) (lf 117661569302606) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718605901) (lf 8412697195586731589710) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523849841) (lf 8191291198819703324692) (lf 8523849841) (lf 8523849841))) (node (node (lf 15100813465) (lf 1144026464598868044) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 1022413881966198798) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 990876586591584282) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3457387) (lf 122052099637310) (lf 1368199)) (node (lf 1417261) (lf 1008901980485435420) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8264979113515059462196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 138002668585022) (lf 8389501029) (lf 8389501029))) (node (node (lf 927837190414786694) (lf 12080685108) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550856883) (lf 100067235512366) (lf 12550856883) (lf 12550856883)) (node (lf 14765670596) (lf 927843785336537146) (lf 14765670596) (lf 14765670596)) (node (lf 8523800679) (lf 8191029986742780477454) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1008905279020367877) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 14630649946) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 9371972927815693402198) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 6936804516513626652694) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 119854284357637) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 8486511174787770613804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 1022425977131155478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 8191246169420499304480) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 1008906378532012060) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 9371909858729212428340) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 6124958620587021942796) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 15436144742) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 119858847760436) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 9371972912422530613306) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798329) (lf 8117459183229922230286) (lf 16577798329) (lf 16577798329))) (node (node (lf 119859250946194) (lf 100064484524086) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570810925) (lf 17046683760) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 9371981940512506298464) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277079) (lf 8191345243114743496726) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 1035953267547095140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 810743597954924590) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 1022439171539320858) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 999889283538468900) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 891809487940730928) (lf 1335429)) (node (lf 3825606697) (lf 11677319196) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 918829989012013102) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 1022424878559035428) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 95666437472284) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 1026940568519524380) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461298454544) (lf 837769593765707830) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584161841) (lf 6936696424625011425292) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161240211) (lf 981879282806915077) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 126456320278586) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 1026932872743518284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105000063164) (lf 6936768486617095995412) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 51129237020685) (lf 981896874993221637) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416589985) (lf 7527091331768779194412) (lf 12416589985) (lf 12416589985)) (node (lf 53332555800657) (lf 1022420478901846028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375405) (lf 7305757414586021543962) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3506533) (lf 990895278289043516) (lf 565253)) (node (lf 3959808043) (lf 963864884028997660) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 7527091336166825705524) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 124806381633584) (lf 1958059) (lf 1958059))) (node (node (lf 918828891648401540) (lf 7516422151) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 98967589650476) (lf 11879702673) (lf 11879702673)) (node (lf 1761491) (lf 1026920778115612726) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 8117414146134136815628) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 1008901980485435397) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 13825343566) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 1026933972255146062) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 6936669408524805292054) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 1144027563976278094) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 9371864818334892130348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709823778976) (lf 1022439170734014478) (lf 123709823778976) (lf 123709823778976)) (node (lf 3522869) (lf 6936714450018637217824) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3375473) (lf 990900775847395398) (lf 204807)) (node (lf 33538124849165) (lf 1135002771930857500) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 8043699249423435006004) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 1022438074846249028) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 13691314252) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 117659421818926) (lf 12550824083) (lf 12550824083)) (node (lf 14765555860) (lf 8412679170193105797178) (lf 14765555860) (lf 14765555860)) (node (lf 7986798647) (lf 8191093037137563779086) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 98964972896308) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450842) (lf 126458870415456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001999) (lf 1008926170815397978) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 7305757412386998288406) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 1144034161046044762) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 1026915280557473836) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 1130525562327777302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309887) (lf 990879885126467616) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1384581) (lf 3391869) (lf 1384581) (lf 1384581)) (node (lf 6936768500368374268044) (lf 981886979388424220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439662223) (lf 8412724202890844700724) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 5682263784414951669772) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 1106032) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 12080513076) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 8412643151291691417676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16510681272) (lf 5903651739295679725588) (lf 16510681272) (lf 16510681272))) (node (node (lf 18143888236557) (lf 918836587491065914) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 6862972516317008347180) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612367) (lf 9371981942711529554020) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 7674566195271317061658) (lf 3375389) (lf 3375389))) (node (node (lf 127005338427555) (lf 125351842578439) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 8043600166933097791534) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1022413883174158368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8117360117232259432486) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 882802289893998640) (lf 1335431)) (node (lf 11879653543) (lf 13825064988) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 963865985285799982) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 1022439172210409508) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 102258473926661) (lf 11476885643) (lf 11476885643)) (node (lf 1071953480082866342) (lf 1026943867054456860) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085573265) (lf 8265060179407863906358) (lf 123709085573265) (lf 123709085573265)) (node (lf 974965) (lf 8117288045344570212364) (lf 974965) (lf 974965))) (node (node (lf 10182728842672787832836) (lf 1026915279751708677) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828762948696850582) (lf 113263388508236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675210) (lf 8043744299713359953998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523735103) (lf 8560081965106489327636) (lf 8523735103) (lf 8523735103))) (node (node (lf 85837127663780156267462668) (lf 1026932871938015237) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12617908384) (lf 8486322023603420708908) (lf 12617908384) (lf 12617908384)) (node (lf 6510288977) (lf 1022431474018287628) (lf 6510288977) (lf 6510288977)) (node (lf 3522861) (lf 8191201130125690634266) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1613957) (lf 3424615) (lf 8191246184813662093372) (lf 1613957)) (node (lf 12550774955) (lf 94565516541980) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 8264961099116549947444) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 1022424880169648188) (lf 2056363) (lf 2056363))) (node (node (lf 9961593089371192508422) (lf 138547525812252) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1144014369366868022) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 990868890009976844) (lf 1859795) (lf 1859795))) (node (node (lf 963870386017198214) (lf 95665028186119) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 981902374027870294) (lf 139103322218715) (lf 139103322218715)) (node (lf 3514795) (lf 6936714444521079078934) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 117655261069317) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 8486466138791496826924) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1022424877485293588) (lf 1892579) (lf 1892579)) (node (lf 3506487) (lf 8191147090228696973344) (lf 3506487) (lf 3506487)))) (node (node (node (lf 335889) (lf 3482023) (lf 8191345275000580702288) (lf 335889)) (node (lf 90673421238059478307651596) (lf 918833285130780700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 918833287546896436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 124807858028614) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 14362386518) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 11677859886) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 981886980865081402) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023639) (lf 792711603903922190) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 837769590141796357) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1026940569324912730) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 999881586957074454) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 123154228707424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1135001672419770412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062975421309026468) (lf 846761398985261082) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178821) (lf 8191102056431446442020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 3506557) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1144016568389681180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 9371972909123995729972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 17046683653) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 112162400469046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 8265105227498765598796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 8117261028144852451348) (lf 1007707) (lf 1007707))) (node (node (lf 33537051025429) (lf 981886979388424197) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058221) (lf 783720900679024684) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479638) (lf 1135033558256975974) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522845) (lf 8191093043734633545754) (lf 3522845) (lf 3522845))) (node (node (lf 8486285992611741450374) (lf 126452763590758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 7896044228741662457902) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 124805307678752) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408207) (lf 8117414160427787976742) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p27265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c27b84f9075a0f7a8c4c4b709a5461e0ba81891d25461626486c4a30712e43625181809a013c193517f803600740b6430186760c028bdc5bb0cee1b5c8bd517d8dc2458a8bdc1e90bcd1f2e01d803f09ad1d0e3a187caa2f316e441787af0b960b942fe83290de53fa68ba8efa9ee73fa479f83091fb91ece3d9879b90be1e6a781c17d1bb13a567b98f0302fa3a5283cc23720f145de259855f0a21200e42f8802a2eb45cc74b817d1ee945ce0ba81891d1d45c60f2829ea2bf00ec01e915ea2df0b64362516d8e0208dc1c38348a2d70b9441ac83510be1eca8b4c83310de1e628b3c7a30fa1429685286b2a2cb15b42da516386720c828b0c6df0de120fe41f886f1001457e19d82fc900f217c41a474990da1d240344497892e201c034514d80d245340e85155a2aa1bd28aec8110ed321c43b4515b9082208a8aac15f22a9219643c88650d651d7e439875e9a832e4c1b28bae9a770fcc2854d358f0606b2699c0ff025934ae69985510aa615546954d339a6634d42ae8d4a9a67157c2b08d209a5b34b42b18d3a8aaf350c2ab8d329a3f15642ad8d1e8f7721bc3dd4d318d96219e43788670d65205643688148eab21c43aa4d299a6234a46a04d318abe158c69851598d9e19cc27d84f90a9e0f1c39191150bc9455e42087d08ea321cc3a8515581ee021a8a9c36906ca241a8a8c0f9010d453e2aa8d3ca29b1e243a347b98f9a1ee24fec50b0e9701a43a58816900f1d2443688068f1721b43c5482593f627f404341718da2157c2598511104a20b43e9888d069a1874391416f82e2008c0b74d298ac234a28a5c3270642043c0ac813aa2930eb41d484ce882b0b5c16a8414a1671c1485947d58faa1f6c41351478e0a1b8c33f8726a1f71c1c87d50f98e0643e289ad1350e4d2036437880ca0cf12e4833484b8cde122c312884b08bd20164168804a1631c040b18531216145163ed87d4a2871ef4420c85f10811186380838908c1450625985510a1d1ff644287fca20716ec881513f81da032a89ec6390d7e149289dc3c90bc90eee16a84cf077600ba889c709222544662028086a0df105c25c85410a4941b6384906d06b641bc16a82d7223144e63c291378e9601a2836c7090c820924125906c8f8f21b43e3484b909621e43ff481990321f2641587c88e871d0c3cb51358d720d52899c54706f244ca427c84f0c4944ce3848718a26314fc38c44198e121b0c16a82d70832149a43bc4c5005d1cf639e887686b31c241228358a25f0914321512d8786111a895c4b709f12076442881ca25301fc04181b2a24f0f6c8355125821e0502891c709059e0d5227ec4bb097a00ba1aec70906b913de27e86b709ed17a62dd85e88e4b1b943925121844608742ed511f8b7e170c0ff48498e86212431247a18c4a0a3c42588790f4144763fc882d0f39446e38483588e7f1cfc412481f90f2207a88cc41f0833107401744158832105401744ab8956207a88bc02b02d944568848888a2270b3c1ae51118b82170c01747f790be1fda87ad0f50865443e33290d2a21b16f432d85daa217091415147a58b7a197c86947418e821e92884c86f107d441e11b828ea20b08cc155828ea0e741cc3125103879217a2880c6251046217c42750ff8c6e18cc1aa5095a12a1c8a230c2c506910a161428460a1fb08dc1628350a1f7150c38a50f98a8e1c5287bc50f086243d640e88850fe543ce40e888510e91e8e42f87a2a1e307f43418200a1df013c0fe8683217d43b637083390ded1d2e42a874aa1d70ea41ef50e9807a08740dc81de815f00e413680aea1cf1d7c4398780a1cb12fc29050e3821a042c36250e185920d5286fc2c7064541ae375906a88d30ffc23484a8a1bb00ec0ae8086a1b716fc2f88642a1b306e40ee50d780a20eac20983dc847b013c11d823d03fd43560df824ca1a71c2411f8642a1a3042409350cf842e0caa866c10902ba049a865c0510802021a864c5bf0e0a1b8c36250c782120bd409350c5a18602c43328278a18700e4057478990e61e2285ec04f217942fe10e90bea1830e5c1c99006a17f013c0dc8200a17b080400b8086a177013c10f82028fd321c43f450b98e0a1b6c85950b78942021a85ac6fb0f961f4c3a1873f10ea209428885130d46185438850b38d0e1c9a848c701081e058c84887430f962074858c34f0d621452848c7770fe642440ce50af8e06196c38b50ad86820d0c04350ab86720e72854c407010d429e30886170d660d24852c86710de1f3a851c4b90a76420e3838569210542863cc87f520f6188c219507f8a861c1c38a862d20fd427e36f84f4a13b22143e5509b8e0e12e428f44ab8e7a221a252c4a500fe12aa263c4c70a4d42668178eb3084e40ca84bc709047e0ddc1ac507b8cb241ea84ad07d069941de2dc86cb0ca641da849c70906f21c5c3178354a1231694218508f86661b8437a508d8e06198c1c18716a1170b2417f45d98b7a1762844c6ed0d89421e19d82faa10b1c1c25f85732107106c28f50818b7a0f0c2ef507f8972149283ec8870f9b21e43e6507b814e098283cc2c3069141de0e785cea0eb1894443907390f2212a395c7050e5541c6162834e91072214441506f8a4a1b0c1ad506d8a4a131e26284c7005d41ae2df868303f617ea834c6e70e59419e2a1851ea0cb155c20583c908bd) (q (ReplayFast.packedGroup 6 0x76a90fc6dd243b1814378521b8372176a8e0c3a907b915262a491c0a433181c37840c5848e03141515217878a133a90ac5470e310ece3f083b283830704909c22303f948460e081fca41f46b41e284d302ba0bbe87182ef024d483636284fb022247b2905c6db0e5148261b88710a40f0ec43ec8068a40b1b6c37852038cb61c52900c4010de147fe30586f0877f19741df85d8a3fb150c38c51fb90ca221a8f9c6df010a020c03f91f2a3f31cfc35951f78cb617628fac099019147ce37890cb080a12dc26984fb020e04e28f8d1e30de147be08791ed82b204e28f5c49f0b69462e36f918b02b204e48b991e980560f7a8f3c6df0e5147960d890aca3c708bc30751e185460a941218200a3bf057409351dd848a0d528edd1cd0a25476634291aaa3af183c37851d5839e43da8e9c5fd0de1474687181268e8f1d1c3d682aea39f126c2a285b6a39b43cc38851cb897215048e4c3c3099d471e30786f8a38b1da439d51c3896e133a896c49b082619742a2912ca383198438a51bf8132032a8dec2b7056a021a8ddc52b081e214a84dc54121354676295919ca3731a1c39551b78cba0f0c2ec51b5a3060e6a439c48910e546ce32d90f8a36303bc06751af8cc21c5a392c6850e4946b6330854b0e29469e259852f233b103c287518f8a7a147a8c3c53b0a3d460e116860ea2f3189c39342bb8822143a15cc2bb0572021a8bbc10f027145ce27b84f5098604e28b1c567097e147a8acc64f0e21452e36d91418d0a1cb289dc233106544d611686f888fb18d423e513187520f82882c6db0de943f63428726a1ef1b2c8bc50c78dfa45621ddc2d70775424629890909097102c42550c58dfe43da858c04b234d429e2de918ea0f3103c8585071a302452a0b8c70102e1131e38384c6a0cb00e486246138c26429a699c6d522752216383913090f31c1489a48738cea4192438c5bb233921be35b86f490db1c1c8c1486b831a461a434c18b22e5218e380907890bf0114699485d859e458a42ac6fd22ed214e37f914090a319c4882484f870e43f2423c15d218d0d36380834c8b9316e42e4411d806604722f2c5bb0bc9074e01a81d283ab00d40ea41d1806a07421d9c03707650ec601b83b0876b00dc1da40ad806202b2054c031015102ae01880aa825f0114097412d808a04b2095c045025504860198120817b010c05e40c18086030205fc043017d030e02180c283db011c0f641ef808e07ba0f5c04703d50ede01b83b683e3011c0f8411f8066047a41dc70120e10f3602483cc879f01241e743cb80920f2a1e8c04907a1179e2dd85e6906321e441847dd910a1f72416c88510751ce642a87388fc721543f1478d90aa1e323a9c8550ea51eae42a87aa8eb321543ac47ed90aa1fb23edc86d108d1db6436876c8ec321b43b047c18fb61f023dbc7db0f6d1e7e3ed879e8eff1f6c3bf480f905a203a3fcc82d0ff11df6416877c9067217c427482b90be21721d3c86f074d1ec643787b08fcf21bc41947d98fb21f9a40dc7d91035202e3ec880a8fe31f643f847d790561f5a3d6c82b0f591e5641587948f1f20ac3c7473790e61cda3f0c8730fc11e4643887908d6721ac359484d90d21aca3eec8630d65189642986248e9f2144312474d909a18921d3c7dd074d01a63a780688e8f1d3403447458e8e01a239dc74500d1004639d80108e731ce400847378e6e004284ac38b0cf61bf40b1823721290d26380834886a31c041a8434b8e020d2a1a7c701069d1c4637d87108e471bf439145138dfe144a28bc6ff0a2d143e37f850e8a231bfc28845158dfe14522e5c5b90b9517362dc85cc8b9f16e42e743ab80a20eaa8ccc04b233144fe025913e8e4b1c1439250ef843a43ba878c04f21e102be07980aea24316f489050eb80a243aa892c04d2249439638390e4a1c31c2487050d9843a4362866c03b2199434601d90d083fb013c0fe41ff809e07fa100c04f04010816027820487c301441f043e580a20f921efc05107bd0f7602883dc87c701441f147298e0a1ca2393c7050e4d1cb6382872ca0d31c148344203809e080a0eec03d03b9148e38385228a431c1c29045278e0e149a28fc7070a3d14963838524a0cf1c1c83347198e061c6205ac039016902c601c80b0838b170c0e241278076049a066c04b0199034602580d08bf716fc2fd413b809a04ea09ec04d027905060268140827f013409f40cf8096033a064c04b0191032e02580ca816700e405940b7807202da09cc04d0271176e2de85da8bbb16f42ee45f98b7e17e22fbc5bf0bed17d62df85f483b700f40ed41e3807a078a0efc03d03bd078601e81e0878b00fc1e243558e120d521abc70906ad0d6e384835a8bbf16f42ef47178e061c5a38ac7030e29338637d8ce09acf1bec6b3506f8e0e41ba89ec7072279447e027911ea35318ac31391a8a3571c148d4c6db0e4d469e064809b234b027432151a38a3205ba1d6c3e10b820eb436251a18c76092c12486c509831304261802ea08341047e3859f1f9141062d285a32081028e31d8639014644428cfcff5200a0c247a5519d8ce6179a1d5c3ab07bd466e35a86f0a333027406551978096013c1504ce18dfe1c0467051959672158c5a251938ca6073c12e4d678dfe1bf46b3518ba316464602884f6a31f170c31d81df04f5463636f86f4a317) (ReplayFast.packedGroup 6 0x18bc15153618fda205a9afc65f0bb113ce3f1881689db13b427986c4a6bb0884100535b8bde17cc37853598372076a9abc0f321853a9e1468ff49d0f3a9c1878e86a6ab0b541248354a6a7056c09352138bf6484c2fa53518bbe08a42ec534f9efa3a940be8f0c9fbb199413f4f3f9fd63f741878f3e803300641dd534d81f203ec1cf4fed9d723fb41299012a69703ac8fa48778c82092443b851ea693105c29e852288331b0c20c44c78c82092412584c6a68f00a40ef53458b7e1ba4906534389a61114268534186fa1c5a8e6d1a70a5e4732699c5bb1a654cfe34a845ea67b056409f533b8ad6482a20cc527083e106269ac7491a694a9637092a4a673197c13e53378126446a891c37922454cd61d785c8a54b1c2495250e58ace4392999c567231d4cc606f82ad01521d443d3532f90921e5a426c83310994cb62b8914aa653172421692938ff220da90ec56b0e5947ce11481e2949f133c26b86b7097a29268ef86f4862f0c5c5278a4914a21b1c3658a57148646a62a390fd87021c62529c6b709761bc4526c405078929265248a570cb60c5c87c8a4e9497181437b4a4994aa1b24521926d0e5e296244bc3af08590c5e18b8a570e6a295218bd32914b246a418b929314850c5e9948a590db643ec526831721fa292218bd1ad148e103c9948a590db61b2c528921d14a616f438286a3112e12242a98675233a208c401932d08be292c1e3918d096e13ec362831723e54cb69948a590db61b2c52891ad243a291c4398a52a65708d41a453298e662952518c23514614c9e0dc81fca64b1ae417c53238d6e49aa990c5d509a54c7e0ec865f04f14c762ff85c8a6370cd486f52118c1248442fd5319851a07aa95ec2df03a1435e1f083dd21ae4af298bc13d262b044c08886c4a627024407490c301624b7406484130d124a223adc7f10eb54c46341829ea4f703fc0904451a4f6183a224c4510c5a112297fc2d504920d6a195c11d06561f243b247e587d20e9408f92ff07611e3e3c787e4a61f178c0f645db8cbe176a986c79103d60a0c064530b8062038439d530982be03ac88c5307880e12ba982c10102ea047a981c7f10ee5120e1d283b088fb11f42414f67809201147b3530181f612ba84dc41721351136313863508994a263329288a5ff1f643b352fd87de1d2297dc2c725a94be63738728a5ef1bac34181fb0bed4bd6316864104f10c9621b84410c850c7e19286b9063d4bce0a780ff09c204ba3b0c14301fe047c3b080bea5e311ac06652ef908221323b0c7610ead4bb608a86c48017047400580a8a5d701f430752e98bde183a973c31b062e1b12972c46b01de12a2971c10102fa047a414c75910514b8630283c4a5bf119c27783dc8eeb024c058476d813e05b2060c08b018105960818165025a1db43ba52dd812203a406552db81ea02c296cc22503bd4b5e11381dca5ab1b841905119807e4462969c4bf09f14b4604780bea03f0fdc1f8901e9cd7397c71585e31cd5130626084f8a2630ff489852cf836e0742135c26b03b9453e6a7914f1a89422638482cf21114b3611f911aa597029c0d052c98dc221b2889c24522254b1e3988aaea58b03c405b52c38dba1bd2960c157027d4afe07580cea57b1a0432152bb813205b295cc0e9016d4ade33d87228ffb1ff43f952a7859e4a9c95452b586ae446c35c86370e4d4ace2078432a55f44dc95752b198f235ac0e78bd0a55f205c28352ad821e04ea955cccf09123322954c6e70e4d4a9e31b835ca54b0b3c36252a38d021ba41ed85f4a5430de416783550c5e1c5a94fc1cf0d96172a94ec62306a14a6e1b28862a5331b84942529786ee48da923c379248e1c5a94ac6e721654a4e1c08716a5231b9c942528f8672463292ed25d069d4a36163833505f14a2e11d82a2a51308ec3215287839e0b92942c3390de9483625b86c4a3e712dc37291f3231a1b049065283878e13ea927c4110cfa118a8f9c6db096e47cc8c686c521921bc42de91e290130dac0b1924e8f5b1eb440450ff8e521cac35c90fea5031ba4362527f8c3e143a931c6c90cae498a8c5d18d24be462a93ec091005d49ee36e85fa985b19ec616417182c605c293cc6dd24d549de1ba927586760e72939c2b1073d49c636f926aa4131b24904526f896e13ea936c6db24d5494e1629252a39b19548e6526b86761bd2934c6372451354636b86d91aa1499e5b7873116b149960aa8138a2871b5c0f4917b22860c42931c36f0e2149862dd86d710cd497e03c91f2a4bb188c289513b8cfa44ea92dc24b223549662fe85f6a4af10442078cfaa4ab091491451398fba21d20d3d139034d494e1608c50a4a3190413e524fa16a0d2a926d24d190a0d8c678524d86e20dac628524b8442080a924c07d010206ca923c6270c5e21e2922d24506e20db45ef5245990a0dcc5c85243896e1342920c4e120b148fe03d84aea47b055c09c523b8cbe177a91cc23506990eee25c906f0a8205a41dd5237847e0d5291ac2c90d8948ce11f9228a463092412584fca45f0254861522d82be021a8c7c417231d17e636e85f8a4571df40ce522986ea4382913d0670c5a43ea912c6e30cfe1cb290dc02505b117e630285f8a2431cfc28845f98bea17e431386832242486c0fe52238972133a910c6dd0c0a196c85786f30bb60e0c1c08341037a))) (q (q (ReplayFast.packedGroup 6 0x502475550e78092011c80594311fe9435e0ec8f4b021e3e0c78b900f0fb303940ba814b01fa1f6219fcf1703b23d2c0878f8302ea052c18e80fd01a60cfc806900f0fb31684873433f81a6043c7c181750296018c07e80ef1dba010c9e5431d9c5e38c4a1e831d201107667178e31287a40240ec831d87e6403a166c11725d907667188e2f063a402ca1e900908023c5c014900f067e17140ec81db059a174c2e28401028601140198063004600ac7178e310fb20edc3f088130e8a4bc413380b121ae136428352f19d5609f407080d5047640349788edc8fb310040228063004610840588eab084e4034254846708d6404c76e858d09be03543a542cd82860114019806301fa007406980692796206c3ec83b7059a3ef40c48eab01ea40342d0850a859b01ec39280f91d56109c80641d9867e171478b8e311c5e0c74805943d2012050c022803300c6008c00a82db059a076493d82fb0ec61f8c89b83b701a6108486580b302be3aac06e8fbc867f0c748058f170286011401980630052077c16d82cd24f61d8c89b82fb002a034c8658029067e077aa1ec023003a005401485d509fa077c16682fb28771bbc362431d9e2e050c022803300c603f4011801d002a00a4015831d201e50cc80484050baa4fc427e81df05b6048426893430ec610e4755913701c24032a19c14301fa00a41d2932124f60b6c0ef85c5076a4c143ef532181fa1d74982c76927cd0c761f6900e843704bc103d303079d019e0a1804500c6008c2038405201a402498584831d55018e0319005043640541068ff5040e00a47178e3100ce438c2f686e10401019e0318067059a0bea033c01d002a00a401184fd00c6401410d901504263f84103806680c7018c80a8029040e0ce41078ff504020bb636e86f080c7007400a8029004613f419c82071c5e38c4a198f1700c6402ca188ff504123f8403386ef05d9019e99081de80c7007400a8029004613f418e8f4b0236403c27084d3201e046c00e80150052008c27e806700c603f47178e310dde141c26886c5102604543af8f83023e4c14a0f8fbca873138428354378ece50d640d8506a8671bbc87144f389e6140aa18c5ef0401163e2d0858f201a404c1ff846707b950be0fe8ff4a85b10041f0542b83b64d7c0ef541f82fa3aac0788445888a02c218ece2f1c62507c18e900506364c5218ed41f1c5e38c41068ff5063a4c52a11c01d002a100c8a8541fa83e40140ac9422a8530ec47558421284f03c4058542589b204faa11c13f1c5e38c4a10c6df2629507e10380291c5e38c4106821b1fea405410085ed2629507607890c2a837032c76e54198842109ca0bc0b11d5550561008ff4a827038421380aaa8230fac1e5540f845e021aa06c4b90a49502e06a80bea8134c4c76e5407812203a40585405887a02c2290c4b90a41240e4818901010d500e0499064a5fb012497e5401802a007404353ff8026006c04342ed85da1b12005c75100154ff6432883d0bd1481e02483a5240d4fee17681dea7f30bcc8ef530582964c129fbc117097205ca9fac2f32199025e04a80970c854fce01981ad0f021e0c3af8749000a047a40cc50b10320cc29f8c5d507894fbe22d80bea6b308749ac53ed88ae02fa9e5c03327954fae019814f07ee4f2a1e6c3a50bc60f329f4c0e921851c9601c80f1010d11ce2bc8724852f11cc23c864285270a4c14b864289070f9c03f87df0906108405853e789c204b2131c2530159096e12d861704c50eae20085ef07554f962d481b28f2b1e540f744eb89d6044c09d53e388ee0f729f0c09b05260332873c1a921ce047a854c0fb21514f7e14a81ff004a03329eec03707e644da434c8691cee05e473e53c7a78e063c0bc8d8ca7b709e413f80f301614f66418883ca7af02648885371a76a4dc296cc63b25b14f5619a93a4a7a7035c6d952d984fe4b6413e53d18d7e0ebc26953cf828603fc09553cd85c24b3a9e5d1370ec6047a9e4c0e9012203229e3cde102ee365a9e2c03d007209fa9e1c0dd278302340544de79c8205e46f352d98b7a170c96c53bf81ce03646d953bd8a960f129ddc43f01614ee601b80351c2d45360db914c9b7b36f40c581791b7136f66de81751bc14ede06e80e51b3d002e3af800aa76b006c03580b085eb0bd49d24dad808e010c6d653b381220332734ce691c0e382c2c58e049cd339a4731858f1cc939a62d085931cd14ec670081751bc94ebe41987d1069d4eb63be87d2a75704b48ae8502a75343440369372a74f05540838126a74b16f42e19378a74742743d753a1804602c29cfc5c71c014e760a2812ca71f1ad435f85bf0b8213ec27c846707bd4e369c6938ea7370d3c3118514a73316f42e1822903bd4e5e9c88e00a72b11bc96e53938aa212cc28853918b4a394a9c7ce050b3e381a9c6c5a30b4a398a9c5c40307894e261848dc2a6e700ec9b953878d6a1b041915385880603d421e84aea70716f42df807100de183a9c0c201053d4dfe42d869ca6fb43a414f44a781ea129a9bdc6b5080e1bc2900c6b524014de611381dea6ef1b2c2e382e49a5b1c6c6958d2ca6eb398473484e11ba94dce0849371812644429b7c5bd0b7e4db604180810c1d4dae413914506954da62088512a6cf157c2aa8cd499a7334c2ac8cdc8e971d2c2815365865e206428353638c4e) (ReplayFast.packedGroup 6 0x114c23783cb09ba404a12cc0d3014a008c12c813328020ffc1e9900d01960cfa12cc0a5021e3e0c08b8f1701fa38bc7188259023e4b8c0ec8eab26260ffc1d3425981a602940339015201e0fec08b801d002a00ac3b3881b04b240241fe808702ae3ef42c7850a84b302940878f83201e3c5c01582591f7a1f6406b900d1dba0ffc23583dc84b31d9c40d802b014a096480980d3201e045c0ab940107fe40342c58d3a84b313bc1e840a580ce405480783fb022e3c5c03180fd00563d2c02280a52796096426c84df09c2404c80583d1881a0ffc80680e101b63aac76e847725b909661fd81a5a86e047a060c5e10bc65052052cf4b008a019c80a900f07f6045c78b803300c603f40148259201613840d28fbd086e402405280d301e203ac07c92fd0e763aac76e900d0eae1fa43b4845701820f4409782830bc60c0ca174437a01e1384033901507f6045c78b83a528663f842e38281876a1f844098506814b3c5c01180a5201a100ca028eab032e0a0480840a580ce405480781171e2e008c21b808309da3aac22280a5202113b60339015201e01141fd81171e2e00cc03180e1255d10de1fd8063086d069680a900f07f6069212ccf4b0046096403f83ff07fa4034804941908ce403c78b804500ce40541fd81170066018c01491370e8a1d8c3f0927b096b0edc16d85c50b8e077c7f04437808a00cc21b84b51f7910de0728436896b011401984670e96161c0d944679c5e38c421cc0e1065b036c97641a58066018c0118175031206340d28f831d564044806832d086f16843a5425984b213647a58067202a403c1fd811701fa04b4a1a8772814b01140339015201e0fec08b8f170066018c07e8023003a00a47178e31032e3aac989872501e23b7486180b10a0e204440b8769226e04bc06d8303014a403487881fd086e4a2212ccf4b04b200ac0228067202a403c1fd81171e2e00cc031876f0ee644dc40d840d2026137c283440d87ba119c9f183a7a01a0cfe06d8edc84b300ac1ee84531e9601140339015201e0fec08b8f170066018c07e8029025a04ac26f83032026119c9f1900d1dba036c39d875501860a0c0fe8ff5061e401a0d2c189031a3aac808813781ea4eea098c08d2825045e86b8f1680cf3c5c86b8066814b055c0af919e80cf403c03380fd1e2e047c3b3881b022e00ac09b9009080a0294285850507da0fdc26c900b201a50b421e92e0814b04dc8048117014a019c78b806301fa161c09893eb270a4032098c131022d04de78b806701fa047c3b18117014a018c9ee813181a6008c00e8015005202c427e9342822f3c5c86b8eab00ce3c5c07e801d002a047c08b80d300c2037407080d51f7a403476e8407010e403c0ab81370262402a09bcf4b0ece206ca1c4131804611ac06541179d56019c07e8f17023e1d8c3a9875d0ed202940988fe10066018c011801d002a00a40158e2d1c5e38c49e583e7022e403c9f583f307da403480584fd09a214a409b93150d8a3d2c08a82d31f0650c40468ff5015206dc12c8739081a10b43fa83a7096a04b209bce2f1c621ae42f583e107be13b4229846b1e963b740458760822f029407e811f0ec61d4c7178e31015602340458f831dba043c08b81151e961b1480780fd00c64f2c1f3811f00564fac990900d201611ac2f583de814b011409b8f4a80cf3c5c019806301fa008c03381d91e96050c0528fbd02ea06240c68f831d56404480781a520160cb419f83f707e64034804843925b50cfe0a180450066018c07e802b226e1e143b7939d09b2163c0d5432d81a603943ba843f2019069602283ed09c24f9c3b78773226e206c0d28502814b3c5c03381d91e9604c47f0833f1f061f94755819720220294a00900f01f240340698143008a00cc031802b07ee167c3a584d909be1384809900b0b5214641f091470afd029678b813100ce07647a587e51d56065c8088143008a3f84019806301fa00a403d815f201e401416f81210ec61d943c687c9014a4b3c7fa9321201650c4181832c814b018c052913727ba0fdc804900d050310e42d684ae84ef09dc31782808fcb050c7f0806301fa008c00e80290e4a03c4861815f20ca093c807900504760b7c090875d0ec61da43c692cf1fea07f411e83030bde4bcc805433f83b23d2c0a18063004600740be81811d56404439280f1218602c421f941f02be093c210900d2012401480f82df24f61d8c3c687e303a2003c1d841d9803a043c7c1817502fa3ef475581570e49019e03f83e70802101c202900b201a403c804814f00ce07647a54067a01e1014804840120160e94203900d07ce01fc01184e100ce1fa4a08831d88a6115ca0d41d98066018c0118e2f1c62043c7c1817d1d564c4c0588edd08421f92098cf170066018c011801d1c5e38c40ec8f4b021e3e0c18e81311f7a055c86b833f02fa060475590110e4a03c498980b1087e507c2008edd08424034804900b0fcb036c903433f9e2e07647a590d7026e04c47de8157063a018c07e8023003a005419f93cb2012034c04390cb080e402c80687e501c21084a0b50d7829e403a09bc0290056012402390e720163fd409b84010bde0f8219fce2f1c6250f2098cf1703b23d2c0878f8302ea052c18e806301fa007400a80291c5e38c419f90d7201a101c043813121ce4f2c06e80d725db)) (q (ReplayFast.packedGroup 6 0x7de0fd9310838b1a0c0fb81c523e617da1a9c6c306a6149289fc29f227e0a9a985c2d525120d72984c64d04bd203e36c85bb07924704359830f101e13a2982c5df26a2076a312c40f0c4a20cc8a2882320f14bf639f8512a5f7024c05a52f1846e0b140f487bd86220a3c3d187bca5db0914870413b820e04ea971c02f00a21f5285bc4a3216d4b8611f8278a5bf4a2497f52db846e19dc96cc701275d4b461199192a59f19442dc81cf04660db4424879720f54af620083dca55f12fc9995289804a00a40b651db881e14bc8ed527b855608cc997825e9d4b029c1b68ea4a4e702d404a9336a46b464c90cc79f1101484616183612655481e194839aa38316ec9fe481982a62062863c5bb218d21de12588768657053419551a58d7248428d0c70923410eb602883ac9097192c42550c5881e4312140c3ed0501334e9b38cd2901314cc40450a78c52429a3ecc2c50fb11f5633f87d48637056418d473b87f61cea212c04d08490ed621f83b480c7036c031426381be098a8cfc0db27dd0f361fa83cca2a305249f3513d84124f3289cc03926e143be07693dea1d708bc98450e7841e4c3a86cc2132579435e36e9218a1530ddc9395081844e4fea80fc40527e1403e1119430a017082496750058c524b627f0c17727853ef619a92fa9a6719d46994e3187fe4b7a135c22504d521c6367887090bf050c42f485d8dc22172427c701109d211e01d88468f7303a43dc487981224fa240dc21d264d205e07493b28fd30ff48e047e5837243ba3f1c3fd21d51f7e01e90d88fb308d41c483488fab1b8c90947c982c6144a3c7c23f06ee21e22cbc7d5069d1416289850189561c8a140c149074a138414043b18b2e0ec2032c50100ca14121dbc0f5016d074e1fa85c70162430c210824f076e1e3c0e9431b86361b7c09e47b981224b7434480c88f0b13742c587850f574d84281478589ba11541e54773808a05243a441d3841e171c0db81d28ecf03b406693e123491d96123829b23491d8683785450b0111be077846f237d1d4e344847e8e77054c285473981e604ba2f5c0f5087e1dd22c7c6270c6e09e2284c7ab0f09141e11690a8813f028404f864289e703d4a0244ed805a0772212c15722a10c5616283150f720d221d8c3f1084a13cc1d844b58e1248d2241c6230c3a200c420845f0d2a1792216c40b0859119e90482c12271111636f886f09e911062e085bf0d7e1ad427a843987fe0f7a152cb47167615745a9429d854a18dc14e44378c0a4bda206c56f0ae22cba1e8c2c906ea421a1dac7070882024c89e8096823f047c223433f859e4a5a196c36914f10c7616791dc84b3191c98e41d981d646fa0d2c363069504ce078812f8126430a08fc6652186112208bc6b70de100061cd8001010a01f400e80152159029604580a48183035475540ab8cba4202052c0d50155019e1d283e907610006000839e80c7023c9f6400180ce00740ad80a5201a0004a0087251d56018c1fb900e80c704247c181071e9603ac76e808d0062034c02280630182402c9f687570e92052480740c182123e0c0838f4b0062011403180fd0056403c0a4873b0eaa1da4968812d08a613641ee4001a01e0f9c03f80a5201a019c0ad81071e960114031802b0292000480583fd201200dc06084d909be404c1e89137102e06cc089c5870a15030601b81071e960524022806301fa04b43b78467226d000603381071e960524052900d01fa03040009305020e3d2c0a483e70225030603380a5201a045c8048405202a041c7a584e102920f9c03f804500c6008c060881126163aac22290110b2e142208bc1071e9613841f3807f00460e9408b87e9063a0f2a08bc037020e3d2c0a48113808a018c7178e310e764c2c19640a580ce056c0838f4b003a005407c9423201e021c804814907ce101c1ff9015201613841d280c10fbe0292060c067020e3d2c07e80290fd21da41e7812f06060302052c06700520ed42e285c71fc2048c0ef406780c603f4011801d002a3c5c0198067202a045c80783fb014a043c7c181a50226055c08f900d01f2508c043900907fe402c0249207279610840be9416823f044c0d280a5021e3e0c0339015201e0fec08b8f170066018c07e8023005238bc718811f03b205f40c0807f1d564044a139313088a108476e9009008644dc3a287630fc212d4090411f814a044c0ab81a500ce405480783fb022e3c5c03180fd0046007400a93cb023e0124021800300121d8c8058edd0ea61f8c075808707fa4024a09942882270694052810f1f06019c80a900f07f6045c78b80631f7a05d4089900d0b424fca089cf17014a043c7c18fbd02ea06940339015201e0fec08b806301fa044c20193cb003a005401580490086402c76e846b01de0f7409980868227029408984d2834b096480580d3014a019c80a900f07f6045c78b80fd003a005419f808703b2055c7de80e501ae03740d2900d1dba3aac26e939520250cfe7178e31067e10e4806433f8106096480580a5021e3e0c0339015201e0fec08b8f1700c6008c014840320120e9419f8eab09061fa420683cf0bc603047fa830306324d94802440d80463c5c08b900f00ce40541fd80a5021e3e0c12c900b074a0cfc75580d309ba404c9ca8edd01ae3ef41d3c5ab03650cfe06980d525c63b743ae80cb0fd2) (ReplayFast.packedGroup 6 0x52de1ff83e0a2071b54881513f8e0e44fc29354b58d9e1c8a90ec6d7243941f69088435a0fa514a217c4350c2a10ba147c67122f607a434b828ea9670da432b82350fa621fc29981630e221a941a754358b721c0411a9434a96303e40d95167870e45b40f49167051d52be40e88830a26144430d86a90e45440e33a9102a95b14e432a9208866f024c0174135853e46f409a8337063d52ae1c18718a67f19d41e485bb0e9a41cc88487ff267e34ca2abcd2b0aad074610882ad0f521e2c3a4800703a152a63588510a89f513c41154a788020f7aa52c4170a7a111aa51c641088d52861c58ae0a93f19942234fff963649545704ee5a0223b941448ffea93b05bc3ba823f04f919f611b867ca9371b4c391477b8fee1dea852c6fd058a4294230506d8bfe34ca263d06d0b52131aa4cc37506ad14062af850110a9525e57082ab1591471e0418081238d525604c816aa9270ebc267540f880e503aa48c5310cb2029c862548f8a66185a8c3c4b9230d52360e3910ca917101c8f1514d84124532a44c08b0179508609f94210271521e1368738a90b103c32c80a708620fc495954838a7614842d8948182b64342a3fc2d706b942860538659214151f641187f7256551ee05a92fb04960d6aa3cc02300f6049a8fcc6ff237612cc8fc547786da45aa3c2c3ed0f095106931836f039e510443d46178966157415d419d881e058c29a86170fe61fec40e877f0a2616540ce4617881e058c29a94770a26209c3bf9145033a20ec2d286170a5551de0b185350b2a16440ce852b0eee185c84e883aa6d31f443e987f70e7e1df42c9c53502c6103c29585130b2606722a9c1630a5a154c9b452b38a624acaa3ac55d239951ce2078832a73744349ac85f6a6671bfc9cd530b83124cca124c24926154e1638393848033008400c531f86fe4c7aa29c6d128a54a063839280883f159c20f529f8ca64a7a875c04b21d542060de9080a41f1ae490744678d92119a295c40f0a5610c28b5c653253e073c8b5543986c60d9c5c9521d858a50e48b6451f8a7e1c542b586270c5a487435b851e946318d428f4867846e28c22fac6e30be91886410882710ce4514310834ea31f15ac8c7547188ba2cbaa34c08328d151be1c38adea8db196c9f4546b8e8641eaa34c07b0951519e1c38bf2a2db0b148b65461846e0d221e2c3a90789145e3e6881f0a2d2ed63258bb4950719543278a82a66b17f499a53ab82924eaa248c49108bd4a7626784d1077a51820d2c1630349145e94e8516a8cb123c2498cf6a8c7100c26744aba8aa15842555461824a021aa2fc56d0b5d5176a2e8b9106c628faa2ec36106ce299aa2dd145111e1f4c39f84b30abe1c8c30d8516a8b32f2c0b18a3ea8af058c993c531264d187e0b1861ea8ab19e42b08722a8a719e42b18722a8a308ec150522ba4561f4a5f8c36317e14bbe2dd92ef22f5513e420917aa89b19b433c8b36a67308fc99c54438582510aa25c36d04660aac12f5449846e0d9c05382ab06921d0c98452818b7e4a02a23c163169151163978d56a887079418854418f620b92a1fc07b057950f60af81b2a63f0ac498f5281897e4a023ecc3670fb150e60f487cf0f760c4293fc02902d5455e43d887510ce207493f480f8cea203a0a0d3150281213e427915722f550de14e822323c14d0685f829ea63f08ec98f437d86fa43843179340a86b194c3a74f1986ce08d43268f18a867191c155929f286345a48c954278126509aa17c2c305d150a61ff84aea847073c94f8835906a0ba29d1c2c3046a073c1a793a305d13c360e7836d1e194eb69d6819ea11312fc844541f813e05aaa0dd09d105d50661638333064119f6208867ca82f1c9c39486850af9505631b827ca823157c59f5409863a4d540ff41f784760ac40fb50ef843e43ba96dc5bb25b5501607580ca98c7087c15e42d398c63162168c2d105a5318e63c848b18c54ff637286c48277055409d521387b61ba434092128f4316ec33b81e90f414fee063829c8bd307a42f453f3843a07fa255c4ab05754fc620084f6a73716ec208939aa25f1c14343912ea7df1b942ba8728a28315dc8a051c5a38a04b29f6c1951d154c7698e92128beb19fc2fa53eb87b617ea9f4c03f007a177a9f3c11b05cd4f8e2dd8675082220ca3dbc7b7110144fe31c86c49e333c641a7441f8dbe4b4a20ec6e1066a1bda1a9c24506ba446c16a82d706a618d420f841d227e013c01753e182fa3a7a9efc6dd0be919f633e8832a7bb013c02885faa7b702140ff53cd83d221429e1c1b903fd4eee0cf82e90f621de29b2c5bb26c9148e20d85690a4545be015802d22dd10b6245842ca76707942f353af8b7619d4419539b8cea2122169c2d3005d4e560b0834ea70b1a2420d8642a6e305dc43447d7903a42749cd47718fae1dc230fc5150c3e219a9b3c16316a54d9636a8866a6c319fc37185f6a6a300f401c8276a69315ac9a45343804e00ac0b54f198d5e20ca12fc0a70cb2097a756cf191f0a05f475653379e4a3adc0c48fcaa66706540cb8fca86f708fc164837b06b54cbe2088516898f131c20c835aa6572da458481e915c14c9e2078514812f025c0585321a7b6024c13f511781e602da405c6270c6a111a24ac027222d01a6034880b09294c7602883d9005d4c4607a812ea61f0a7c14e8689237d)))) (q (q (q (ReplayFast.packedGroup 6 0x519c107936ea8cf034c7258303008e1e4c3a293d51c2e39540db83f72632394c0778db0a8831ad43608326a817137c72a53cf845616fc2e1820127730c6418193cf1b994e86023820f0e894e7e02380451c4a0c646e653979c7e06543c081a327130e5c700536fa3c6396a0d1c1a3272e06b23e1c0e101aa394c6d8804b0a0d1e461949066865f1e443e1832ea6cf02449ab40af812202ba9a2c269299e38fc127818f01514bc604585bf0b82467ca058e5308a6117421c8e50a29b0eb47285089841a0c240f54e419cb238be396872103cd389e06b80e31b5d388e19c8c7e9b0701e46c14e198096013c1534e118e6a32d26fcc5bf0b86087c1004d739ae637e2707c03b0b86170404c8109005d36169b38a2e9b0716f42df80770c1d360684e90f69afb088c1004d7799ea3224629836b14d133d66bb837106c633d26bbcab306ca29fa6b9d3891be935069b9806b025d079e35a81e70de932fe2df85bd230532ee36b8677070e4bc20f3c1e72335321e318863b07220a7a641c5a31ca90fee7018df50bc638321fac3f507f6395263fc5bf0b864d721f0c5bf0b820f842b983de89b713843a5430ba73e38320f3c1e70b7e08bc18585bd23c6101c6b983930b6e0cec03c938328b64dbc88c86bf09b6429c2698c2fa3be15149d044db86164e0ca2d822f26de446419d86bf0c761b0426d838506ba4fd426944db9ae618a487c430b83ce0cec9cc85bd0b7e478c203938328b608bc9b791190c7618a438b82790616136c7178e431c261a6c6bd9345190d136e2de94bf1a82386c708869b1b090c2e19d86bf0c761b041ad90d109a5079e9c1945b045e4dbc88c833b27324ee42de85bf23c6480420383e71ae6161c84485c3040217f4194863b0d8218a41cb839106aa1c5c65f81e71c5638a47138e0f1c4637d4710804902a20394a5f82b106162fcc26d8c33070e33d25f9d46718a5136e1b2837119de073469a430b998231141b28c9a83cf18a438b86c10c760d5484485bd0b7e011c0f38cb9197633046228c9b0c8e1b1c16183651c26390410484da83cf18a438b85bd0b7e2fcc6bb8d7d18fe079c32486c906152fce314871717e61b2c3638c8897e7191c2db85290c521c5c5f981e706152fce360863b06aa16fc6c18c83162e0b04a20836517ba38f41588387185d0c2e02385b70a5218a438b86c10c760d542c3866b03d21b5c5f9830b0bca397472f8e191c06390441e815101ca532c39e8d35241245325f9c5bd1866322467a82b129850c2e0f486c10c760d541858d41056230241b28bf28617011c71e830b09b532fe3148717211216f42df8d81141a35ec65f8c8724a6361467986cb06ca193c7108e4103ce136a6b9c63129b218ec2df90890b8608bc100829f29aa32d42de8d6d0bfa0ca4360862906760e441588c7d0e2e0d545ea82c10d9635cc6a0916aa9b716f42df948aa9ab16fc2de94d4a9b316fc84485c3045e08042de833b27325364a6ad48b29a9536684486c10b7a16fc6b78d6d184e32d463e81e91c46383c1c381cf19d64a5c5ea54d78b7a16fc8f154d586764e6431d86c10b7a18a49c68393072e1c5c1aa827929aa52fc70d859f1c395356723859f1c85534ea698cf506e629faa69c36906ce2acaa0dd29f28364842a68d3ff21853c0e7818db9831205dc6dc54cf8b7a170c9eb54cd9c3636442138e16a97f3504a5f8c889a833504a65c36f06d2314aa64cd971c7e109c72142dd9be637e416e8dfa9e073c0c6dd54c7843e447a9cfd39f1be5531636a91f8a98752fc5f183611c2552fe6be81cf17c5529e36a85e6a90714a4a4944db9c86391c37d85870b6e37ec29480e502a21c443a5887b09b64d92a2dc5bd0b7e4bae03f92eaa86716fc2e094a684d316f42e1826927af08940ee5345839e2f823d9c2c30d9608d40e791930f660b928c3c10f27ad422619c90678d6a1bd282fc6b50de5416e2de85bf25d53f4e11994329de73bcc2d285a320b53bce7eb859f1fa5351e20792ce83f300b40fc83de9a7f21cc41f8d3291e7417c779845720b121de20d945a897f1a14209848488d319fc37193dc866346ec0eaccdf0e66338a090c14d06621f143af8789024200340ea446588ca15642af8d5688cb351c2aa8d3e82cf11a458c816708ca2dbc5b694c306f22212232cb6f08ca153c25f841b20ce2db225fcb590ab62cda232c4bf0e0e153c29d90a3230e18e423282c9268a4224a414465a30e18e4320862d0a76148425f84648833013402884fe82cf52fc2348b1924ce153c36f88f311ee12fc0b38419227d059e47b816711e605a488884bf096a21daa5fc46916de52fca61cb430ab22d62a5fc46916de428ca4ccb430ac62cdaa41c4d1099e4994a5f48778972148429d918702ce21dc316863908cb119426845218a761482232d2af0e0e4e9c868948309ee01ec23244698a9e482a232c3ff08d212a42328642a4cb041c9324f298592526275fd0371d7e0654794522b86ce029c9159238a9830b0c0d2523986ce48e28add15b220552fe3f184f6a2cf19dc8b354bd846a0d9c37f94570cb21ab431254bb84560af2a5cc65706e61c4292dc56f0e5147d606491f524b5516e34284848a2f157c259945b0a2e0d4444393278c3a1c8a903c875103a4c9a883c387058a441c8b6831105520d7c903532f89664cba9d6d3ad069d) (ReplayFast.packedGroup 6 0x11ac1e991111b62010c032908d0a960edc6cd803101aa02fc21281dd27fe380470b80fb20b605447198e5b04220fd43a540bf80fa12ba032c6bf0d6a396405180a909ea11042358db10832002c6df803b09f2041c888808908a6136472a854d087e366c06a80650eae02fa032c81500c902a672a8529001636fc35a80c31ca2137454580a91a92153421f80cf177a082c17a86f4841716f46a2864f0d8e18ec314827f06be1c4443e88070b9217f48cd40cf8b7a351432786c7001636fc35a8373297238fc43e88070b9e17240e785fd18d20bcc37b40a9951642342a583b70152366a061c5bf0b8252da054cbbd014e33fa051c0a31ca639642c58e548147033c70086b50d7e028c6f280a9018613e459f40c39ca639640058dbf007618c431c804d230e36c4240845b1665028e0058dbf1ca6396401d81611caa082c06188110eaa1da41078dcd009a041c0519111012202248cf8db0841f040ca05812c8147056c01d804d020e028c07581b28417002c6df863b0c5205240a98dcd1c764e9c17a82f31c2e38fc0f58d9b04fe060c12b8a3a83d703c4a1e40cf819e069e0a88e54819f394c07281ab0f06205472a80c39ca60fdc28180a99cb2002c6df84d92816029609d8dcc8117170c2e08039066d003e10f8295223d002e00587911c75002e0078751014a002c71980cf1c02030c071808b0152003c3a880a5001638cc0678e010186038c0458e5b1c661a5c45c88b526f642b2054c6310c7616fc2038d83067242b471191971162227471281e91131022e07a80ef1b3636c418c808b0151033e05280f91c9650f435a86310b563902005c00b2712030e06180a5031206346cd85eb1cad002e061800f0ebe16f42e1800b1b3600e4049826b290e385c71f82e1072e38040a5811d01fa03fc888804d1b99002e0078751034e002c6d8808b0152093ca6781eb1c2d002e0d380cf001e1d6470b83971c02052c00581eb84ae1daa0d3c0dd2711033e16d93a51c2e0b843b540c3819e380400787511bca030c6cd817d034e0e5c71941a781be0c649e040cf9bca030c6cd800f0ea2052c7f081a70632033c71f40c39bca040410580a5001e1d7c0f58e012762052c08e82db274a385c10780c3042a536c72d420f814a03d401c8e5507ea1e041f68e5b02b2394411790ca8417011c9cf8c7f1c4907ae0f58489034f0404007875f02fe047416d82e1274a385a061cde50202003c3af8e012762052c08e82db274a385c1708e3f0186033e1c88e32818700cc700814b01c64ec40d340a5801e1e240198e53019e030c712820f014a38cc3e18e010296392c10580470e921ea414381f08f87029471980c31c4a392c14386310c760a7c72986c10c520e4c71f83550e2e1a6c6188c0506d62952244c3931c7d0c662de85c3049e094c96b8e16814b02949c441a98b5207ba052c3191b621f0c6cd808b001e1e240618e25041e011c0678e530ea200cc0a593450312385c05282090e921e0c3ab80bf091206a23e1c3910b8616f41358e170186389400787890ebe38fc170913d049e4d5c0498de5020205fc08e814b27110c66007878901863894107875f00961d6470b83971c02052c18c80390122444407e80af1c7e0b840c5811c8633030c712800f0f12083c3ac8e171b360c643b5c3911c7d1d66025822b001e1d442de85c3007a4e940ee826b05e20b6c1278d9b1c7e065400593c1028637948c38dcc8633095c89e420f9ca616f42e180e701b603847198db11b3602bc13593671c7e385c127913c8187033c7298221223e030c07380db1c660a546d840c3818631fc18c8dcd0286088488f8283273e00cc3a491370f521dbc9e781f11c65030e110911f050616f42e1820f0ede1d643b58e33052a36c4a4480c31b36114c22b826b1ca2385ca1982151cb51dae63f821127aa385a007c76b001e083e9dc8c7e801f00cc7128047001e37340a1820f0f861d143f58e2f1ca51fae0078dcd01fe1fac3b583ff1caa45447284e2f81ce03949c48e328fd738940078dcd0ed61ad436086bb0b7e39549c783ad1ca24bcc1878e4a8f87033c3c0c3e70d6a1b0435d85bf1caa0fb49c7914c819f033c729400f801e392a067c3f71ca9003e0678e250c761b0400782871c6613bc0f3838d07160e441aa8afc89df1ad40d1c6310e4d003e71287a7034638cc105800f1ca607c6073869b055d003e712863102b2033c35a85bd0b7e1c9c0f387211cb2003ca458e5a801f0fd43c987eb0b8238c472885e321ce003ca1283ce83471ad431881a30e4e079a0d1ce250f261e0431d86c10b7e17043908e59072e0e447008e3f06aa052c0c5820f0346536c71881f11cb5068e72980e5034507c672885e303e20e2458b40cf9c4a1ad431894411c96033c72041ef9cb2392c35a86311c5d033e06781eb829e3952067ce4b06061e4c01985bd0b864dbc10787c31cb60fd49d080cf036e385c01e93a5044e077417892331c7e07ac6d880d901aa4e5a0f5c04d0b7e17048c38de5068e2c5c2f18e5108ee13bc1f240cfa63207bc0f58db10bc60a0c06784771ca11f0e9b78e4b02b20c0c0238793045e4f5470b81b7263207ac6d88283050e0324719801301224ffc6cd83e70f861d129cbcd9b04d638ca107c5bd0b86017c104820b041e385c7198e5b04d209aca6d93971b354dbe2de85bf00fe)) (q (ReplayFast.packedGroup 6 0x3f46ce812d1b4a038c6c785bf0b8244a41ef938f040f11dc6cf80db1b0d04b607e8d9d01c6363c35a86bf0a9e13e435a86c10d7616fc89483ac81fb03f408ed3d1001503f66c5820b00160e946c580fd1b3e036c6c380cf1b1a040c08e8da508aa04b208ec0e31b1e0174069800b0226368c1d88da08227056c9f240fd81c6363c07e8d8701b2365408982151b49044e2208da71b0e0f1c35a86310c721afc2de85bf0a9e117427f84851a4634942ff8d2681fb038c6c7800b074a0f1c6c580d30d6a18c435f86c1019e3634081812d01fa369427f913f015216b4197811281fb056c1d340e380c2002c06e80d701c603f49db8d870882003c6d38d930a8236741d285e3023a362c1038d8d020609a41e79303273909a62a08d9d041713846d04207801615046ce83a5019e11bc6c48da509ca081c42f411d81ba03f407193b70882369c06b8d87001e364c2a08d9d0bc6082c02591870239082e00585bd0b7e00f410589ee823b03f406e80e301ae361c0078d93276e11046d385411b3a178c31d86c10b7e363408e8d9706b62c5c1a38d988417171c6c8411d81fa037407180d71b0e003c6c993b70882369c2a08d9d0bc6002c1348d910b8e16f42df8b5e81fb038c072863b0d8216f42e1803904d6159421280af1c36012c048800f1c8638a407e858b1bd20d6c08e820b05fe370472682e1068e2b9a2c5c5c30b7a09ac70d93731b8244f41278738823b03942b28dd101c610940078e29015e390c35a863b0d8237a41ad81791c9a0c9c187834714d503f607285650b86038c2de826b1c3610940078e29036e012c01c8091222203f4057805d0f0e1e343b1811d1ba215cc726411d9c8600e40d4820b1b7a3704170811c8ae7017c069830f26191596071854b8882466a096c05d00c204b22a0c46b0871142635f84d4887316fc2e084388883101c65f412d888204b21e5c3a5079511063b787ed0795038e07180e51c4e110471a80910a1204dc71c45098a5202a600583af0151140e11791188417013410544ef8d96508a244c5090559110607180dd1b2905160a881451ba5109607293d2883b040c9d543f79bfe37cc0078df5036e03f404880e91b761ad435f863b0d82370c08c8327061e521c9868dfb05fe0d543ae878705c244f408e836718690fd611790dc87c30ddc8ee43378e5e32ca197c4530ab634b210ac5ab042902e635a85bd0b7e02e2005c00b23361ad42de85bf080a02e2034c14f00d1083e68f8d2c814b029473284571cc107be9ba81ef09ba137c6e741ef9cbe13946e9415782ae4ab20d4c04d021e022a0d3c5a909a1059635a83970de9055693590d082271cb40f340a588b6117472e400b8152002c05281a91c01041e10688188173478c37a40a5834e002c0f785a71ca639541fb80e5014a044c00540a58016161c40a87830355023635a86bf009a014427d4065809649f2005c00b1b7e0234700815b00ca02e410786310c7206cc89480f901d60f84729847f1b62394422b8a1e811b019405c80a90a52083c0058dbf0b7a39540468dcd02aa041c9d385430a8205940058dbf011a02920b2c573144a289c50f8139145a28742d0841d15061b1c20585fd2651023672a815100ca02e405485191bca083c286832f066e0f8472884e1151605942d08089011a394c09b8d9a865f143426c832f02ca023c6d84337a6f639541078e530b422892197c50d09b215cc0b292dd011a366a107c0b9001636fc31c86bf041e0cdc72b8525065e002c6df8193032238fc6cd8d4106fe4ea219bc0b900ca002c6df86b50a32379419b83f51c0205e471f93f90de90fd635a926b26a50cde03280b90a323794107800b1b7e008c09b8d9b02ee0cbe700821582b652c2107c00b1b7e083c700815b042a0c6607881b2842b019405c80a90a3237941078e011b36060c71f839320cd083e05c800b1b7e18e435f8629041e395c29284470322042489c8d9a841f394c05c80650a3237940bc8e3f272239540058dbf0d6a0fdc37a919b05e6083c9d38dcc841f0544081820f0a0645749ce420f8b7e170426c84e1285a394205cc4ef0171082e0839110817302e48cd800b1b7e1ad435f85bd0b7e395493586f5274e478c6e684070802394c72884fb0b3e138454540b98d6a1bc405c8e54817f051c184832f211102e69c180bf00ca002c6df86b50b7a16fc37a91e3080e1004729859f017236c47078de502c6082c93593a68417394435a86bf0c761b046e684fb09c20d7466a40b98d6a18c431c86bf017211fc2bd926b274e13ea05fc0bf0d6a18c4393820b03ce51146ac420b8d6a18c439381e70e621ccc6b140bf8c52082c38b908d070202fa105c20b1cae083c6418e011caa085407c859f1ca508560058dbf02b64f94032420fa11a082c72b8bc7041e366c053854b1a11083e846820b1cae152c1db91171ca638cc34d8d56841714a405440bf947216f454b85c314c207840e78e1680cb0194054c6bf099d028e07a843f016e42342a6406580ca39642c68e5480cb39640518e55017e002c6df86b50d7e1b04032850d227e17ac6cd80cf015236c2067c04b1c1d02fe26c84dd01863942054ce590b7e170405484411a420f9422e8e508153396422992f110521592032ce55014639640058dbf00761ad435f85bd0b8602a426c84f90832110427a8155020e) (ReplayFast.packedGroup 6 0x42fc7a080431d9e0a547a682831ece014c02a805700b601641bf8393055a07447a987a905be205477a815b024e00a48078f710e763db2061c0471e92023c85f8f4100863b3c14a8f4d118e094c43c8e888177171c7b0809d87fa0f12047cf67008e3d242f78f7100863b3c2f082951e9a1a5c141805500b6016415787a90fb6180a045c0431d9e011c7a48f671bae375404580ef1ed2023c14c829b018e190c1d58f7100be23d2047c0431d9e022c0778f6901d23a240768f4d00fa011c7a48f67011e07f4101881b037e17bc7a0827b1ee2094c02f8928811f022c03e80471e923d9c04e81bf011e17cc0ff409d80863b3c045807d00fe011c7a48f671bae375414b81f903fe436c04e80d0811f010c767808b01da3d347af80ef1ed203a4744807d008e3d247b38dd50c6e19040df906903fe17bc7b8805f127e28341c5931b131a434c494935904a63d02045c0431d9e011c7a48f671bae3754045808f08f242c202fc05f0d323d32057c1ff040a088c876408f819a009c012809b013a436c9ed83de8117010c76780471e923d9c6eb8dd505321d9414b80ca80bf010c76780471e923d9c6eb8dd501da087c14a82bd0116017c11e80471e92010c76782951baa375c7b3808b0be21d9c23586951ed1022e0238f4900863b3c14a821f01da0af47b386650d2a3da4032c3ff08d612a202fc295052e43bc2f8876680bb1a641fc874680231ccc53e400f8dae4bba006c0e3001e370c00680d300160ebc35f801100ba017c6d4940702ca371c0738dd1087e081c26a405f801e036c06c8dd10882371a02ec0e3001e370c02e8dd101ce371c35a832e80bb0044071800f1b860034069800b075e1ad435f86c100ba17ac21f92c5211a153489f811309a5017635a86f301c6003c6e1800d00ca0e5c43c8dc701b236a2008c0e3001e370c006800b075e1ad431886390c520ec46e880db1b52501c22385a91baa1cb40f387211b95003e006801100ba02a4008800f001a034c00583af0d7e10fc058802309a6017c0ad837f024d017e0068011087e034c05880230d821afc02f800f00160ebc2de85c309a6056c09382f904d60e6a02fc00f00160ebc35f863b0c52017c1c9839704f20bd4269406580160ebc35f863b0c520e4c1cb827905ea135202fc011001a017600583af0d7e0edc21f84ce80230474833800f001a00440328397277e36bc06d8e3480230bd4007800d01a618ec0118393072e4192007c00d01c6034c00586b50d7e18ec36085bd0b86030c02e8dd90022381406d80e71b5637dc0258091001e019443c826b015e37d408c824f1be637ec1ad80fd1c0e017c11590dd03a638342008dff064e380c27d8347061e1384647405f9bf64e1c16e8d73186a0dac52d401181c6030c02e8dd9020600440068023026e02a2008c0e31bb200342de85c300ca36ac06c808f1bee09ac2208df300be0854008405f8b8616f4135800b075e11041858dd9007218c42e0804f1bf2531c0179113162a289c1b581631bf62d2c13683b5076d004600580e31c060e94706805500be00dc6fa83fb036e004439b87f10f260f3405d81ec80bb0034071800b075e16f42df85c300ba3814096808b00ca013c0288dab01b237dc135844106160fec4f8412d8016038c006805d1c0a17ac08483af0a11017600680e300ba017c2de85c3025d030e00680e300ba017c2de85c3018604b4702812f81b6039c6d58df700ca033c13583f6825b003406980c3025e423400583af0d7e17ac096810909a904b607185bf01160194038804f00a228046d583fb01b232fc6fb40c3801a038c00583af0b7a18a42e1812d043601946d580d91bee09ac220830b018642341db843f0e29086e35f800d025a008c09b820ba926002a096c0e31bb2003435a863b0d82381406d80e71b5637dc0078879015e37d48468dfb06b637fc193830f068e326207ec0e31be6003c6fa81b705b6402c3c385731bfd030e2de8b6280cb00e42e185c100c9003607e812d001a037c0718df701a60186103811c801b038c134800d060637e41cb8dc31bea0c3c6ff400d84d203f406a80e3001a003c1cb8daa801b09a41d384410416030c071805d00c2017c0058425072e381c6fa83fb1c060e9427083cf04361fbc0068794884b09a407183971b8509a613483a684171ad435f820b09f50e9e07e80df01c2038c70281651c690cbe1cb86f284d3110482f412d81fa0384071800b075e1ad435f812d09f613e42b6843904d23812096c0fd01be0354071800b075e1afc096832f089e13fc21283a71b8513fe00585bf1c0e36d471b85ab0b5a110400781ef1cce39ac2158d00889f002c1d786390c52113c2d6854b1bed10962c380df01aa038c02e806100160ec46d58df71c06110400783a509c20fec3d583ce8763002c1d786bf074f16b4267432f825a161c07e80d501c2038c31886391c0a37446d98e63015216a4732847b00c2034c1d391bf1bd104b62c380fd01aa0384030800b075e1afc2df85c101860f946e88db31cc611dc73283a7076237a207ec0fd1b3a08546cf80db1b0e04b4197858700c2002c1d78da51b161afc6d083a71b1a0ec606784d2874f137c20e432f81c6363c17fc00b075e1afc134c5a9099d0856061820b87fe4e3a103c15b036504b607e8d9d0b7e17040968da50416030c10383e48417))) (q (q (ReplayFast.packedGroup 6 0x7ce002807300ee423415e41d38e6607cc0e9873303da24720f9d46d00e600e401e803f00f20aac0f689db12a2073c7518fe3235a12bc4ce84271fc9074e1c19350834b199422540158e5e0052066c039007a08fc1bb8fdc81974864a25404186ee09da00ac70b007600fc06680e312ae1b2410a80cb09a61f2c1608041116a12c429489d1002a52b2071c03b007e4c8c26940cd8e16268c10a85450f95032e94c896e816700ec01e83752115005618186d30dfa21ec8ab92610ac2157c00280171366270490989fe80270b040814009807a00fc91d400581c600140fc800501c60024009811312a21ccc4ab4013800a08540714009800a038c00480d104290026004800501c60854071803f00764624002821b253200e401e91ad002616e436581cf002a25944b1896b12ce1b4475291f906f20b0c4b04015800a038c01f803b2312005405984b313a21ccc4e540b393821ccc4dc4055807200f44cc898106f23a9200ac2c101c61b4c002803f007646240098653039e1b2c2dc91ad04360db403a8015253204f438d86fd00e600f403b807902061f743e788210f5e43dc3ec82e50dba0ca485e8f7306f226144bb833112f9004ea3680e313b61ccc0fa4009800a002401f803b23124a64071892d123a242448a946d235a034408986d31242244448c89070b721b2c16091f88013038c0048214800b086c01f803b23124a6407187cb09a607b402085450a5212c4361915f000a25cc4e2895913aa26ac160840f0abe143c4139145002624b402a837713220e240d2401381c61f640598990800b00fc01d84d30d860104059821b0f9614a401f803b09a612c4361915f019601040f68015002605cc0f983850009032e071872f25321bf412781d312de255c06685b90da6119a002c03f0076134c43780410f96086c8c480e3007200f402a80cb072e16a40028fed1189032e01d8039019645d4782803b00724dc20f9c37303e5086e071821b115207b445e872f1169086e0718733116908560fc89e50e662812089c03b007a044a0fcc7310e5e277a0fad46d13e907ce1af805522a624320f6c5470f95074e01e803f13ea177c32f892683a31b4c85241ab854643c414e4165897214ec292412fa2260b3c89381fb0dd641c2096d37720ed046605382352121034625c803b007e0342089c3810601040e2dc8d3081fb073c75240e3a1722402068c54309a90336322864f0c924fa44fa40cb807600e47f440c38caa476a05dc6c309a502ce1228015002605b41ae40ada6d61442047cf0927c23de2045c36d02c64e8a032ce7d1e0a05dc77d405f8dca4b4a02dc5b910921e5c8c94059a53e0d84a184057814e230202ac2b126a1014e8c489c6808314ec3e54009870608ec33193c4800f013c02586410c6a0a9a002c8e50abe237a001c04700863d9c7a48ecf0116000c0028e890012010432e87df000e3d047b880531e9a094c494892300be171c7b4843b1ec1014e0768c628083010c7678f6700823da40778064808301047b8805f00a501060208009000a3a24001808b00863b3c0238f49044617442e98f611e82109c48982531e9a03b415e4053801200147448929134a029c45b40418012001474480471e923d9c3ef80071e823dc402f89f7134a171c06583c51ec100260028e890116011c7a48f670cca197c0038f7100120ffc0658f6900be2692004c08b0cbe19940218ecf1ece0f147b0800925ca3da2004cf67008e3d24045865f000e3dc433280051d12017c21389a4800b000c04580431d9e011c7a48f67102e11ac7b480050cca09cc32f8f41000e3dc402f80bb13ed001e111840125d1001602188791d9d000e0218ecf00063a2407480068007000c127808f00a60c0c0218ecf008e3d2414a8f4d01160024002805700b601641298f4126b21f7c16d82f105ee17142eb8f531dea3d84867832b0f8a029c1d940078006093c0218ecf0122430a001c08f0116010c76780031d1203a40488275018602ca001c08f00a60c0c0218ecf008e3d2414a8f4d0506022c003800300aa015c02c82ad26621ea43d387c70f161d4405680411dea062479e83931ea6433c86c82db1e8209c49ac40419ece032c0238f4900a607ec0fa80431d9e010401d80cd1ed211ac1ef83e3004e1bb426040cd8852109c7b784cd1ec1032e1ff83fd1ed2109c7b0408f808e3d2402981f303f6010c76782951e9a0a0c00180591eb6502404780cb1d124cc40ca81831dea3cec08494948197011c7a480431d9e0a547a6808f280e030e0238f4900863b3c14a8f4d011618bc3138dd71baa0c943328f690d3624a2047c08b00863b3c0238f49049e094412a8f411d121f7c32e92b880a7010c76780471e920a54045862f011e42fc061805304ee03a4048906480a7032c061808b04ea3a243318665049e011c7a4808f217e3d040218ecf052a3d34141862d00a6000c02a805700b601642c380cd1e7a0dfc1c982ad03a24cc47a987a705be1d4477a826302b614d409390d1097a3dbc293854c819b161c061808b04ea3a24332824f008e3d2404790bf1e82010c76782951e9a0a0c029800300aa015c02d805903a24cc416d817703123cec77a90d1010601ec7b684af0b423da2065c0c3049e010c76780471e920a547a6828300aa015c02c80cb1e7a12240d540cb8186093c0238f49011e) (ReplayFast.packedGroup 6 0x11aa045c8ed011623e424488f111fe23b4335932d0456482c46c856b0db642e437d926d0dea0ce446e88d11192238c46686d5079207a425986c905824702248c6df0de21bd4305860d06720d0c263805109220f12263c6df22e512461fb91ea870708f48c6430d901e12cc2b183c90d9e1beca29838309562224386880d24c20c3427443ab871a0eaa244c72f11e1119e1a1834107ee10a42db4449806a00cc1b2942e8117119c045844923662732224c08b089242342dd854721f2485489992030c8a0d7c4c3891f13e622bc11a866b00a911262a491b3133d022e846854901161944329890e8117119c8468031006e022c2248895122e4acc3fa87e723521222224c08b08ce00cc90a835f07020de42488449129a25fc16184c7139d112601a80370a6242843f384490b9e11044a344918b8a1302045c467211a15244508997121e4854019838106f22524045897488cf42342a480330a7e147c90190fd0e2a1c64316864506be0de48b1847908ce25d44a4899f0922268223cc0350066241448f890b0d960b0c41a844888cf00cc26084d508f2119c4ad8a09092227e226ac03312f626f44a58491137d131e2ff830a898300cc459889f113622bc248c5ff05860c2a23cc6730dfa16ec01a8467046a41ec3cc87970fce4274424840b08f21226224846b12a911e64a989b105864e54291446b806a00dc2ff85cc88cf251c4c38989089217fc417882d214634cc4bc444f892610ba224c035006e1b2c2e744478d620d3a220c6a50d4600c40198163033e1f5c3bb443ba1e6185a18dc6c70b9d04d618d8159241a04f2002c005026910e600284c6885b001494e442b800a4c72168c00505a10d4e00283528853001485b4425800a4b8a211c0050a0d1056002923087f7001426043bb800a0eea1fcc00523790fde00291e487d300148d043e3800a429a15cc00505710f3e0029154879b001420a43cb800a13f21e2c005219500be002802e810f001404343b58e121c1c0b743b38292136a1d8c6b90de90eae0f48382848309f4120823f02d50e9e3639158871f1c149fe4383a2064454a2942038406492c11186f882831afc35b86bd02810d1e343867f03fd0a5628c8494841b19c414a408b8d96022a059c235016502fe10680be86631b4428b432f8b0e155a195c6d10a010c9e37f867c864b1b2ca3b430b8ca613ba03bc48b00ed016611a805886030d843d940b9880e02e217bc53129090bc61c3921c85bb0fa41e5405f8aea017a157c6e726350ab62bb88768007011400142978e023c6214ac64d24f5090e37d8466838b090c0e242758cde1242138c6cb22d509b6325842c84d708941cd42698e5e279a131c26311d5095625b825484c71ccc47b425d8e6a285212ac051009a1b7c27d425182b213ac9738139027e13c498a424f801636642138e4c834b0b1c0d2423d800a42b20fac005281d0696376920c825704ac3b8838e81c71c4c82040d1896e427a066c5e5019720fc22f40ab800a1adc378886f045e48b203cc563167901de205866f08bd01d61458289200501ce7708edb050e3baa02bc2b125160a743f2858e80a7193411982ab04b901065ae8b0507122c4a01fc4930916333201dc5fd0bfe1bc436e8b168073091414f4017a58a005688b839e800b038c002400984660d9c12f874322d900160029147002a00140048017007e1b6c8bc9304802b001403b80790c1e4812002c0d1002a284c5058075002a00144db803910ea207401d403d85564b4201dc015007600fc3e585290a76275c30b80528073005450588cf007a034400a8a130c9248244604005919e034400a91d9142600e4497800524c600f629487ca800b00548ec88cf141600144a28039125e0aac0208995046e03445098365007a21f43cd9193261227ec0558056807300548ec80d11426282c03a91d9002a230400289450082265411b80d11426233c1b28039135a01cc43a881d213a41e485189d680e7034400a8a13295a230201cc039007e126c20981a4808300548ec8a0b01a2284c020807300eb1cd44f54041802a00144a282a905560104497407381a200548ec8a13000a2514467807500e600e401f807700f2032c4d6849b08260334224844b125e14a432e836f0466498c91a8824819700548ec8a0b119e07d40688015142600144a28377125e230406594ac83eb00548ec80d11426282c32486fb000a251433888cf007200fc0fa8041125e0dbc1198e2d20123aac211842b109221d493141f5800a01cc03b81f50579010601c803d008108ae36d925a843712cc28a4215a422073c6c0405780ae26b20fcc6db22f21c5a0f9c18902ea3a320f6c23722cd044e365928681a3034436d946d00ee01e48a391d681a30054068811312b9034600a80d113ae46b44d681ed13d600fc01d9189138e46ec411879b28da27ec0028945211a23044978233039e0db483d41d383d2440a02ac6ff0c4900560f9801500aa423449340b386ce073ca35921080ab51b4059805513e902ce8d689a280ab22d432985b901a2074c119867b0dfa01544e8840f1066208ca5e89570166262a02ad1ad01a208cc33d86fd039e4b3c1b6907b081e1e5c02a909d0716218a0e9c0051279005600a80050e66074c4a181ed1271074e0e981f283eb00ec01f84d30d864a5a0f9c01511f5074e0f9811303a5)) (q (ReplayFast.packedGroup 6 0x10dc30384fd07b20ce40028321048e0b4227ed2f70bfa354c8468d4d178243f494f8c6a889f0a0c2298b07025e449c2278d5329562f040fb8a9086a30b140b183508883058c22041f782c648e2089c1f7235a13f42788555111a112439981f716ce1b742df908d0e061e7441b811309120de41c08713199229f42608605244246142ec44c1975a33b427f81cf0bfa41ec876861d2936325a089c4f10aaa2234224873303ee2d9c36e908d106e42bc93581130de217f484984fe8227142436182bf03ee155444684490e662d9c2df86dd0a1a49ac38b862727ba18bc85790d709fa42343df87b506520ce41a185170982044c62186d30e4619ec2838bee898332dc26086d306220fe48b845178aaa2234224873316ce1efc5eb8b9117662e842dc86cb0da60c44a2a91f903ca2eec9f58bc08a13155444684490e664b0c5b344c19852130465b44ff98a22eb494f8cec89fb155444684490e662d9c36e926b03ee155444684490e662d9c286835f0e2e198484684f10c5e435c36e862727ba191427e84ff0a1247741ac82d7056e4aec15142b7856e08f437a450998a20db453e4507a15e1c0c362920f005600b416c849506b1140676082571fdd13fe3998ac689fb223427e8bad16fe448c33d949b174113f644686fd09fa19ec11987230d4e1b4c3a7840f1992448c65244fd942e0db45f744f18aaa2234224873303ee2d9c27886dd211a49aca2e44f18aaa2234399852903ee42342248b670dba1f4c286844102c649ac26344ef8fa614341af83810882058c263d4592422299a220c88d0fa60d2c358844083ef1ccc27781f705db1cc46a9928f197907de27784c70dba15544468733106e1b44391867b0e620bb46188cbd0bfa18140fb81fb1af22f7ca0c929f190913be26386dd0a52155444687330f7e1bf4369872328aa1cc430d866909de12cc4298821243e35e49358013190913be39886d309d71b7469c8d53254646341ed86050c12181c935832908a2510c64244c78aaa2234399844916cd130633d949a89130de41c08c5088f30e04533444f889e3012235c35f02c6518452a444f999e325c8938cd8889319cca5a4441815a0d343559326885f08749e143238bda42fa18dd1bb02c6165a175d08d178a08d48d690f921f6341c6a58d430cb2029c0b19369069d0ba637f947285c7049c01481da834349a48d5403591da022c171835f03420ddc1ba82e913c624ac1758035063625c201ac709006e002c01a803306721b84167885d26b20c8c9d38f11230a3c3a18dc92b140600d43998a11217246ac4a0868500a608cc0f489b50f321e5c999910913a6440c9f789c285d7193450142e985d2192432b892485d30bac45989dd05d21dfc440920912a90ba64aa80330062067c0b080350d92482443d87b105d20b043988a09254e25b2175c735006200d4019894f1236229c364926310fa21ec43f879b0f621df413082e9033e08c415f816106b9068647682e306be00d4019842f03420dfc47c8441113e251c3648449241221f443d880710821ec418d82e905d6261c15f86ab05820ca48db895f131217f496a866b276511263248988888323b417181a106fe23e41af844111361b2422487b110f61c4432488b2888323b4171842f03420dfc47c835f088205840b1844f08921ec443d92090c9241bc4e7444fa0de2532220c0310066067c3bc877f0f622204224894f088210cc35287110c922552220c23712661cc485c895a886700c401993ac83430b8c1af8385067610cc4f188bb131e24ac11a8a03006200d4019866b0c9a1ccc1308a110f3a1e7c85c86db0efa21844a086f303420aac2fe85a50d3910ce23c8433046a08cc4c1893521721cc44c944338cae0cec018803504c21e643cb879b2212427443e87110d3e1a942358349086642e436d87270de619a42fe85e703ca3ef42208735126e0e1c4b4444192760e1c4b64433886627a439a8a0888671cc439789dc885f23b4171835f08820dfc219844f085e11e648d8735124910be2358655006200d421784ee88d7260c39a8988885f1e74474803700621fe4217877d00661cd42d292cb1165113e018803513c6263c501892b046a192c227911d04c1110647682e306be10cc22088f90caa11ac38887350d922552235c87d10f61fdc3d8844f13122554224c6c9089111064f1894f1306229c36494ad0f6e1122219c99b13521cd44d042e386be00c401a8033211a0e041bc91ad05c61c54901862d0c8a11e42608433046a09843cc879d0fce1df43fc819f034205840b1846b088250344cb446b806e253c83b89d8888300dc01884ea886725d44c1898908d6261a171c70306be00dc0058031006a00cc2a1843312fe25d444f89471216260c20790a10cb21ec495987f3103a214c4bd86df096e46343628329057e0b8a219c031006e00cc2198441129a252448281630cb2067c3bd92b2886700c401a8037114a228444a840f0cb208d4130911d086511061618031006a00cc22084c7122d11060188035006e00cc22087792142067c0b18996888308d4161803500661ec417484411392265c83d879d0ff2113c24444ef846a0982235c46b2526113e0188037089d13ae2d2842e863700d401b864f0635136e20184a889ab51a42d844c782c611049dd4489806200dc4d088b3139e1964959446b8c8e) (ReplayFast.packedGroup 6 0xb0c1b09211213a156c8a38d18815b0bb401e83d9058602b21ecc37d23b2332a056c2ed007a02b48ec8d1a815b0bb401e80ad23b23472056c56507b20bb401e91d90b6219341b08d19015a341c36f8593251e329a2d8c5ff283502b632d92030a522a1c87d8d0d02c6154425980ac8b2748443e787bb213a0d848ea8d19215e47fc37a89af0dae0ca41c8823d05e20c4460c81e527f50f66176803d23b2344a176c03d0aca0bb45929211213a0d8416182db211a0f643998d0b0aaa11245b386dd0d02154c68b855b8ca647522a9c6dd0b610f663999211213a0d8416190fb244e191432d854f1a2e11248ea86dd16cd0bb6176855307b2164a2a9c2ed0aa61b4c2ad92a10b271ccc664455b8e6632922a9c2ed0e66332415b87331a16305c2aa92b685db159416d908d198a0de48578d0f039e424c16a8a8103c20db47f5403d964a159417682c306c208d490887d1213a1e6c01e8cfb0c9a154c67e90b90db6302c8ea82ab00a633dc0e3910d0c0a33e48b392991939154e3998cfa807b159417692110fa61cfc01e907d0cf2156c39987230892154c68186d316ce342c652928121da48842fe941b1a2d00f601e8b288aa7154c542403da4221f4c39f909d06c20b0c32685930dbe475401e8d1924062a1c2a985431a1900f6908848f0cde1f4c39f90b9251e00f452393ef0aa6303a2c9c48f0cde193490887d11056210484e83610586164c37090ed23aa17f434e82ab0b9a42e460691471a6630522e6c5fd1a0e346469986051a35164e32692110fa21e6c84e823506c20b0c380908d0b26341c2e78d1b0dba17348ea8c191a32014c302948c8b9f210483693af1a32104432d90fb1a19173616d86830dba475468c85b18c0a4e6a2c9c48f0cde48443e8884121721b6c01e8c0d0b26451c60a4593a3a634ca01ec64d24221f4441588410f461e6c11a836105562144029803d0d3a07940e385fd26c2443468a828f19410bb62c982ed06fa2c32176d4530cf2156c3998723134e332468186cd0da60bb4652459399f615cc661458b974a15ce399837c8acb423455d412d8586506c90885fd0fa21f3c37c88070f620ca409645418e7e1df42a0420f9a56083a2b1c02b005a0b622abc5550ac22ee22a5cbc916f60bc45cd432fa7fe50040b9414d829a054c799420f841e0cbc6ad4541814e19642c94527846a196402a4525881e143c2598ba719ae312c53a92cf17fd145e62682c11921142664d82c118a5141e1608b9489ff2e548a18b7689fb2e8c1c38b8089df0e2c1c48b7489d74a7c8b4907a898f18bc88d44478f9a207c0b183210a22188c223430b875e12c4267420b84161b12130cd6d0bfa0df48468ceb17aa08d416183610ca6073c94f830b105e20e484e879f069e09840be8aa487730df46758361058608d433585bb0c9a0ee455287e700aa356c2a192031ada10262ff929e87731c043e7874d069e102420781611ab612e42a1852486fb491c1be83b915f5130633b85e887730de485783b887d34c0403883e8889f410c79782e11fe10fa6041842326020f048fb43b987d2491c84683790e2e18bc89183b91746073c8d78ca705b64d540f08a7324e63a921dcd08d248e2b2c1bc87170c5e448c9aa83550d720f6415b844f05ae1b0c38c83b9004e1bd426093bd080a1bc2227c44f03f90ee684682db06f24d540f083e9039e491c1dc804d11860db479f43b986f21c5c317835505ae1b0c35c93550c4e46bc01786f505b60d048ef83b90982027422886f089830b6c24cd1df09a50ade1bc87170c5e0d5416b86b922364d5489182b687730ee426942b78e2e18bc313917f02da026415182a7056a0adc235d0d7040110de36e8807253e496421b844f8442088c3794437a6aa07f21f4c379235e491c68c8d7b211a2f641ec8d610e2e18bc891864505b6079c90a8d6d1552124c053852b0fe61fec40e879f2376512c6a78c2b0dbe12dc8c6916106b2433426984050a0d0f661bc91fc8107020c91f42b3818e0acca2843cf8ce619b4616435185e64e9a1a6cbf307120e345f342cb83f60be416581fc834b06949d343498d36039c24c43218a5a1f22189c5bb0792212a176c2cf07d2448a168c0050aaa44820fdc2c705f1017610c805c825f103c298850e82531b4c36f918d096e458419485fd062604a486340058aaa1bf43e987bf111a1124399873116ce1b74002872328aa187430c86690cf64f741688c311a7207ec678824524aa04bc6428cbd05820bb41ec8d790d961acc25984ea85db1b74194834306820c440f285fb0bee0a9c14f80ed078907ee0fd835f05da32f41a88aae85db1b7497b83392156182430383cf073507ee1a48461057e32f40fd917c85a322342aa81130e661c641af87150cc2198c901879d106e43f41bc82d118a229f42608cc885a322342aa8005022643f4399871906be1c5433187230c3a1f4c28684ef069a14b426340058e66044c3e988370d561b4c368800505da480c38a87190cc60b4424482db06f20c8464b43d98dba292a190d0ed06f217f427f42d186be11ac1a540058aaa223438e86d10da61ccc398844916ce044c3ce87d3106e113c0028cbd1952480c38a8411295643f438c8cb70cc22e845388c4306be0de46529435098100162aa888d0e66044c398844916ce1b4436e868327ba20dc97b81fb20d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fda30dc343068205bc30c848101320d5416b816c8c33127c24e80868c0718b4313804b00a212122f9c58b0be3462404e80d08b17162c2aa855918cd162e638855f18d1154e63e8c750aa231ba180c7170c4e1cac1a1834106524a641a6862d0c5242bc8d787030552154c02580ed010e50842e785d30a020df463e8ceb060235b2280d41116910b4e28090388257485409541bd9e5640e47f785010b1500266108d651a1a2f3465782ab001104ae38b86270e5642bc1a6908d089e0d040f18719219a0d0c94c80170c5246bc38181bd284204aa0dec4a5209a06f425282d285c32f1c6aa812d19b90b4e79590391fde413417082d2825b0d8409645e98b4a168c82e45e78c5e189c153444fa15e1be437a86dd26da21bc1a690d1089e1014269444fa15e1be437a86dd23690d3619d926b0df21b7485793250452183c8d4912924e906f62cf904e833b19cc29340bf9e7a3eec05f8fc480b33584013c7331abd005e0de801706764c9493540178e324a6490a8543004e005c02c8733187e0e241c68c4f056e2fb202ccc430be20e3415b8bee802f009c38f87190a86485494c90af211a016400b8389033a1ccc6568ba1196e038c538419d995629bc6588b9d01c716e4293401780b2009c38c8543242a4a640de91af211a005c85780e3056e0d343998ce514f203f45d540e38e3e038c399844f033a29c2227c44f185203f45bf444f8dfa0e346568ba11a8e32da071c0e3089e3a940e78cb1071a308a227ca6f033b0e3450b40e3973a0e345be4059804e1c642a19215235e02b2013c7190a864854013929905521c5c31391ab215e46bc846837d0be601642b28ccb1a1a329c68c8a8702c6113c11a91930e8620ea02cd08d235e1c5c31391ab004e4a6490a87190a860df42f982a9037a005c32290af00b22b0c5e68baf17aa2e8c2bd89310b721b2c161805b178a46348b08343072e108c071405b8db247e202cc19d0bd229fc2f38ab115521c0402c8235081e1a2c02d419d86da3a9405381cf1ada33bc6b0819d197117ce63e8c6114d2314c63a8b93188a50e4053819c8be331441c48c42869b0d3467645ef944a1ccc51545938712164a2f6c0410e662c622f4ca7f089e29022f3ca9d14ee0e24536458b85c228ca2bdd4391481113e1b0836714d20e2452d434d94fa2eb462880fd19910a565c1838d16e509ae601838d1929083e1a68c3483ff01fc04282bc804f1c641cd839f0686009c9a685ad0365050e6798c5319de2ebc2848a7f00760c92095c543041e03fe36f912a804f0e6c1a1857b21a2009c19c8341073e06f438b8627235618bc31487190e065084135837d26aa0d5435c82d7025614fc2d481b102da1bc404c93ff0c0e4d8c0ff80ff0b1504ae38b862f0c4e46ac0de839f07360d0c19c80270af609ac1aa935506fa18a4381942121a20d040d980eb26c6162c0fe812b01ff03fc0a18721089e1a6c80982e11e39050e583838d15bd04ae89486c30e2e18a485787190e060a5490740ff8e423b5c7f38f131fbe3d04145830f01fe050c095426b82de2214135457b804e0e6c19c8343073e1c5c31391ab0c5e446c90a826a8857156c3998c05071a325a01fc03f2556339a01fc03f198a123c66143d98e662eaa135c1b301d64d8c1ec8ad0804f485401341dd83ba1a6c34b8fac83bb3e1c34a8f8a804f1c642a18026805b4d34257402787360ce41a1839f0e2e18a431390af0e321c0c0ee86df22c212dc8e884d3080a4ef487591e3004e00ac0169363085507768d7839b073e06f484687170c4e18b40ee826b0aa603aca1e4553890212149a6942884d7189c8d5857e83bb0e6c19c839f002e189c8d5820f0af650f41a280eb06224d8c27785531fd906f6857908d037a078c1a0826a837b42bc846833b07360e7411280f703ba06f417d815b235206ca2f1c66d0a4f0d9c29345d9991e32346498d3f1915175e1be8cf28ba7174c5a98551168d174e2ac85551679173e36f93f10de1173631786271c31164e3998b068b172b941c68acc89fb2ddc1c68b9489df13bc27e455b8ab633ac65a8387184d156e2ad8c01071a324a2adc38b07122fe22a9c553086e2b422a9cbe516ea0d845fa443787122b8a1ecc31107b20e3458e43d9960e326c3998c9286230e2c1c38b0a815b02b415fc03d07124a6415f40ad807a02b41c6855325420afe1888ca4815b02b460b8733182102b615b8593199100f601e8887015a42343e69211157502b601e888b015a0afc16083d9086e154e94c8c8a886f201c1bc92a123ba1c5c8578ca50c4e328421b840919450f668468ba525422e5a056d08d015a2ec42c58bb2815b156c942803d07b2154c0568d110ae62c5a056c03d0aa6222c4038409015a0df41bc90af0e66343a056c03d1116154c3d18cc519164f3439980ac8ab700f42a986db0ab6332c2c9c7331989154e66483790aa6156e35c90928aa742bc68b88830ab60db454243d9807a22243dd888b100e1b7490f83d91992345c1be837925424a7c38b8ca50bfa189c37985f70652079417643d987b2343c2b98cc687b31b7401e88890f76222c3d188071106156c94f835f0bfa1c5c87686f30c4e0ca42fb81e510a202b417683118e66327a176c6d3062102b61be8ccb21722ff201ec565007a0bb41be80ad07b2451c66543d9a11a0b6c34085530dba) (ReplayFast.packedGroup 6 0x3a8406993cb1642029c55f41199e663ec47ec8175023104860a6930701f2084c10a85a31fe6048479942159e1604847dc4213a05a168c7e2414d827a0534816859f205504f67f8859f1fe5020e846800507020b641d7800b235a070c1bc8703274e4a649609125042a04f409f86f50b8a196c901921f2366020c36d90fb0a5244c42bf803505d20b7c17b85e9042605347dc42f7944a511c58942e98ba614045ae421384263f0c2cf8fc0842716942d19028827b2934529802b03f204f436e936c829b053410981211e5a3cbc799804907d6167c4fe80d301c202dc74242df9e023e447bf812184260b7c09042d98baa47ca14bc2c507121b4c39188870f9a1f641a581631715096e23c8a690e66298a126c37d0602088e207816306622e245de8555064108561a186ef262d07e61d78a4d001645ba0f1c7030c521c4c8e884d083871b7c002838106f242343818255251e12dc8b0918d24be0d0c1c8823d28b61b148e894210ac6490c8c4912b09f6483c389921f0fc611d423884770c8650dc0e1824d03c3008c16c4017802e317a0e7c733155107262b68490833f208c41387f70f364514218825f0d1e0a5a0a5c2c1192504662f78a2e81c7013c111808681671ccc64b403b8582003a016c7331799001638c85430009005e3998c60800b001485780170e2e189c01691ab1ac100b68578005002e357c90a87331aa9005e08c80e3039e0014192802d069a005c38b862f215e46bc846814b06da02cc0cf8cdf04b600ec31184ea833f4bfc1ad81e10d720b5c5248504829704640719215000a005c38b864515362a540a5857314ed052e2d882150dba2a6208cc005211a046490a8bc6823342340028bcb0e2e189c39991ab1799001601687170c5e446c38b8627215e00140f18119235633ba08cc1e3000a0464192840f01c600b400b87170c8a189c38c8529215e0b0c1b0823524221f443e987f70f361cfc3be81f9014e058c915907b05ee150412f84311bbe144c21992d9033e052c0e480e708b21a3c4fb849683f346ac55441e3800a046437f80e3064a005c38b864503f20b0c90880b303c61f3c36686db0dbe040c2598a9283f3001438b862703f246ac53f41f9864a103c08c80e3000a1c5c313825b2356175a002c11903f2038c19280170e2e1914857921505d233b453d8ce5014e001424987f90a550ba620780111632096e053836d039e1c5c32287190a5200ec94f883710721fe43cf84310d36096a008c01114f107e60718325002e1c5c32287190a5242bc1618361046a48443e887d30fee1e6c90a81f90b7202cca0d81e323260ba436e868d0ce62aaa0fcc235081e07dc053854104be10c434d8d6a83ef2a9c3998a9e82331c64294801701c60c94207811903ee07e4190908d242a0df651d8733147d0c860b1836325fa11020fcc55f0aaa153c84690af242a155c5de80d1056e46320fbc119211a2eb490a83d88233423438b8627023246ac5d74119a11a00b41a6801703f215ec52081631f25038e192834d0e2e189c84680e3171604645c281f723562e4a0fbc40f069a005c38c908d242a2e3451984f10aaa1cfc1904119869a42340718b9106fa48543998b8c81c70d340718c730e2e189c90a844f18e1038e192834d002e1c5c32286270e3214a4857908d242a0f4c08c80e3041a07dc8d58a6883ef124c20780a708621fcc84e81f72356314a106c40f0dfe31dc63e8a63189e16e485c80a706ce08345f640e38cda1ccc63b8a6301c6313a08ccc5114ce31e4a2e811887a700b42638716864b00b41a68017235e0c9490a803d18b20f4c62f85f10ae6311a2f8ca5f02c60d9c7c9450586da073c7868f7d269e05d49628fb6864b0d3400b91af064a315a227c733235631d21edc73318e90c9690a803c85a31ccc23242158586078e1b0821481fb486c0b9402d8e3246bc0b080170a5200b42a7921501fa0b4401e840f0a261cfc0f1811307b5078e016854f01fa1c642948161002e48548d782d1007a103c289873f111a42bc1a6908d089e0d040f1832925324bec28283db064a19b4391450597a22a849588ea4864b1aac36686d30de229bc6588b9d0bfa0c92168c0fd242a00b42a78719069a113c866929902c2005c38b86450a5242bc8d783db05a2316463c8c3f081e19b4369850485a352bc417800505a21cfc25886a30966144c269840f075e316c62a85c90bfa45821edc37d02dd03f690a834d01fa0f6c63840fda42a42bc1a6908d089e0d040f191af25f6005c01e83db178e355407e8a9487b700b438c91a30ae62d3a1e9c34d002e46bc846803d170d04ae338866f0cd6306a016c44f0e2e18bc31686270256180c30d802c86032f1c3998bca85a72e341688b8a856f1b7c1ed83d323e100b6857834d211a113c1a081e3219a46bc97d8017005a06f679590391d8206540de402da35e42bc1a6844f219a04ac30e848705a61c5c313872b0652005c84683010be617c40168625056e07fa2f8c5f108ca1ccc170855f17790c0638c91af25320d3400b87170c8a14a4857908d06fa050c5208bd517262edc5e694c1081e15443e88bc50fee225c8c442d38e2e04ac3018627215e0d34846844f0682078c86691af25f6005c317862d05a6186c180861d0c4b0e7c9a6943c8c3b1c5c3168627215e46bc23d8481013a026426986c32126)) (q (ReplayFast.packedGroup 6 0x4460491431935004658b801119a61b3c053949101a63af42d08e98804f075466e400f800a00d41c084b90672083c1bc855b03aa00141c08035041e0de419c855b06861bbc38186bf23a2135c3898003243e12c421582150bae29fc249949080130ce419481c3000a0e041bc835f211a15940048b17022613fa004c4ef049a2e045d182f117b9000e01a8343000a0e0437787030d7e474426b8529097212c41c88339041e46b40e18379211a000c86b9147001e01540048ac3004e096c5c38b8b170a2e4c14a8222804f16e40e1800507020de41af908d0aca1b2c0138bab175200fc5ca402780b213bc013405997aa2f345d1805b1789009e0138223146a219c0e8402796f62e6c11b81d0801317f419c80550652070c002838106f20d7c846802d04e2050c0a68d55152e009c0044055838600141c0837900b2020c16281cf0b163112007c6c30d0607149ee83cb018a08f2001c035068600141c086ef0e061afc8e884d70a5212e42588339041e46b41bc908d000642e4007803d80aa00f45c182c517090156357805904b6015404182c5187a31040ce8c448107313c07e850880b3020c16182c101661422007c339065217f40e1800507020de41af908d001e00b41388143029a01646aa414d846a070c002838106be07dc0a68d1915520c6c6a741f7846a00141af82bf03ee052e0b1859728ad050e0a18ce50e6633b2016c35f04b600b46278c5301fb1ccc244402d846a00b463883db18e500b60b1834f0fa61cfca2b85110b163182007c00507020de48468ac3001e096c5c58b83170a2e4c0b1838905a5003e2dc81c3000a0e041bc908d0aca1b2c016800f17562ea401fc05b174d00b65cd8b9d173e53145cc400f801e2f745e48a3d0712088a007c7010dae4984410800f007e00b45e5403fa3f2515c51b400f9476515c5e34003897212c419c8329000a0e0401a820f0bfa46b40e1837906be42340018ac30b7200fc2b286cb007a1944007814b173a2f3c5be80fd2285003e58b8b7717522e5437f800e8297152c207814b146a2dd45cf816325b5052e02d8bbf05e22de201fcb73171e2e0c1788b84807b0b0c2834003897212c4377800506720e0401a820f0bfa46b40e1837906be000c38d91ab0e5219a4342854f029600f401f82c30582176458b403f80aa0984162803e80ab30dc1628c46807b0ce419481c3000a0e041bc835f007a08342dc865300aa30dc6238c5d05e22fa202ac261007e08d41098beb00aa290a01fc03f14ba524462642619872310469f8c3a84270bc41c38c8128922992106c20d18b500f619c8329038600141bc835f04e2083401e8cc719420e1c609420d842608346978d3d1a7e3572109cd751a6e34fc6a6420da33a208c415865928ca524434e82ab14a1052e19c8329029608340418270841b3164638820d18f1052e6588d6918460bc467240838586052a001d08d235a00141a0860f00fe02dc20381c3097650b401a834307021bbc38186bf23a2135c2948339097a1b0c09a84b907260e44194820f0bfa0de405680030d56020c2ad814d0426034a0a6c26118f9020e846800506f20e040e18035041e0ca419c8391072612f425c87030d7e0d04361813506861bbc8e884bb285a183c20391ad00fe02dc2fe80ad00061aac26b871306be05340e78b170a2e050c33980110856020a0e7c6ab06be0b0c162825b17ca311484a8c3c800717f40e782e90005073e13581cf014e3b0c2d28e9c839f0d7c0e7426b8ab609ac0538ebc800747cc8d68002839f096c13881cf154d09ae1af825b04e22a7a001c16f0afe000c2ad82f71f51083e2a38a4e806b46b4002838106f21c0c01a8a4d14a600ac135820f0a8e1bd426886dd26da049a135c3390dde07e2107c005235a00d42028a5307020de4381929903f21b74307918324920e82056c017000a0e04107826b183202b45f4426b870e0e2c653420f800a0de45fe800507020de41af908d041e044c13585d71fa633ba135c26b071a3f4c64b411389fa2eba041c6ff0a521c8c08988870e7e111c2924017800a0e0401e80170105084e2c58cd305c20b0c2af824d2836453a0a6c1c3052d00d60e1865b236643ec01a821302990a5e1688215a1f6070c002838106f20d7c8468553052e085452c8a73155a290455882ab03d90a5e66d855119c5085687d91ad038600141af908d058600242a882ea8427153c377872905d1053601a81c30cb643ec8d986f50db60ba201ac1c30cb643ec8d9814d0dde505c01a40fd973a0e1c5be40358e0600141bc8381075e002c32d90fb24064a640a686ef230a03f401a91b3038601062bf82f700823ea20a6c0352406133432d90fb23661714846800507020b640e183790dea1b6c0b7857f05ee0b7a069c55b079e034a090d1ad2366020c90f80050702423463e8bd51ade0ee46b840d381a62a945ea8d6f1ab633ac2dd852681a71c8c445879b01a629e46278ce71756512c60040d38e46221c3e6835f01a6096c14b8c3e81a70b0c908824c810700141c0837918b2344c15f8cc4806b480c00291ad243e14a401a81c32262133432d90fb23661714041908d07020b641bc80d3020315fc8ec857c81fb0b3407e40d382420e441c986ef0e5205bc08c80038006168c2cf8f0b1f9e3dec7ea8fbf1f723cf4080814f07da0edc983821109c2) (ReplayFast.packedGroup 6 0xb7e7088cc085bb4a94a1042d985b230943978c2685b31ccc39a8c3285a70c1c1828f4685a30a2475442998a42097685181d881bb037412e89ec8427084c126c7350e662dc2109cb5b0e5e2d720c9c193017d06660cc87350e662aca0cccaa50e5e2a8a0c9c0fd032e035a0c8c29921a90636313862f053d05d60ba818d03223c240bc8efe832309340c38ef6831b05d40cc818b042505d60ba8f05049a3c920bac1991f9605d47ce40178322005c7bd81811e15005e00b818d1e0106467d98f3502ea3f6a0bdc17b02f2064c6f6417b9c9205ec6f1408f811e06441688e8b032e3bda168c185030239e20ebc1d70bb5093e0c0824e837f00940df9064857f425c917911a82e704240b942818502414a15ec33b07450a5e07e80bf0302077214ac37721fd0a0622e8ef0836f1b2401d4189836e3bf40c48f76836f06dc0c481771d0106de0db8f0684ff0ddc1cf426b8d2a1a6c80a426985aa00ba133c8eb0e6a23f20ccc199049a06047ba41a5a28e4a540d2426195f22adc1b48ae683e707cc74a425b88224cfa0c8c86b011e05ec0c88e76849f065c0cc8e8e841b0cec17c41e3a76a0ae488b4143841a14e4106853116a1044e0c781e31f95035e06b8697022503f60a1869701f9088e36491cc817f02fc34d8695204502fe810869720c1023e05f808e80eb1824043407380ea01cc111901a849b06340c9817b1df507de164947a831f063c0fb8eb702ee3e720cdc18703363a2a0c7c1790326063a106cb2b0a662c8a0f9c20d03e605dc73d418982ea06247484223851a3fda10ac5190a99084e0bf8f78841f4bd424040c583720d1a05fc86b1dfe05dc7414065818a019405f93ed1ded08360f98ef883ff3c0c6c78db91b1205d46c641f7832205ec747418f831e3a4a0f1ce9f03063de20f0ca6315460d9453c407580ea01ca0eac6290c7609fa08fc11f0161074679181751f31073e3169250838b189ca0a41c3839e070c0e28e7903363c220e7c1cf031e062c0c98e82839f4cdc0c681911cf907160cc930b1d3d070e74b930b1e0906de0be8e9a836b009404d9380834b1a1c8f0419d9e9e40941878ff8829b2ae41b28ac8806719243268bb4806300cc01b80311cfd052e183830f1ff5039631794a281c317048b74049808a01240238f4481bb1ccc134404f809e021a06dc43717f5035e75886951d5d035606b80d501c2036c73640d59d36035476a40d781ba039406b8e7481d3012c074808682873c7c34a8f1a813b10141d4809d0c0a0f7a04fc7050cfe027c212413d8ba2199a09ac05107fa021a090c04507650466143828b1d91044e34d8ec481fb1a6c79840ef8c5218e4225406388ae018c3ad82dc81a72bfc1c68ad2818b01940c78868817f05fc0c18e7880cb45d403240358d36094c01a40b38ffa01da056c15f01f207d2041c23b0b7a197c321408188064c0203dc2670376076a02dc6390c6211fa02cc5d509da407a02ac05108020fd2029c13b034a499201ac03517590106040943e807f122ca48403d82c60cc201acb7f17420bc45ed402b89064cfa002c02503c1000e0028381235a000c8d98547041e00d452986f909a20e4c8ef85b700564e2a001c0050702000c2a184b920fe00f437c8035244500f686684d0803f1b6ca0b400380061b6c39481c30201000e0e182e9000615fc002837902de3ea417b802d0e6617bc004cb4f02c62c62001c005253200241c8800303860ba42bf800506f205bc00f8b6f005a3ed434b8f88805b361458e401f85d205bc00f80408013002437c402784a62b1a004d2992586002200fc5930bd9005e0bd81751e69004616182c5188900260018005070200d48468009002e4bac8468005070200d400180090022005e32d93050dea00a435b935309a500460028009070200d4107936d0365003e43784d28013000c0028381006a083c8d681c306f242341d0822d0dea1adc26984cf274e1c4c00485df260a0fa419182e3004a00a40da807b02e60af4141857f05d2004405f4009a74e08b48f9860f26da07fc203812721a20a0c01482010afe0ba4004813d0bd23eec0db80be80130ba40204003800a0e0401a820f0bfa46b41bc908d0e060d041a1833907220e4c377800309a6133c0f182e323be47442a185df003a008c31d863118fe516c05a91ab053e07d49c680ad0ab6093a001c6ef000a0e4c1c8833906860e0401a820f03860de484687030d861afc25e84b9026a474426b8713000617148ff921f0bbe4c141d69359003e009411e93f7001242e414e80ef0afe0ba408c800f002317a4020400f9f9e3f341408f3c801300141bc8381006a1bbc8468003235a487c19c84b9041e070c0049417007900260028381006a1bbc0e184b9041e505c0028379070200d41a186ef0e061afc8e884d70e2642340019305004a4fdc2ef81c7235a487c2948339097212c41c9820f0bfa070c004802d001e004409082150afe361408c85a31ef5004611a83390652070c002835f057e0f3c00892110fa21f3c8a2879b0f62223c83d82e50d3e0c5c391805308c900461c4838b17ee052c522400f867200141c08035041e46b41bc800f002e332c5fe838d1915003e0028379070200d4107833909720d0c37787030d7e474426b8713000646b42fe8529243e00240138b17211a4c1401280b509620e4c19481c3001e))) (q (q (ReplayFast.packedGroup 6 0x11c0228dc483ff02dc2c386b50d7e18ec31486f10dea08bc0aa80f102be0bfc1e284f506720e4c1cb926b25824e640f78279088253447238de11b920f9c20e41558d6a1bd437886bf016e002c1d785b5015203d421f937b276a0fd426940b78d6a1bd408e815d02aa18ec05b86c106b902de35a81ff01521bc437a8545023a0bd425280b701e649ac61740b78c7618a413c945b016d1296179945b185d0f8e31d945b20c90bfe2a4908d016d07fe17f84a5094e07fc35a86290de21bd411790f905e60e441f18384894f4f1c2738d8f03063762252d1a30151097e1b3825e893301c403584ae82f705ec7048ddb030e37f20fdd0df03f60c7c37593f2892f05bc3b690e088ab0d9c1b98b1a888b2c1ca378b1886db0db457c4443838a09dc0e787a503bd04f6221813c8143028428e816c886f0dc41b98ab687030e0429a853716550cb68d6832c87170ecc1c5833687f710fc253438f86e2093e1b58ae6830b093c73e81851df50e2e1c5834706e22b9a196d203242d0bc656f8b6705e22c620ebc1d70795068e37281a3071d0c16011849885c30cb4296853716a109ae13590450d2e4032055c6df09ee13e402885cf01550a1e14384a481a3462404e80d083033c847c98181206d0676182819d1eaa0c247fe40dd81ba0b821dbc445078a1be2183d1ad01690c160ce8307060a3d0a169c1971e41052e0a582d31ea10eb69d380fe850f0a1c26e428b80860a2c3a340978c72025a140c437076e131a0cdc4f700a20fea0c7ceb7092e3e72089c113031e066c1d641d18502115422d8eee82f305e40e8420f8b1e083a275cfa303063aea274c45b1dd901d6303807483a307447e344e7a78e37ea0c5c18b252d13761458ed882fb3e64791817d1d6906fe0dc81be83174204970417989ba05e40c58efc89bb3ddc0bf8f068387024c0e144c7886e319225dd04909c23d6a252cea71db9128e7cf8f2702fa3ae224bc17d1e49124e78b8eab02fa3e0a0adc15b23a111d632684748923474c8bd441586c614b425982c302c61052232c19520910cde19b837106d62f9a220c46508810efe30583be891b13742728f58882b10549c944898c160f049af40b5816a51e405b4483a40e52b223cd14907c911d6119933e80570f2401544718466104437f84710d521ab483a945488e3104437f82bb0956208c353913a88db08244fe446586e20dcc5c444638db2117643f86c924121844359444f8a8a113c2db84a3094208f41d086f910de0ad48e4860e88b33a1c759444f8dba151486b84670de91106636836d17850ff634182a284bf08d412f8797103a427483c419f8c9a08d40b183fd0a62103c053819e84eb1a8413a43d58d020f5430393de88270dfc93a432788820e9a146c28d249d09d635686a70d5e105428a423984f60e120c8c5330c2e07a48ad40bd879219d436a85bb096615742088413104620844018841101a118c22f82751a66139c2748691091a18043b9832703221d5c11c80bc888f40fc81e84df1ead104e2ae8412888321d440e887b0df612cc299861e886f0dc41b58c488867137c26e8f64878719741e140c5818a0bf2218c6d9048510ae20891010c2d1096259841b8b76090a061c6c901850f0e1e19304882f0f2406644158e021882209c163265d0ff6259945684171ad410543ed8d8e20c439e85c929061c42113c6c3044d0fae162880887d3413434d901c87b70e3419543b99f263c840be8eb283af03f40eb80d686f30b4475640978e0e18b431a8417012d03be00583af01dd089e20a835c84171b0435f820a83b7089c0ed436186b247d2130c5bd0599020e041823b26f906ee0dd93d6829b09840a6836106de2c6a040c0a901010cb65ad853316910c96192832d06f10e6638482b123ba0e6413b81cf038a020c8404173812605ca040c71901010cb6192837106e62e32109c32d04260dcc1b58baa84272f4c1b38ce8810302041098b5883c32d6c0f0836b06e2313a1d6ce97030a3dd21c0cb5b0a722c92196caa3065a28ea1bcca6306de28ea192cbd315460db463d4081864a02042bf43318de20c8e35b84ce81030cc404083b92819020638c8331073a0204988830103860c8619d90cc81030ee41ce8321064a146c1d6910f07020c040e18847099e020413b430183320c02190c39d06760de4191832086f30ea4399873506f10f66a2e8a7c87a751745d6836d18a10f3e50b8a2f071a286a1e5c37d16dd0ee620b841b09490ede1b18cd0876733d4629836b19110eb62368582875349345338aaf06ca29f21d1c4b909a10e0607a877486fb2c1c1c48b1885d70bac5b740db81b62b421bcccf519110d3693586b9210d0d2e67a8a68868f528458d433794ae2fc46034331866e3bca192c325066216342ca8fd6866f166c2ce85991fa10c962c483248663418c2d18fda864b16642ce8fd8864716642ce8fc88643411c2d18fca85a30c841688287051639ba168c2d11ce50c8608c817d06370c6c143828b1da10c6e76982891f01046608c8f1505123b2a18bc04b00a211f2180d2c715610bae58c838b15bd0b96012927e85c327845078731140d0a4e8cc8292843b104c8cc41d782fa07720c8c6ff27c50046008850880f3158403c409b8136064202cc22900b1039e30681d6818b087406240cd8cea033202ec0e700b90b7e16f8733066d) (ReplayFast.packedGroup 6 0x4c608591df076104865598a8715262a741a5822314d1035606a84d30d6e462429d85b50de2153c2fe80ee823b2acc5438a9d14d229fc1a58d85018503be5118a1d145a28848d3872f104628bc420932d143e34cc8a38a2881ab14ec29480ef01a903b600580ed0525035626986b70de216d42a784b123124a6493580d516e22d445a28b2b16122be499686ff0242192c20786d905822ce44118821020600ac5b1860516d1035626984bd0d6e1b0c2588649026205840b7876d251204dc99687272172189c33f8355252e0d7c982811d10fa21d43cd881d01aa04842dd8b3d160610c4577413796a62cb42418afa8263134c35b86f506860ca4258822700224cb485c914702620624032869b072207ca098c649026205e41cf869b03c6182c09b81210e7e21fc904824f023904de5888ad9160632ec5a6413186be0e14137923b023a21d484e8131103a0482098cb1115b245b4581411da4120e9c57940118df62d1c08e8b0b15f6004439f846282430aec0978b1e823b2d4c0978b2c81df16d426986b7231214ec29486f1253249ac07780f38e5e2d445a28af9019e2c6c1b1817081df1cbc336854f0dfa12f436184b116a22d145958af916121b4409782c110421cfc081888d16c61c8c302838d252e09241138ae1260a35f495d85e681ab2bd45628b2728962b72069d03308b63b8a067c72f16360e2458440b9965a122c59d40b786f607da054cb3909162caa031c72f00c60152052cb39168a2b8458483ab16d1023651680898e5e28ba031c48b16710156594872f1655011e1b3819e808b46949ef403786ee0e62017c265037500360da91e08017002c0468051009a003402a86bb114607bc01785a9041500be00580550d6a18c445680030e4e00bc45f400ba0ce00340af800b01f207d48cd402f8e62079a005c6b50dea02a40068397008e1ad402286290e2e0154318863b0d820cec3938355274a09e4005802f006d002e35a833b274a1bc400583af0d7e0c141f14047801a16a435a86f129ae4804318872b02ae011402a863b0d8216f431485bf0676388c19c93a506aa0a7c99e8279079e07bc50c8a91151a2a3c53a85b1146d011635a86f507260032017c1e703324b1a006d06701a6047400680cf0b7e170c0ae90d1066a4d746d6810927ea0bd40228055008e03549c681d500160ebc31c86290896011402a85bd0b8617045408a9f115a28eca6694c9005e072c12b80891b1e36840a880b6808f4dcc0318e691159003602a804501724e34006863b0d820d6c3148717023a0bd40ea803780160ebc31c862908962a0410994c8801b4e3400583af0c7218a405c844b014a047417a804500aa16f4179835114c62a0454f88ab001a011ca6681cd006d02e608e8045271a1ad402a863101722a843938198808b1ad437a804501a71ad42de85bf01a61bc2022c6b5008a1bd201bc00b006e1d1469a87511c0a37640988d8e816f029402a800b006e1d144fe87511cc6504c6d04045823a02942c3833b05ea002c01b85bf0b864e9c006804725324d7402280b71c0e37cc2368df4816f01540058037035a34d43c188151a7638741048e2a808f051402340a580160fc41f98e6281471cbc1a3406184520be202ac6b50dea018435a86f5023a0c8405180550d6a1afc360913f02ee129c08e80b70d6a18c439586f505e60eb417440a380aa047405b86b50c6218e435f86bb0146033c9b981a900e2014420c81ef090a082c4dd83fb1cd1028e35a86f50d821afc02a86b5227e02dc05480a3014a03bc08e82f500aa02dc734863b0d820d6c35f86b5227e002c2de82f71bba37c42e38b54814b03bc054811d02ba1b0435f80550d6a44fc0aa8e69023a0bd405b80a5274e4a3493240ef81521b0435f80550d6a44fc08e80b700160ebc1a882f3060a04dc734919b014b1afc35a84f90c6218e42df85c1285a1cac23d81ef03ce4b740528d2080ab1ad437a811d00aa018c35d815d219a4fd4105833d2336146405b863b0d8218a438b821501de516c9bd8355065d018e35d93a91a82082c28c923302e5015635a80550de9016e270806280ab047417a863b0d8218a402a84a705e6000c1c8835d0471015635d820b023a057435a86f102aa4e3405c82f5016e002c01b83af0d7e18ec3608e2306764e9c8ef8305001a007402d835b07c607840799357057237ec7238dc91c26388402a83e71bce0824090405b82ba055435a8631190e1c9ca2d805a82ab10fc07a93b503e902e6314908d060e0bcc38b405ba7920154058805b0ec10186030807f29ae466a030c061016f02dc35a80b881a74dec8f140b7816e16bc05b82ff02ae151c069815482af1ad437a86f10d7e055c27a415585fe047435a86f505ea0ca405b86310e56079c37881550c761b0431485bf0b8250b409d81ef072e388c9359299072609ec8ef844106ba0a7c0ff80011b2e00d472141779c1637bc0bb8da482af4804a6b40d3816e18c439581e700160ebc0aa86390c52112c35a86f50de218ec2df85c102ae50b423d81ef03b20e5c711926b06720e4c1509005088253240698e3c83ff387c3908e14814b029403c8db682ab07fc049800b075e1ad431c83f502aa03c408f80b981721bc21fac6b503fe18ec36083f5284e1bd429e816f07260d521fac1ff0bd60bfe05b85b4808f381c0a48dc2808b)) (q (ReplayFast.packedGroup 6 0x33ca2a4015893a127c1c1849f093a4a6411e86f50dba005458d8b4502622db2005c00b02b50556005943a82a3002ca0f409f8016027a029c00b00a5051600592c8826f002ca104121801644ba08ec00b2709042600584b481ff002c8e840f380160b32077c00b24190356005931281a3002c43640c38016438a057c00b0c8502a600586c4807f015400885a70a520284054850d011a34a494c8b4516562db45848b3909661b4401f84ab15920e348548ae08153121c24e849f0a1a4a6411e83830dea1be436e85fd168a2cac584819f16d212cc097949110462b2442090a922f62b82050cb7100ab151402a408d801612dc384918d01fe056416e4055811a00442d38529253202bc05b80a90e5e028494c841300a902a6286816f090e00b415280a9163a2d1c596836b09663e7ca488144816f03fc8b0926501a102be94c808d002214a424e849f047a0e0c37a86cd0dba030c02a8413015e02da02ac05501aa058c3978b1881ab103c0d480d50abe2c3c55f8b4304ea178a06ac72f079605dc58340c38022143424e849f070602340168b1d168e2cb45b78137008e0422046c0110b4e14a4061808d01aa0eb4068916081ab035439780a181422cdc21d8b4281ab143424382a5168e2cb409b8afb0966195486281830d920572046c33b011a1be2061c011093a127c1c180110a524a6424f849d047a1be437a808d0d9a1b740578b47016f1cbc5a140af896602dc3978b29160e2bdc0578b66816f2cb457d8b0b16d602be32a841a811b0f441ba82bd024a108a008c5450021019636d92a9254e0b3c33f9289015e41c202cc72f169d005633686731afd0046008808d0a76004400a92050b6a17f42a780ef145500460328011002a01642da853b0a9e15b405b80c30172047455740c382de2a1c53f8a891b0a05cc5584059802a28b4008801500ca14ec26680b90b6a153c02c812080cb16d400a8a2d002a0044005853b09924a942a78709036a133402c806501731cbc51540659ace2a4c5598a87153a29cc53486d90966469c36482c110424d940818aad243e2aa200ac01500ca02362b785b480cb16d494c808d0022005426485710fd2030c2b8854f0a7648142fe8b5116122da40328b451672104436b8416811b005400880b90119030e371867f219217ec2fa90b3038102362b887e9099214ec38283af0a521b6c902929924da42e42fe81f90bf2023205cc00b0022005490284c90db612d4382918505aa15c43f490b9254a1f542fe853b075e14a4046c5710a9e023457f8b01160e030c136408d8df602345908b2315d22b4c59384b3036d02362a786550172030c1368b4f15ee2d0c1b8808c81871fcc3fb881d10fa52b457791a715d902e62b8840d16622cd457586d50849005600a85b480c710dc1b68ac8802b004400a8062816f14ec26481b50b09018e26484cd0a76153c94c8059015202dc2b681b50332033c0318e4e816f14a406a80f316d902a65968b7116a60ecc57d802d018500560a89097002901960548b6c806702e45b7401582a2004401984cd00b20e1400a8064806700440a884cd016e1c242a783af0a5214ec2649299036a05542a7852900aa03545b68b4516a22b2401984b3081e029c87a812e82ab2dbc0aa8b7082a300440dd91a321520cfc1da851902c213242668529036a016409b80d516da19b40a841bba346004428c816100161c2426484cd075e14a40da92a500b204dc02a80d516da2d145a88ac9006606ec42a40d58e5e035205bc375016e01920ddc0a728f906d6005856d0dbe46348b08251013a13ea02cc33b0df249ac19d834d0d720dfc02c82fc83530dcc0d441ad846e08cc55c41a986d62ae209bcb4716e22d4c2598136833f2d142af8b508313144c42a840f1a0902960528b7082f3477c085835682bb47345a3408d8d9251d2015c6d5005500460088a2b011a05742da84d30d6e462429d929924d62db406acb070a9e03541be925303122d3a0aec08d0b6a134c258853b16de4cb49368b4f0a9e14a492b850f0e7e21fc5b680a1965252b457b408d945605e436f84cb011a14ec2da918d0a9e05740508b6f03334a649388b0706fa494c5a7818916d905e62da84cb011a2dbc94c8b6d160e153c29d80d506fa05e20c4c809163105e65a7817787d62c6206ac54f169e2ca45a191a70e7e21fca56927715ed004606a84cb0022023638286db240a055c88240118022023208ec70924e204743978a2c80230354265853b0022458436f918d22ca055c26586df231a0574050816f02ee1cbc0318b1b16a2058c6f5417782de2cec5968b1d091636146f54173891637aa0abc00b02ba0bbca1d40a180161c2425a91d0802314ec29480a1002219b43978b1b16a22d1494c813182c6033c19540118b6a153c94c8b710a7614a45a98b47165a2c742598047002204262098aca8143002c29d85b50b0a03542a784cb254a04c40ab8109092a028495d83210df21bd42fe86dd285a1d4c5b88b53168e2c2c5968b6b15c6513c8d3415796e216d42a7853b0a5205563248b53168e2cb48d3873f10fe48247948afa826314a4336872f02620584084849501424aec19086f90dea1b74a16875302a32d445a28b0907b62b82098c72f0cda153c02a8b51168a2c2425986d1025e1cfc4468723071a3ca4570824502620d720a2c37f1595) (ReplayFast.packedGroup 6 0x2c3c12f8b20849f06bc0078127021a03dc0d18213099d003e07b81af0346084c1cb800e847b40d48198f21206240bc0a783a50f0908e61588395072e05341d891dc83470e5c37c4187830e0dac1b38bde830f2eb41b98cf0817f07740c380be822304e409f84c30222068a0f8c7ad03e108be397800884532f543978bd2844f1a6c1e54223a006052c7ae8309204d081e07582070a4646640b2413182622d4210fc5ad2961084e116805082af49b436d800a826f11cc3728705096e46348b0928f0686055c09b918924de451c3f1420d83620832105c6dd24f2082a106c4a909b6101c198420b8e0e1bd429d834301fe0e8a092c33b0dea49e42a2834d0df24c94191812525d608a4028418b83160e6a0bbc6ff082205da0acc23f26424b7c0ac81de84133b1c2328f32828304ec0a084d083ff20fc43941fb8d120aca0fcc56d09e907dea3485b683df033c2db41d58666506418f86ed0275031611580c483a31cd45b84169a4aa0ac402b80d50105022600180891459045636e90d7011e1bd2044ca2b0076022200cd06f02d20064003403b94561b6c9058003145a1bec39a86f1008a17f42b7856b253249b485c8a211446286c50c8a1709661b2401d8a290cfe1c9a076c0ed054d001e00381148393001c0f741bb800e07520dbc0070375004600380108323001c0e44015800e0052067c007019d02b600380ac80eb001c03a416d800e113a090c0070c3103760038502811f001c2334087800e10e2038c007085901be003842880db001c392406b800e108a028c0072231013600383f88097001c1fb4021800e0ae200fc0070799007600380868037001c11e40178e6a0112003c00311ee07e412a800700362382003c04b00a2005c003847d11b5006e47b846900360114003801700a2012c47e88ef049e0f240e8801d20aa122c2a288d6803b005c028804b03ee137c0fd401b800e161c90580dc800f000c47b826704aa005c449806d00d601bc038801b11ee2244470890308d215ac0ff88ef11ce236c05e88d5000e04840c8924711f9006e47b872f000623f200bc01b002e01ac03884ad08e601b4037820a8037005c0db8017009a01ac038856d0425005e0268223044e005c2d58208802f089c11185b3002e006c113804d0a36008200dc2270446013403580710a4612a4330820c802f088c026806d003a087c036806f00d601c400f890311c2239c2af801b112600740b682270446023c00b93b509361612113c2230a8e0132111c06d00de01ac038801f0417098c48141f38e66011200fc1f3003e239a0f9c04d00d6014402580710a3e0ab4256401f809a007c10590f900d601c40f984ac803f143400f804d00d601c42b882138a9212a2026c893044e23dc44888fd045e013410988e1047211a42b8856b11de236c0c888e7017a048446a42138ade07e2026c22f11fa23dc113806d00d601bc038804d0ade088a026c8fd0036224c00e825102da084c4738227045e169c4708239009a001c0b188d484a308bc113856b0471093e44982130a7245fc84d88d6845f08bc11cc1f911ed08be8f3846911fa089c0358071229646e439492f909521adc8c78190844f099c47b42238e5e240a0dac1630369008601080710659087e8d48126809b01440268faf1f56138479c4213912614e429988d720de239a0c8c89311a623bc47088db11960644473420d8a7e1c52105c06b00e2180c33084a8841301ac03887150a92180c25441f980da01ac037807112061cbc47e41218dce07e2003c0070b9a04820ffc571062d07ee274905083f30b3c8c041f780a2012c0268f6308b63b320b5c6d70981045608a826902d507460e888f283eb525c5b641f38096014418b84bf0931066611b819883df16a406741e38d12442a022c003008a2d6c0f7929116b901165ac804503c62d72022c04500062d6a022cb05144a07cc589836b008907ce36d8b590c921c2c51288eb03422bc40f9883d0e7a48241c082e1077603420f9d14716ae42e456d86db092101165ac90b915b61b6c3828b0503e6153c5128345058a08dc1c3916d10121f445a487a3108215d42bb828f16ae49b433f90d70972034407083dd008907ce0f9920b16b907ce0018b5b03df1cbc5ac41e786ea0b2410641e380061cbc5ad41d589a2135c08b850310dd043e087923c810709dc0e281cf010507360d9853d02da05bc08a9236839708bc1e241c9836206bc0434011802216da0e0c6890d061f8a0ddc0cf0b65060e10f81828187030c52440158b5200520dbc04d2321066636a8198818b0abc37392a928320b1c199813b018906d61b590b5046a52cc1a7873f295103be36f80ee83330f242dd87010966104443291c1109a1ffc146861283130ccc0fd418390360b2a06dc0db16dd05de337884882e7088498740db9686157c5a740b781b60c4458e4079854a02dc15280790abe2cba0b0c67908e1057693c8b6a82b712cc255415980fa0894a4e40cf8a8e005201fc447091a12ea00ac0110b4e482c00a803f0a762d4205cc6d5082d02de03c8b30807f00fc00a853b00b102861c88354807f005429d8b52802b00545168015007d01560e482b6807f02e451740158a8a028401f80550022169c2948015019e4a6405b40cf802a04c494c80ce8263058c58d40cf8a1a34a40c4873f111a2d145b68b390da2)))) (q (q (q (ReplayFast.packedGroup 6 0x4b14a0380b10b1e008c04a82a3024e46ac03380290b52083c01a4067875203f40bf81dc806b09ac1758ee3206640e422d8b3680530a5c92682eb0301004603680f1043e01bc20180b10046049c26b4001806a000c1c9800f02f200040a681c5002246ac0d8813080030ce41c9834100160e4c00791df000200a4086810b02f20ce40fe801101d603e402e826b0d3639140aa405d888a3b8c7fe828915bd00d600880f901d60d0419c83930016000c007803502fa124c03e869b25fe4b3405b81d3160e076c16884591e7e094c5bf4035806a4b340314035829a0cdc13b81c5103646ac1c5837880230d0419c83930016000c00781b3003a00d40da8081002201740e292cd23560cdc1d4838b06f23ab495f869b024213aa008c3410672007401a80810726002c007801100ce087c03e4081a3be0b8c2449346806b0d0419c81b3003a0e4c0058003001e09dc02e8011006a087c0378121041900d61c98277065201f48ef815721ae00040768eb31fd600d4819407d89260ee40be869b088900460d9800306720e4c97f80b702f2446c1ab8361256a021c03386370c82092c35c821f002a12040cd801080bb000c0314057960e116479f805104a62dfc08c81971dc901468038f4b061e3fd2024c44500123e4a008c0790945002e0068359001e012402881a50022000c14e821f029a01749a9802904021b741fe863f00150036007800d048a015c02881d30539015e03e8172801b0b941da800f00ae50f492480eb001a0a7410090f10dba03cc091407582de076404c93f72105015e0b7800f00ae088412e829c80af0b940078051032211ac14e4051801e03ac0d9805100ae4c3c0ec8245214605ba02bc0eb0366003c02490b900060d64008814d043e16a402e82e300ae0a64053405d89260ee4113817c80a303ac0d9800d001e012485c800326b20a6c0e9809b029a014400885a900ae029c383811d233202ba02bcf831d1e3df412b8253159501460b7811d03b10036007818d26c6074c075801d001a0b940ec83d504010036007936301d606cc0018049031a074c0a6862d0c4e42e4008821f0b52015ca028023001a049c03a805080af00740e9800f07aa11ec9ae83c50052049c028c1d70771012611d827d0c56020a008d0b90006012411d82b10022015c075801d00a209dc0e281b5053d014604892dd0f7241941ea9340802305d4089817b23be1b7c1918023010213cc0084049a172000c0248175022605ec05a86df0646020421e80108093000c1ac814d001e07540248067283a21e4012820105390126007835921720a0c00191df274e043401480230002080414e80eb040e50140d98121011616bc26780a708ee01447d08f9b1f323cdc024814900b905ee0bd81e181fe05d20eac6dd001e07541fe80eb21ae00720eac63f048e03fca0e806683a7003c9aa81fd040209141ac83fd03b203ac1ea801c837706ec11f911b01e2500ca139355246604ec9bc83bf0035074606b819501f9059e0b380da837708fc99c8277027642041aa4179a19a05e20dad0e9217e4d6c2fc41a7833e2dc20d1c63d0c66048423d418fa4d6063a0cec49b28bd034642b869c800b00140034019803203420c7c5450dea0d0c04780ff02a1032e1e480cb03a5037e2fd92bd0bed030606f80d90181037e76e80df1ce106260af91c682af1c140ab415180fe06ea091c3b502a102160428122830f14cc0da41858392085209dc13b0735060e32783ec82a71bec22e414b8dfe10aa09dc00f0739032616f8b068147028c06440b7821e02da098c1e107520c0439983b2801f0e5c00780450006028c0988735220a2dc2098c00f008a0e5c051910516dd041e0018ae081ef000c58d40c983a22dba051c73100d71ccc02dc00316d9014e0018b70809f052c111402f847a40e2007c397220a0e5490a804f001e52040d7812702160d5c1cb802f2532041c0c893a7005207f407b80230192068c109806b078a016c1d4810d24be133c05181c90a76022423e807900a5016e0ce8afd159e0c447718f551f2640d4817903300b640c2091c3c128561772083c397226902de1ab82d7247901c60d390fe80cf06140c74053814e3ea2027c04f016e0222027c397072a019c038802f035e03dc94681d5044a013c21781b90dd60624029813b0d7a470c1eb81c909e902de1cb839500ce01c409182630a76125c794802f0306485416d858724da1be4053822d03220f9c05b80ed8146111205bcf811f4a041c7c740a3814602da053c02d045e04c2038c0bb05f5019e07b81af0426068a017c02f00ce0222017c1af009a094411c82b1056a0e5407b83970e0a4cb434390b3237203148a386b7264a072403884cf217e0f04333802f01d9019e0d7804d04a20e5411c92ed07ce0ac415a858701ee0e5c13181c90b5a151429d92c502de061c03380a70012095a053c16f005a2f8468e80a71d1d019e0b78265005a3a3c7cd8f991f1a054c34a850b1f42204c10983c50fc23e547cb842700cd0996397813104af3e4c3908f9e830f061c12b872f04bd098e0d780f7072e1bd437c82130645097e22a8ac884af534c5d7836b17c5095630586f884a30e5490a4239872a485411c424f87a60f6211cc2b1056a06bc1ca80f70552068c1e28239001e52049d38359049e07242a2853b09ee00fc0448b3d157e) (ReplayFast.packedGroup 6 0x7fc881409d813a3dac2198f6e813b027483184e520ad02762199240800b0014022409b8002022204cc62b0c7e09e204ac1a90129000e00181a6812f000c8ca40958006097a049c00303e9024600180a4811f000c0cf408b8006050a043c003030902160018ffe8107000c670408180062d1203fc003167101f60018b0880f7000c5a8407580062da2038c003070901be0018af880d3000c595406380062b2202ec00316c5016638384c501c1015e229929900a3005436f81b724e206bc0d8800122e602ac1db86f9080204e430491e8809300540db404380064caa01fd1b1257e16da01ac05916a500c623781d90b6d0056001856d002a1b7c92191c325324634378926524be49bc047809c805f00048c640298db649ac01485e1005d00a694c8735005219dc11b8283068a1bec583844511e223d457b82c503d21b5c364836525360c5417881ed0fa21f3c0a382170f462104930829122f605ac08280d909c60fbc8e2402fa28e00a639a8b66804f1bd437c933506450096337817701a1008e1df860d03210046115801125f1007e83693d9081100762a2819c802315ac032400d883e14ec2b392af210a439408784d522ed002e29980888003057c00040058006028a000c393000200140999427068201b418c80f10126073400583bd0cca5294a4f80e502de007c1aa400b8002001418c9427068201ba002c00d000252041c9800f0682004400183390016043c002920b003a05bc01180ed08fa009c09884f708fa009c0128d77071e46541f4402789ee00fc771903128e240e2011c21f07450076000834129020074a58821f02a2064200ec39300025204006800306720d04005810f000a003c0dd806303a6004401184f7007e2d0c01a801d03620372011c4f7007e00bc1438ad6803b03f406b819504d5001619c8341000252041c9800f004e00a4002801d004500a62d594b080470e4c00880012902008c8d586db0c6e0d5436180710672043c268851924de0402011c39306720d040e98027001600a41a080012902008a014c0010672043c001800d0726003ca58824d064a00c2011c19103920542008c341001a00041da8393001e004403f80f90052008c13b81c5039e06ec24082e526860f741ef81df0dd2197c1308240804700a400880f903620d0400680010726003c01182e50086000c19c920b029a002c08781fd0061010e1c98023049e000417281db0052004407c81b10682520419c800b088a40cc0de85910089008e014801103620d040008393001e4d5487f81db0086000c19c81d30046043c58380511e7e11641298bd117c21cc45ef40438052004407c81b1068200d61c990ff001a000400780030672074c005810f00c600c616c82df050e00d40284029802203e41a0800129020e4c0078339004e001400e8028800b0ed40b793432346146c0c9800502a900a600881b1004e0e4c1a083390016000c0009481001e4d540e981db00860c940188519005245840804031800603e403f819300620932021c39326aa076c0d88339021e000c07c807f290209ac01480310192093416c8051055608a2018d1472356478c3138685089a02742ef4029876a1bbc07983390006061428c8495020212dc1e184d3056e4bac09e809f0b01009e0008339021e0e4c1a0800b00060034a40800f160e008c014803126aa074c0ed805108b2009c79f403185ca468c0fe81db00ad00a60018023160e09dc0e2881b2356116400e83cb23460b4c75f4023a48a0ea400ed355088500461a0800d0002520400781b3003a04d41e283e707fe00449f284d68023161ca4083930022008c0e88025a42a49140dd83a8804700c41c980c104d6008c012872116dd009601883931dc64304819903b213240d479080d30086086403440238182082480990391e4e412c7738219029e0a2a008d32d21fe451c115934307c9003600083b5072603549a580eb001a06cc18e816f0a7601d2000c00101e207ac1a08003002202b406e81cb00460354048940725ba08740d18015023d008e00080f100220374056839303d6003c01180252356163c9628545101500960078025053a008c00080f10022072c056800307260afc014814d07520e2c19b858f25ea11fc14080352032405c22b8ede806b1a6c7748289200100a60568393067203b486090330d360172012c00101e200441a0806d0726003c0df83390c0e4d72011c00100220d0403680230c1643a2011c00101e200440e580dd068202b4001806d07260afc0f5800f053a008c0128339010203b401781c90301009614e814d07160cdc139860b03be009405894a5014e0c6c7c24023800203c400880dd015a0d0403681eb241646ac30581c90c6a077c012811e8023000c000834100da03c41c982bf03d6003c0088023006a012438280d5034a4cec014404980f6012403390e903720212033c29d0f720a7a024c0f107260afc0f5803504d601f2011c393000207ac1a0801101e20afc0078003004600d4135804900ce01f6175807d1f25019e007800106820e4c0f58011004603c415f8003006a0124210806d07ce161c141806700fb029c04b816480cf3e647be8f83042207c41a4404981e20e4c15f81eb0e0a4d2406a81a5005100d61d48067185e02fa014c39304d60ce40244023800203c40f5800307260d0400882bf001e)) (q (ReplayFast.packedGroup 6 0x1b3c37886df00b600c444488870f761f3417681e50086005c0fd804d018e013e0f18063242203da010c6dd00421bc2019c07d003e014c1c680a3048a041a010d27900de1b7400f80530bfa1824303860500b6017432386cb00664a6403e86d3009e00c44458807253e172c03181c70dea0ddc02d801f00a60d0c00d802104ee03c407a81ef03e5013e93c806f00664a6403e82c10c0a017430386090bfa007c029838d020e1a0c96183290686006c026910b01d203ac01b839f00c60d7c1384033a53200ca025c191239d00ce93c806f01ee0b0c302805d0d96016c32386070c1217f436e801f00a61bf403e86d3071204b403180311116222440387b10206172c2e484b1038e0ebc37a832906860084019809909a60d7c9f340338152030c05d40318cda1ccc39180450a9e00960c881b6803f012c02d801f0d2e42e408382a9004a178494c807d22f621143e08741107a1f3402180810daa024c36d86710e4e441c31380f706ee0714036839e804b4a648a3807508e6016c85c801f0d2e041c03e917b2316210c402883d228e01d42dd84730082016c00f869b0d2642e408386710a9e15d403d86ff08220a14839401f803e11cc020802500660172012c05b003e11cc0208007008a123c85c81070062018c119864d0ce216e48a380750bfe1a74012885b00f644242ba917b25f201f200fc05b010200c4031926d00de4764020803300ba007c025d14700e900ce02d803100c6193485c81070ce2481430292990bfa01d403e800722f60114884848f26fd00c636d86f10bfa001c022805b0db642e408386712532441403e8343022200c43c78295252e451c342854f0d8601d4020917b0dae123c884885b0d3a185406580cd25060202018c05b253244141a18111065201f4936806f0bfa001c02290b9020e03dc11b8cbb00ea1814912805d0b72191c3658031010215e402f804100f6123c012403180b64414194929900fa42e408380f7197601d4912867f070e08dc936806f0582011436d867109b21b643de81e50062450403d8415011100c62be805901bd00ae229929900a20222011d18d096e1b7c02a81f8802f005c02080330102014c04b802300d2122c205864b0dfa4a6403e804b0de21be435c86dd267a01d404883c9062602e4015807704621a5c445880128a644241c4910301ee079418780a106ba0a747a680870061012e02080690816014c04b80810bfa02e403a86dd21ae1bd402581b704161612011c04f0066005c04080530082423c93c8023012201f4092828306be0dfc0428063007f08d401f404f802e1514019805301021b4437e804100de4a6408a807d00ea0b042dd802300ba1b2c836883d106221941858258804715148e591b70b0a008c2d940338e5e009e00b80330a8a19240208b47009e1c2408a8b6b00ca2d94363906d107a20c412c8027075e0cec1a184d7064603fa032c04123962d4c5a3858500f215145b584790792002c82c404f968e005c0198041163a02241b588ff0a8a04545b580bd006a12e48e58b6520da17fc0c1883c806701043978b2d081600cc02786490cde022429c806500f22d4c30b88230e7e200c43f845f24120f240ae8afa80cb1cbc59680890a72013c00b80410a764a64105922302822dac23c83af07920274136854f0165013e3978b46802f011400b873300a5010603f804116761cbc59b4041807601fc39a8b36807f0e2421a84608077001c022401186ea04ea003d0b92532001a004cb4f0a5e2ca2003d32d007e4cb4115914700222c1c99d8b4f241607246a8805b000e00240d08249011208142998073183a307c5f7948f09660b0439f81528013016c2228b4f011205bc29980091f4d001e0078011000e4cb48a3822b00762c1c95492f90cd2153c2b58b1915be016c5a78b67166e2d0c02080c515ed01061b286c90586066201dc011000e451c99680cf00e20aa402d86fb0606111458c8adf169e2d9c59b823703da104438787a0800f1b6c39481c90ad6451c1158065160e016c85d8089000e0e441bb8041027e013c2998b4e800f1b6c393863724524ad41aa813b092a43340e1800680231b6c905933b2356072431386370076004400785b701f61bd400d94bb06ee48a484b91ff09420562008d33b0022020c13f803a8107020c88291470312482c0e4804b02ae0542041c6db23fe012c882406d8db6020c8ff80e7220a057c036408386ee062a01dc6db228e1bd419c8203045649b490581c9012a4cec0b786db265a00fc8a387050076020c04580730dea0e441a181e0812b4cec996822b007e482c0e486db228e1c140079299040600ec041808b00e5020e5688ad715ba2b6446480bd15a901c62b587290e561adc518403f807e4afc06740118022451c115932d0106025455f82ab00e10256996822b228e0044041812b012a01ec03f855d01490256996822b228e00ec05385bb035a192403882ab15822af4299814a80e300ec04a87050db6482c0e4926b011601c480840a7962e2b1403a8b4d166a2d042ae81868107020c5688ad7156a2b7456c8ad50aba08d4326825a802308ac8a3932d0e0a1b6c3938729002218dc0e4808904920814914803f011601cc56b8ab515ba041c5678ad9159a1b5432684248117063c04540a580f6020403a8063020e1bfc2088474814747bca3f91ec813f) (ReplayFast.packedGroup 5 0x49ac6ab809b0091004e00f800f0606004a012c00f16dd007e00f92991959007e58383390762051200dc33f06ee05a200cd26700b5003e36d90b3003e00ec39a800f00522b7a007c71b001e006c01d8735026e1b6c39386852166451c0129299160e01045a1801915bd009601d87351631008694c8b06803704dc36d8007282d00665b381e9013e0064594401181b6420ca4c8b6e801f007c029400386760042000c003231a0ce4000801f00a601f41c480f700660e3408380030042003c9ae824900270034002400f8e1203bc122834306820ce493886df0d860b5437884fb08020f148f1804d03560634033803901d600dc0e093048007007c0028001003e014c01080750ce6000c37c83b1027617f4009806f001e0e840f781b700b60aa411686f5090e101c2a786e100fa0e241c680f7020e0f84031864d0d3a216400b881f0ad2012a009c001003e014c847837500fa0e2407b400f8036016c0d781b1001e1be42fe83b10002008403a801f00a60e241c680f7020e09141f0835d00c64c3c0f280e310e2095441e805d10621022001c33b06820d0c02d809b003e07bc09080168003000c00981170df20cec0448001004a07bc0679462804b007c0024013804a071c044929900fa000c02d860b00ba191c2fe801f00a6008403a86cf0dfa497c040804300f6023c25984491116222440388410026172c8bd806f0d4a00f4042402581124a6403e80030c16017400f8053004201d436785bb0dfa497c040802500de0b04365804300f6023c25991fb0891010e02d801f002e00c68518004804b4a64001925f0102016c202801f00a60cec93581e706464c9407b852906be05c403d87330a760112001c00300374a6403e4003803e014c01080750ce61b3c181801b0df20ec42fe918d0102000c224888b110e21043e68d33294e17948bd804103ca010c1e38689004a01bc04280890fb2018c98f837f00c21142012c02100ea006c8c68081003e014c36786f90bfa000c224888b108234cc0208887103e222437e82c1006201ec259810300ba183402580250009012e040807b0966007c2bf804b00d204bc044403180364634040801f00a6008403a86f9000611242fe888b108234cc02090a300d60112001c081003e014c2ac8003012e428c022401b803e014c010807506520cec1a08343003601bc16080510bfa450c083804f006222243dd812880630d0400f8053004201d43678030809f01342fe801f00a6008403a86cf0102013c018c03100b5013e00f80530ce6222c44388410f9a34cca53804103ca031c0fd804e80a30cec03782c100360d0c1a083290606007c029802100ea))) (q (q (ReplayFast.packedGroup 4 0x14cc36383268017428c00b4009806a01ea003c005000e004c58c8b6f00160104002801100b60024896801d16c22d0c2dc864f09661b4494c8b07011214cc1218af706ea0492004c05b16521954008850d0012004c58c800b008200140118b4302ce469c39f887f011248240018af680272dbc0058041000a00441a29299160e0f2c1628023168600f4044400b800a004c0058b19000a004402d871b011214cc1b58057168605c494c83ca801700140038b6f00162b1c19f8b070da60044384805b0112006c2998adf00ae0e340ad8b4280170014005802b1685002e01280110aba12cc005805b000a1bec56f80191632495457b86c906de51d494c8b29160e151408a82c1061a2d9a00cc05b06d200fc010400b800a002c009c00716dd002e00880131686157494c8b0700b6195c1c6800b02c1004e015800480232d3c0088013003e2d0c25c800f16de006492a810915be1b745b383ab0062010200cc00f16de001429d90a30082082c1d18b6707562b7c1a990d1290205b40fb4005801e0012008c00f169e004c00f830300b60f2c00c8b4316de2c6425c853b21460e8c36c82c500225134020811b0e46222c44488410f6200cc194833b00522bda019c6f50df21b742fe8d3316cd00a6364836505cd004e00780130dbe359402d8731231a) (ReplayFast.packedGroup 2 0x4458e8015011900460448001000a001c397800315f60d9494c8b0b05821924299920902c621d440e909d24ba20ec2a78623036e086c0178b46800714340008005000e1cbc94c8b0b24e20cec5a380890db249e401386f916d617f40018b1d005a0b144278ae300222d94896931f165a011c565401186d6)) (q (ReplayFast.packedGroup 1 0x1c94c80010012003400540018002001c3979299161619240018afb00222d1c36c84b3011214cc12185b90b762d9490f8b6a8023000400280070e5e) (ReplayFast.packedGroup 0 0xf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27265 : (runProg 6 (evenMask 217) (s27265,get4 s27265 0) p27265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27265 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R Z7599 u95 95),(R u1 Z7 1)⟩,⟨Z967,Z4704,Z967,Z967⟩,⟨(R u68 Z1854 68),Z5228,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,Z6318,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z171 68),Z3879,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z4842 u78 78),Z1128,Z1128⟩,⟨Z2027,(R Z5408 u120 120),Z2027,Z2027⟩,⟨(R u117 Z2844 117),Z6742,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4118 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u122 122),(R (R Z4955 u15 15) u79 79),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5675,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7065,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z659,Z4390,Z659,Z659⟩,⟨(R u96 Z1539 96),Z5072,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2451 u79 79),(R Z5865 u120 120),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3470,(R Z7323 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,Z7674,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5291,Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4001 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z4885 u78 78) u120 120),Z1178,Z1178⟩,⟨Z2067,Z5448,Z2067,Z2067⟩,⟨(R u57 Z2916 57),Z6790,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4166,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1389 u95 95),(R (R Z4993 u15 15) u79 79),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2344,Z5718,Z2344,Z2344⟩,⟨(R u64 Z3221 64),(R Z7128 u95 95),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z678,(R Z4497 u120 120),Z678,Z678⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5098 u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2472,(R Z6010 u108 108),Z2472,Z2472⟩,⟨Z3538,Z7360,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7754 u108 108),Z88⟩,⟨(R u117 Z1059 117),(R Z4767 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z5322,Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6542,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,(R Z4046 u78 78),Z304,Z304⟩,⟨(R u57 Z1239 57),(R (R Z4913 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6853 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4245,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5024 u15 15) u79 79),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u106 Z2379 106),Z5794,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3339,Z7212,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R Z4606 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),(R Z5161 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6146,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,Z7438,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3832,Z7838,(R u4 Z154 4)⟩,⟨Z1101,(R Z4791 u78 78),Z1101,Z1101⟩,⟨Z2001,Z5362,Z2001,Z2001⟩,⟨(R u117 Z2787 117),Z6642,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4088 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z4935 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2198,Z5564,Z2198,Z2198⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6978,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z599,Z4314,Z599,Z599⟩,⟨Z1505,(R (R (R Z5043 u15 15) u79 79) u120 120),Z1505,Z1505⟩,⟨Z2415,Z5827,Z2415,Z2415⟩,⟨Z3415,Z7269,Z3415,Z3415⟩⟩,⟨⟨Z915,(R Z4660 u120 120),Z915,Z915⟩,⟨Z1815,(R Z5189 u120 120),Z1815,Z1815⟩,⟨Z2613,Z6254,Z2613,Z2613⟩,⟨Z3633,Z7502,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,Z7644,(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z4717 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5234,Z1871,Z1871⟩,⟨(R u124 Z2701 124),Z6336,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z175,Z3883,Z175,Z175⟩,⟨Z1135,(R Z4858 u78 78),Z1135,Z1135⟩,⟨Z2032,Z5417,Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z6761,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4130,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z4964 u15 15) u79 79),Z1349,Z1349⟩,⟨(R Z2267 u60 60),Z5680,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7078,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z663,(R Z4405 u120 120),Z663,Z663⟩,⟨Z1566,Z5079,Z1566,Z1566⟩,⟨(R u64 Z2457 64),Z5958,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3489,Z7340,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R Z7718 u108 108),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z5299 u120 120),Z1939,Z1939⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z249,(R Z4022 u78 78),Z249,Z249⟩,⟨Z1182,(R Z4893 u78 78),Z1182,Z1182⟩,⟨(R Z2079 u120 120),(R Z5460 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2921 57),(R Z6809 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,(R Z4175 u120 120),Z493,Z493⟩,⟨Z1394,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1394,Z1394⟩,⟨Z2348,Z5723,Z2348,Z2348⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7141 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4505,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1689 65),Z5107,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6034,Z2484,Z2484⟩,⟨Z3547,(R Z7367 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R Z7760 u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4773 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z5329,Z1972,Z1972⟩,⟨(R u53 Z2755 53),Z6556,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4053 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2167 106),(R Z5528 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2953 57),Z6888,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4265,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R (R Z5029 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2388,Z5800,Z2388,Z2388⟩,⟨Z3353,Z7224,Z3353,Z3353⟩⟩,⟨⟨Z875,Z4621,Z875,Z875⟩,⟨Z1782,Z5167,Z1782,Z1782⟩,⟨Z2581,Z6194,Z2581,Z2581⟩,⟨Z3586,(R Z7448 u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3839,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R Z4798 u78 78),Z1113,Z1113⟩,⟨Z2009,Z5383,Z2009,Z2009⟩,⟨Z2806,(R Z6678 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4093 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,(R (R Z4940 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2215,Z5570,Z2215,Z2215⟩,⟨(R u121 Z3039 121),(R Z7003 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z645,Z4341,Z645,Z645⟩,⟨Z1509,(R (R Z5049 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2429,Z5838,Z2429,Z2429⟩,⟨Z3422,Z7280,Z3422,Z3422⟩⟩,⟨⟨Z935,Z4669,Z935,Z935⟩,⟨(R u4 Z1822 4),Z5196,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6270,Z2639,Z2639⟩,⟨Z3642,Z7512,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7648,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4729,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z5251,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6354,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3898 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R (R Z4872 u78 78) u120 120),Z1155,Z1155⟩,⟨Z2040,Z5423,Z2040,Z2040⟩,⟨Z2871,Z6773,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z427 65),Z4142,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z4971 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2318,Z5688,Z2318,Z2318⟩,⟨Z3183,Z7091,Z3183,Z3183⟩⟩,⟨⟨Z667,Z4414,Z667,Z667⟩,⟨(R u96 Z1643 96),(R Z5084 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2462 64),Z5974,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3498,Z7350,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R Z7734 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4751 u78 78),Z1023,Z1023⟩,⟨Z1948,(R Z5308 u120 120),Z1948,Z1948⟩,⟨(R u117 Z2742 117),Z6456,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4032 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z4900 u78 78) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R u57 Z2928 57),Z6827,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z522,Z4188,Z522,Z522⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5004 u15 15) u79 79),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2357,Z5730,Z2357,Z2357⟩,⟨(R u64 Z3267 64),Z7161,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4529,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1734 u42 42),Z5131,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2502 u108 108),Z6070,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3566,(R Z7389 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3808,(R Z7818 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z4778 u78 78),Z1087,Z1087⟩,⟨Z1976,(R Z5336 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2759 53),Z6602,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4061 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1276 121),(R (R Z4923 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5540,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u57 Z3011 57),Z6919,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4286,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,(R (R Z5034 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2402,(R Z5807 u120 120),Z2402,Z2402⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4634 u120 120),Z885,Z885⟩,⟨Z1790,(R Z5174 u120 120),Z1790,Z1790⟩,⟨Z2598,Z6210,Z2598,Z2598⟩,⟨Z3594,(R Z7474 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R (R Z4809 u78 78) u120 120),Z1120,Z1120⟩,⟨Z2014,Z5390,Z2014,Z2014⟩,⟨(R u53 Z2810 53),Z6721,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4105 u15 15) u79 79) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R (R Z4945 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2234,(R Z5582 u120 120),Z2234,Z2234⟩,⟨(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),Z7023,(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4361,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1519,(R (R Z5056 u15 15) u79 79),Z1519,Z1519⟩,⟨Z2435,(R Z5849 u120 120),Z2435,Z2435⟩,⟨Z3428,Z7290,Z3428,Z3428⟩⟩,⟨⟨Z942,Z4676,Z942,Z942⟩,⟨(R u4 Z1831 4),Z5206,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩,⟨Z3651,Z7554,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R Z7654 u95 95),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z5257,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6374,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3984 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,(R Z4878 u78 78),Z1167,Z1167⟩,⟨Z2056,Z5429,Z2056,Z2056⟩,⟨Z2878,(R Z6784 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4158,Z436,Z436⟩,⟨Z1375,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1375,Z1375⟩,⟨Z2325,Z5697,Z2325,Z2325⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7109 u95 95),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z671,Z4482,Z671,Z671⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5093,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u64 Z2466 64),(R Z5994 u95 95),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3530,Z7356,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R Z7738 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4760 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,Z5316,Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6478,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,(R (R Z4036 u78 78) u120 120),Z281,Z281⟩,⟨(R u96 Z1219 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5498,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2938 121),Z6845,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4226,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R (R Z5010 u15 15) u79 79),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2368,(R Z5748 u120 120),Z2368,Z2368⟩,⟨Z3323,Z7184,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),Z4594,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1740 106),Z5141,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z7408,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3827,Z7827,(R u4 Z146 4)⟩,⟨Z1095,(R Z4783 u78 78),Z1095,Z1095⟩,⟨Z1985,Z5356,Z1985,Z1985⟩,⟨(R u53 Z2763 53),Z6618,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4077 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1282,(R (R Z4929 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2189,(R Z5555 u120 120),Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z6961,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4306,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u95 95),(R (R (R Z5038 u15 15) u79 79) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2407,Z5821,Z2407,Z2407⟩,⟨Z3386,(R Z7252 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z908,Z4649,Z908,Z908⟩,⟨Z1805,Z5182,Z1805,Z1805⟩,⟨(R Z2607 u122 122),Z6234,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3613,(R Z7480 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1124,(R Z4819 u78 78),Z1124,Z1124⟩,⟨Z2022,(R Z5399 u120 120),Z2022,Z2022⟩,⟨(R u53 Z2820 53),Z6733,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4113 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1336 u122 122),(R (R Z4950 u15 15) u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2238 u108 108),Z5658,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z7056,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z655,Z4377,Z655,Z655⟩,⟨(R u96 Z1530 96),Z5064,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2444,(R Z5858 u120 120),Z2444,Z2444⟩,⟨Z3454,Z7303,Z3454,Z3454⟩⟩,⟨⟨Z958,Z4689,Z958,Z958⟩,⟨(R u4 Z1837 4),Z5215,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z6306,Z2663,Z2663⟩,⟨Z3677,Z7578,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7601 u95 95),(R u1 Z8 1)⟩,⟨Z968,(R Z4713 u120 120),Z968,Z968⟩,⟨(R u68 Z1857 68),Z5229,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2691 u60 60),Z6322,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z172 68),Z3880,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z4843 u78 78),Z1129,Z1129⟩,⟨Z2028,Z5411,Z2028,Z2028⟩,⟨(R u117 Z2845 117),Z6744,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4120 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z4958 u15 15) u79 79),Z1341,Z1341⟩,⟨(R Z2264 u42 42),(R Z5676 u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7070,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z660,Z4393,Z660,Z660⟩,⟨(R u96 Z1541 96),Z5073,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2452 u79 79),Z5868,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3471,Z7333,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,Z7683,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z5292,Z1931,Z1931⟩,⟨(R u53 Z2735 53),(R Z6414 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,(R Z4016 u78 78),Z225,Z225⟩,⟨(R Z1179 u95 95),(R Z4887 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2071,Z5449,Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z6794,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4167,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1390 u95 95),(R (R Z4994 u15 15) u79 79),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2345,Z5719,Z2345,Z2345⟩,⟨Z3237,Z7131,Z3237,Z3237⟩⟩,⟨⟨Z758,(R Z4498 u120 120),Z758,Z758⟩,⟨(R (R u96 Z1658 96) u128 128),Z5101,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2473 64),Z6014,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3540,(R Z7364 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3791,Z7756,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4768 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1967,(R Z5323 u120 120),Z1967,Z1967⟩,⟨(R u117 Z2752 117),Z6546,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4048 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z4915 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5521,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z6869 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4246,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u106 Z2380 106),Z5795,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3341,Z7217,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),Z4613,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1755 106),Z5163,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3581,(R Z7439 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R Z7843 u108 108),(R u4 Z155 4)⟩,⟨Z1102,(R Z4792 u78 78),Z1102,Z1102⟩,⟨Z2003,Z5366,Z2003,Z2003⟩,⟨(R u117 Z2788 117),(R Z6654 u108 108),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4089 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1309,(R (R Z4936 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2204,Z5565,Z2204,Z2204⟩,⟨(R u121 Z3036 121),(R Z6992 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z609,Z4322,Z609,Z609⟩,⟨Z1506,(R (R Z5045 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2418,(R Z5833 u120 120),Z2418,Z2418⟩,⟨Z3417,Z7272,Z3417,Z3417⟩⟩,⟨⟨Z916,Z4665,Z916,Z916⟩,⟨Z1816,Z5192,Z1816,Z1816⟩,⟨Z2623,Z6256,Z2623,Z2623⟩,⟨Z3637,Z7504,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7645,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4718 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5247,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2706 124),Z6338,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3884,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z4869 u78 78),Z1137,Z1137⟩,⟨Z2033,Z5419,Z2033,Z2033⟩,⟨(R u64 Z2864 64),Z6764,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4133,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,(R (R Z4965 u15 15) u79 79),Z1352,Z1352⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z5683 u120 120),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3158,Z7079,Z3158,Z3158⟩⟩,⟨⟨Z664,(R Z4406 u120 120),Z664,Z664⟩,⟨Z1568,Z5080,Z1568,Z1568⟩,⟨Z2459,Z5962,Z2459,Z2459⟩,⟨Z3491,Z7341,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7720,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z5302,Z1942,Z1942⟩,⟨(R u117 Z2739 117),(R Z6430 u108 108),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z250,(R Z4023 u78 78),Z250,Z250⟩,⟨Z1186,(R (R Z4894 u78 78) u120 120),Z1186,Z1186⟩,⟨(R Z2080 u120 120),Z5481,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2922 57),Z6819,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4181,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1415 u32 32),(R (R Z5000 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2350,Z5724,Z2350,Z2350⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7142 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4506,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1698 65),Z5108,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6042,Z2489,Z2489⟩,⟨Z3548,Z7379,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,Z7766,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z5331,Z1973,Z1973⟩,⟨(R u53 Z2756 53),(R Z6570 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4056 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2169 106),Z5531,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2955 57),(R Z6892 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4277,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R (R Z5030 u15 15) u79 79),Z1470,Z1470⟩,⟨(R u106 Z2391 106),Z5801,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,Z7228,Z3355,Z3355⟩⟩,⟨⟨Z877,Z4622,Z877,Z877⟩,⟨Z1787,(R Z5168 u120 120),Z1787,Z1787⟩,⟨Z2582,(R Z6198 u95 95),Z2582,Z2582⟩,⟨Z3589,Z7449,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R Z4799 u78 78),Z1114,Z1114⟩,⟨Z2010,(R Z5386 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R Z6682 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4096 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1314,(R (R Z4941 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2228,Z5571,Z2228,Z2228⟩,⟨(R u121 Z3040 121),(R Z7005 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4342,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1510,(R (R Z5050 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2430,(R Z5839 u120 120),Z2430,Z2430⟩,⟨Z3424,(R Z7283 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z938,Z4670,Z938,Z938⟩,⟨(R u4 Z1825 4),Z5200,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,⟨Z3644,(R Z7522 u95 95),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7649,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z5252,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),Z6362,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R Z4875 u78 78),Z1158,Z1158⟩,⟨Z2044,Z5424,Z2044,Z2044⟩,⟨(R u64 Z2874 64),Z6775,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4143,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R (R Z4972 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2319,Z5692,Z2319,Z2319⟩,⟨Z3204,Z7092,Z3204,Z3204⟩⟩,⟨⟨Z668,Z4417,Z668,Z668⟩,⟨(R u96 Z1644 96),Z5087,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2463,Z5978,Z2463,Z2463⟩,⟨Z3500,(R Z7353 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R Z7735 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4752 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,Z5312,Z1949,Z1949⟩,⟨(R u117 Z2743 117),Z6462,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z277,(R (R Z4033 u78 78) u120 120),Z277,Z277⟩,⟨Z1211,(R Z4903 u78 78),Z1211,Z1211⟩,⟨(R u57 Z2095 57),Z5492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R Z6839 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z523,Z4189,Z523,Z523⟩,⟨(R u96 Z1421 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2358,Z5731,Z2358,Z2358⟩,⟨(R u64 Z3272 64),(R Z7164 u108 108),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4538 u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1735,(R Z5134 u120 120),Z1735,Z1735⟩,⟨(R (R Z2503 u108 108) u128 128),Z6078,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3568,Z7392,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3809,Z7819,(R u4 Z143 4)⟩,⟨Z1088,(R Z4779 u78 78),Z1088,Z1088⟩,⟨Z1977,Z5339,Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z6606,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R (R Z4064 u15 15) u79 79),Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R Z4925 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5551,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u57 Z3012 57),(R Z6923 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4289,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R (R Z5035 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2403,(R Z5812 u120 120),Z2403,Z2403⟩,⟨Z3376,Z7245,Z3376,Z3376⟩⟩,⟨⟨Z887,Z4641,Z887,Z887⟩,⟨Z1796,Z5176,Z1796,Z1796⟩,⟨Z2599,(R Z6214 u108 108),Z2599,Z2599⟩,⟨Z3595,Z7475,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R Z4812 u78 78),Z1121,Z1121⟩,⟨Z2016,(R Z5393 u120 120),Z2016,Z2016⟩,⟨(R u53 Z2817 53),(R Z6722 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R (R Z4946 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2235,(R Z5583 u120 120),Z2235,Z2235⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z7031,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4362,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1520,Z5057,Z1520,Z1520⟩,⟨Z2438,Z5852,Z2438,Z2438⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩,⟨⟨Z948,(R Z4677 u120 120),Z948,Z948⟩,⟨(R u4 Z1833 4),Z5207,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z6294,Z2659,Z2659⟩,⟨Z3671,(R Z7558 u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7656 u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),Z5263,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6378,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3985 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,(R (R Z4879 u78 78) u120 120),Z1174,Z1174⟩,⟨Z2058,Z5430,Z2058,Z2058⟩,⟨(R u64 Z2879 64),Z6787,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z440,Z4161,Z440,Z440⟩,⟨Z1377,(R (R Z4977 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2334,Z5701,Z2334,Z2334⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨Z672,Z4485,Z672,Z672⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5094,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u64 Z2468 64),Z5998,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3531,(R Z7357 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R Z7739 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4761 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z5318,Z1962,Z1962⟩,⟨(R u117 Z2748 117),Z6502,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,(R Z4041 u78 78),Z291,Z291⟩,⟨(R u96 Z1222 96),(R (R Z4909 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5502,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),(R Z6850 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4237 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z5011 u15 15) u79 79),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u106 Z2375 106),Z5789,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3327,Z7185,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z843 65),Z4596,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),(R Z5144 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6110,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7420,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3828,(R Z7833 u108 108),(R u4 Z147 4)⟩,⟨Z1097,(R Z4784 u78 78),Z1097,Z1097⟩,⟨Z1986,Z5357,Z1986,Z1986⟩,⟨(R u117 Z2784 117),Z6622,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4080 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R (R Z4930 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2191,Z5558,Z2191,Z2191⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6967,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4309,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,(R (R Z5040 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2409,Z5822,Z2409,Z2409⟩,⟨Z3390,Z7254,Z3390,Z3390⟩⟩,⟨⟨Z911,Z4650,Z911,Z911⟩,⟨Z1808,(R Z5183 u120 120),Z1808,Z1808⟩,⟨(R Z2608 u122 122),Z6236,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3620,Z7483,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z4820 u78 78),Z1125,Z1125⟩,⟨Z2024,Z5401,Z2024,Z2024⟩,⟨(R u53 Z2821 53),Z6736,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4114 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1337 u122 122),(R (R Z4951 u15 15) u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2239 u108 108),(R Z5659 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7058,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z656,Z4385,Z656,Z656⟩,⟨Z1531,Z5065,Z1531,Z1531⟩,⟨Z2448,(R Z5859 u120 120),Z2448,Z2448⟩,⟨Z3455,Z7304,Z3455,Z3455⟩⟩,⟨⟨Z961,Z4690,Z961,Z961⟩,⟨(R u4 Z1838 4),Z5221,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z6310,Z2665,Z2665⟩,⟨Z3679,Z7584,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7633,(R u1 Z9 1)⟩,⟨Z969,(R Z4714 u120 120),Z969,Z969⟩,⟨(R u68 Z1860 68),(R Z5231 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2694 124),Z6326,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3881,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R (R Z4845 u78 78) u120 120),Z1132,Z1132⟩,⟨Z2029,(R Z5413 u120 120),Z2029,Z2029⟩,⟨(R u117 Z2846 117),Z6745,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4125,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1346,(R (R Z4959 u15 15) u79 79),Z1346,Z1346⟩,⟨(R (R Z2265 u42 42) u60 60),Z5678,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7072,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z661,Z4394,Z661,Z661⟩,⟨(R Z1551 u78 78),Z5074,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2453 u79 79),(R Z5871 u120 120),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3472,(R Z7334 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7688 u95 95),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z5296,Z1935,Z1935⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z242,(R Z4017 u78 78),Z242,Z242⟩,⟨(R Z1180 u95 95),(R Z4888 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2077 u120 120),(R Z5450 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2918 57),Z6796,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4173 u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1392 u95 95),(R (R Z4995 u15 15) u79 79),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2346,Z5720,Z2346,Z2346⟩,⟨(R Z3258 u128 128),Z7133,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z773,(R Z4499 u120 120),Z773,Z773⟩,⟨(R u1 Z1663 1),Z5103,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2474 64),Z6018,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3543,(R (R Z7365 u95 95) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,Z7757,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4769 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z5326,Z1968,Z1968⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨Z310,(R (R Z4050 u15 15) u79 79),Z310,Z310⟩,⟨(R u57 Z1248 57),(R (R Z4916 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5525,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6872,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z551 4),Z4250,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z5027 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u106 Z2385 106),Z5796,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨Z859,Z4614,Z859,Z859⟩,⟨Z1761,Z5164,Z1761,Z1761⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3582,Z7441,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,(R Z4794 u78 78),Z1103,Z1103⟩,⟨Z2004,Z5371,Z2004,Z2004⟩,⟨(R u117 Z2789 117),Z6662,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4090 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R (R Z4937 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2207,Z5566,Z2207,Z2207⟩,⟨(R u121 Z3037 121),Z6997,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4334,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1507,(R (R Z5046 u15 15) u79 79),Z1507,Z1507⟩,⟨(R Z2423 u15 15),(R Z5834 u120 120),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3418,Z7274,Z3418,Z3418⟩⟩,⟨⟨Z917,Z4666,Z917,Z917⟩,⟨Z1817,Z5193,Z1817,Z1817⟩,⟨Z2634,Z6262,Z2634,Z2634⟩,⟨Z3639,Z7506,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7646,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4719 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z5249,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2707 124),Z6342,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3885,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R Z4870 u78 78),Z1146,Z1146⟩,⟨Z2036,Z5420,Z2036,Z2036⟩,⟨Z2866,Z6767,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z422 65),Z4134,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R (R Z4967 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨(R u64 Z3170 64),Z7085,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z665,(R Z4407 u120 120),Z665,Z665⟩,⟨Z1571,Z5081,Z1571,Z1571⟩,⟨(R u64 Z2460 64),Z5966,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3493,Z7343,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R Z7724 u108 108),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,(R Z5303 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2740 117),Z6453,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,(R Z4024 u78 78),Z251,Z251⟩,⟨(R Z1203 u32 32),(R Z4897 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2081 u120 120),(R Z5484 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2926 57),(R Z6820 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4182,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1418 u60 60),(R (R Z5001 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2352,Z5725,Z2352,Z2352⟩,⟨(R Z3263 u95 95),Z7155,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z784 u32 32),Z4510,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1700 65),(R Z5111 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6050,Z2495,Z2495⟩,⟨Z3550,Z7386,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3805,(R Z7784 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,(R Z4776 u78 78),Z1070,Z1070⟩,⟨Z1974,Z5332,Z1974,Z1974⟩,⟨(R u53 Z2757 53),(R Z6578 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z330,(R (R Z4057 u15 15) u79 79),Z330,Z330⟩,⟨(R u121 Z1271 121),(R (R Z4921 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2180 106),Z5535,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2999,Z6910,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),Z4281,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R (R Z5031 u15 15) u79 79),Z1471,Z1471⟩,⟨(R Z2398 u78 78),(R Z5803 u120 120),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3357,Z7235,Z3357,Z3357⟩⟩,⟨⟨Z879,Z4625,Z879,Z879⟩,⟨Z1788,Z5171,Z1788,Z1788⟩,⟨Z2583,Z6202,Z2583,Z2583⟩,⟨Z3591,Z7465,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R Z4805 u78 78),Z1116,Z1116⟩,⟨Z2011,Z5388,Z2011,Z2011⟩,⟨(R u53 Z2808 53),Z6716,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4101 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R (R Z4943 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2230,(R Z5573 u120 120),Z2230,Z2230⟩,⟨(R u121 Z3041 121),(R Z7017 u108 108),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4353 u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1517,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1517,Z1517⟩,⟨Z2432,Z5842,Z2432,Z2432⟩,⟨Z3425,(R Z7284 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z940,Z4672,Z940,Z940⟩,⟨(R u4 Z1827 4),Z5201,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z6280,Z2648,Z2648⟩,⟨Z3647,Z7528,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,Z7650,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4732,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5253,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R Z6366 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3977 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z4876 u78 78),Z1161,Z1161⟩,⟨Z2052,Z5425,Z2052,Z2052⟩,⟨(R u64 Z2876 64),Z6781,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4154,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,(R (R Z4973 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2320,Z5693,Z2320,Z2320⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7098 u95 95),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z669,Z4418,Z669,Z669⟩,⟨(R u96 Z1646 96),Z5088,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2464 64),Z5982,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3505,Z7354,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R (R Z7736 u95 95) u108 108),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4753 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1950,Z5313,Z1950,Z1950⟩,⟨(R u117 Z2744 117),Z6470,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4034 u78 78) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1213 96),(R (R Z4904 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),Z5493,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2936 121),Z6842,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z529,Z4197,Z529,Z529⟩,⟨(R u124 Z1424 124),(R (R Z5007 u15 15) u79 79),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2363,Z5737,Z2363,Z2363⟩,⟨(R u64 Z3278 64),Z7167,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z811,Z4545,Z811,Z811⟩,⟨(R Z1736 u42 42),Z5136,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6082 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3569,Z7395,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3823,Z7820,(R u4 Z144 4)⟩,⟨Z1090,(R (R Z4780 u78 78) u120 120),Z1090,Z1090⟩,⟨Z1982,Z5354,Z1982,Z1982⟩,⟨(R u53 Z2761 53),(R Z6610 u108 108),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4068 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z4926 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5552,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3013 57),Z6940,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4297 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u95 95),(R (R Z5036 u15 15) u79 79),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2404,Z5817,Z2404,Z2404⟩,⟨Z3382,(R Z7248 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z888,Z4642,Z888,Z888⟩,⟨Z1797,Z5177,Z1797,Z1797⟩,⟨Z2602,Z6222,Z2602,Z2602⟩,⟨Z3596,Z7476,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1122,(R Z4817 u78 78),Z1122,Z1122⟩,⟨Z2020,Z5396,Z2020,Z2020⟩,⟨(R u53 Z2818 53),Z6725,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4107 u15 15) u79 79) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R (R Z4947 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2236 u108 108),Z5586,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),Z7050,(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z653,Z4373,Z653,Z653⟩,⟨(R u96 Z1527 96),Z5058,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2439,(R Z5853 u120 120),Z2439,Z2439⟩,⟨Z3445,Z7297,Z3445,Z3445⟩⟩,⟨⟨Z954,(R Z4678 u120 120),Z954,Z954⟩,⟨(R u4 Z1834 4),Z5208,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6298,Z2660,Z2660⟩,⟨Z3674,Z7568,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7657 u95 95),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5264 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),(R Z6382 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3992 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1176 u95 95),(R Z4882 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2061,Z5443,Z2061,Z2061⟩,⟨Z2882,(R Z6788 u108 108),Z2882,Z2882⟩⟩,⟨⟨Z461,Z4162,Z461,Z461⟩,⟨Z1387,(R (R Z4978 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2336,(R Z5704 u120 120),Z2336,Z2336⟩,⟨(R u64 Z3216 64),Z7115,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z676,Z4486,Z676,Z676⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5095,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u64 Z2470 64),Z6002,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3533,Z7358,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,(R Z7749 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4763 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z5319,Z1963,Z1963⟩,⟨(R u117 Z2749 117),(R Z6534 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4042 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1231 u120 120),(R (R Z4910 u15 15) u79 79),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5504 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),(R (R Z6851 u95 95) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z543,(R Z4238 u120 120),Z543,Z543⟩,⟨(R u124 Z1435 124),(R (R Z5021 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2376,Z5790,Z2376,Z2376⟩,⟨Z3331,Z7199,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),Z4597,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1749 106),Z5158,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6130,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3577,Z7424,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R Z7834 u108 108),(R u4 Z152 4)⟩,⟨Z1098,(R Z4785 u78 78),Z1098,Z1098⟩,⟨Z1995,Z5358,Z1995,Z1995⟩,⟨(R u117 Z2785 117),Z6630,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4085 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R (R Z4932 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2194,Z5559,Z2194,Z2194⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6972,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4310,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1499 u95 95),(R (R Z5041 u15 15) u79 79),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2412,Z5823,Z2412,Z2412⟩,⟨Z3412,(R Z7261 u95 95),Z3412,Z3412⟩⟩,⟨⟨Z913,(R Z4657 u120 120),Z913,Z913⟩,⟨Z1813,Z5186,Z1813,Z1813⟩,⟨(R Z2610 u122 122),Z6238,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3625,Z7491,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R (R Z4822 u78 78) u120 120),Z1126,Z1126⟩,⟨Z2025,Z5402,Z2025,Z2025⟩,⟨(R u53 Z2822 53),Z6738,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,(R (R Z4116 u15 15) u79 79),Z387,Z387⟩,⟨(R Z1338 u122 122),(R (R Z4952 u15 15) u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2240 u108 108),Z5662,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7062,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z657,Z4386,Z657,Z657⟩,⟨Z1533,Z5066,Z1533,Z1533⟩,⟨(R Z2449 u79 79),Z5862,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3456,Z7310,Z3456,Z3456⟩⟩,⟨⟨Z964,Z4692,Z964,Z964⟩,⟨(R u68 Z1848 68),Z5223,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6312,Z2666,Z2666⟩,⟨Z3680,(R Z7588 u95 95),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R Z7643 u95 95),(R u1 Z10 1)⟩,⟨Z970,(R Z4716 u120 120),Z970,Z970⟩,⟨(R u68 Z1863 68),Z5233,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2700 124),(R Z6330 u108 108),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3882,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R Z4848 u78 78),Z1134,Z1134⟩,⟨Z2030,(R Z5414 u120 120),Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6754,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4126,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R (R (R Z4962 u15 15) u79 79) u120 120),Z1347,Z1347⟩,⟨(R (R Z2266 u42 42) u60 60),Z5679,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7076,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z662,Z4397,Z662,Z662⟩,⟨Z1564,Z5076,Z1564,Z1564⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨Z3488,Z7337,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7701 u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z5297,Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,(R Z4021 u78 78),Z248,Z248⟩,⟨(R Z1181 u95 95),(R (R Z4890 u78 78) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2078,Z5453,Z2078,Z2078⟩,⟨(R u57 Z2920 57),Z6808,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4174 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1393 u95 95),(R (R Z4997 u15 15) u79 79),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2347,(R Z5721 u120 120),Z2347,Z2347⟩,⟨(R (R Z3259 u95 95) u128 128),Z7134,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4500 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1680,Z5106,Z1680,Z1680⟩,⟨Z2482,Z6022,Z2482,Z2482⟩,⟨Z3546,(R Z7366 u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3795,(R Z7759 u108 108),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4772 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z5328,Z1971,Z1971⟩,⟨(R u53 Z2754 53),(R Z6550 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z317,(R (R Z4051 u15 15) u79 79),Z317,Z317⟩,⟨(R u121 Z1265 121),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z6875 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4257,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R (R Z5028 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u106 Z2386 106),(R Z5798 u120 120),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3352,Z7223,Z3352,Z3352⟩⟩,⟨⟨Z864,Z4618,Z864,Z864⟩,⟨Z1765,Z5165,Z1765,Z1765⟩,⟨Z2576,Z6186,Z2576,Z2576⟩,⟨Z3583,Z7447,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,(R (R Z4795 u78 78) u120 120),Z1108,Z1108⟩,⟨Z2008,Z5382,Z2008,Z2008⟩,⟨(R Z2805 u120 120),(R Z6674 u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4092 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,(R (R Z4938 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2210,(R Z5568 u120 120),Z2210,Z2210⟩,⟨(R u121 Z3038 121),Z6998,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z644,Z4338,Z644,Z644⟩,⟨Z1508,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1508,Z1508⟩,⟨Z2428,Z5837,Z2428,Z2428⟩,⟨Z3420,Z7275,Z3420,Z3420⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨Z1818,Z5194,Z1818,Z1818⟩,⟨Z2635,Z6266,Z2635,Z2635⟩,⟨Z3641,Z7509,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R Z7647 u108 108),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z4720 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z5250,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2715 u120 120),Z6350,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z4871 u78 78),Z1151,Z1151⟩,⟨Z2038,Z5422,Z2038,Z2038⟩,⟨Z2869,Z6769,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z4970 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2316,Z5687,Z2316,Z2316⟩,⟨(R u64 Z3173 64),Z7087,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z666,Z4413,Z666,Z666⟩,⟨(R (R Z1574 u15 15) u32 32),Z5083,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2461,Z5970,Z2461,Z2461⟩,⟨Z3495,(R Z7344 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R Z7733 u95 95),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1946,Z5306,Z1946,Z1946⟩,⟨(R u117 Z2741 117),Z6454,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4025 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z4899 u78 78) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2082 u120 120),Z5487,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4186,Z517,Z517⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5003 u15 15) u79 79),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2356,Z5726,Z2356,Z2356⟩,⟨(R u64 Z3266 64),Z7160,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4512,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1712,Z5114,Z1712,Z1712⟩,⟨(R (R Z2501 u108 108) u128 128),Z6054,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3563,(R Z7388 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3806,(R (R Z7788 u95 95) u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R Z4777 u78 78),Z1076,Z1076⟩,⟨Z1975,Z5333,Z1975,Z1975⟩,⟨(R u53 Z2758 53),(R Z6580 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4058 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1274 121),(R (R Z4922 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z5538 u120 120),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u57 Z3010 57),Z6914,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4285,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,(R (R (R Z5032 u15 15) u79 79) u120 120),Z1472,Z1472⟩,⟨Z2401,Z5806,Z2401,Z2401⟩,⟨Z3359,Z7238,Z3359,Z3359⟩⟩,⟨⟨Z882,(R Z4633 u120 120),Z882,Z882⟩,⟨Z1789,Z5173,Z1789,Z1789⟩,⟨Z2585,Z6206,Z2585,Z2585⟩,⟨Z3593,Z7471,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R Z4806 u78 78),Z1119,Z1119⟩,⟨Z2012,Z5389,Z2012,Z2012⟩,⟨(R u53 Z2809 53),Z6718,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4104 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R (R Z4944 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨(R u124 Z3087 124),Z7018,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4354 u120 120),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1518,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1518,Z1518⟩,⟨Z2433,Z5846,Z2433,Z2433⟩,⟨Z3427,Z7287,Z3427,Z3427⟩⟩,⟨⟨Z941,Z4674,Z941,Z941⟩,⟨(R u4 Z1828 4),(R Z5204 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z6282,Z2649,Z2649⟩,⟨Z3649,(R Z7536 u95 95),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7653 u95 95),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),(R Z5254 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6370,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3982 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R Z4877 u78 78),Z1165,Z1165⟩,⟨Z2055,(R Z5427 u120 120),Z2055,Z2055⟩,⟨(R u64 Z2877 64),Z6783,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4157,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R (R Z4974 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2321,(R Z5694 u120 120),Z2321,Z2321⟩,⟨(R (R Z3206 u122 122) u128 128),Z7108,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z670,Z4481,Z670,Z670⟩,⟨(R u96 Z1649 96),Z5090,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2465,Z5990,Z2465,Z2465⟩,⟨Z3527,Z7355,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R Z7737 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4759 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5315,Z1954,Z1954⟩,⟨(R u117 Z2745 117),(R Z6474 u108 108),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4035 u78 78) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z4905 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5495 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2937 121),Z6844,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z535,Z4225,Z535,Z535⟩,⟨(R u96 Z1426 96),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2364,(R Z5739 u120 120),Z2364,Z2364⟩,⟨Z3319,Z7178,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),Z4550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),Z5137,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6090,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3570,Z7401,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3826,(R Z7823 u108 108),(R u4 Z145 4)⟩,⟨Z1093,(R Z4782 u78 78),Z1093,Z1093⟩,⟨Z1984,Z5355,Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z6614,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4076 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z4928 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5553,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u57 Z3014 57),Z6956,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4298 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u95 95),(R (R Z5037 u15 15) u79 79),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2406,(R Z5819 u120 120),Z2406,Z2406⟩,⟨Z3385,Z7250,Z3385,Z3385⟩⟩,⟨⟨Z903,Z4646,Z903,Z903⟩,⟨Z1799,(R Z5179 u120 120),Z1799,Z1799⟩,⟨Z2605,Z6224,Z2605,Z2605⟩,⟨Z3611,(R Z7479 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1123,(R Z4818 u78 78),Z1123,Z1123⟩,⟨Z2021,Z5397,Z2021,Z2021⟩,⟨(R u53 Z2819 53),Z6732,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1331,Z1331⟩,⟨(R Z2237 u108 108),Z5657,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R (R Z3102 u108 108) u122 122) 124),Z7053,(R u124 (R (R Z3102 u108 108) u122 122) 124),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩⟩,⟨⟨Z654,Z4374,Z654,Z654⟩,⟨(R u96 Z1528 96),Z5059,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2441,Z5856,Z2441,Z2441⟩,⟨Z3451,Z7301,Z3451,Z3451⟩⟩,⟨⟨Z956,(R Z4679 u120 120),Z956,Z956⟩,⟨(R u4 Z1836 4),Z5214,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6302,Z2661,Z2661⟩,⟨Z3675,Z7574,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7662 u108 108),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z5281 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z6390,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3993 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1177 u95 95),(R Z4883 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2065,Z5447,Z2065,Z2065⟩,⟨(R u57 Z2914 57),Z6789,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4165,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1388 u95 95),(R (R Z4991 u15 15) u79 79),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2342,Z5717,Z2342,Z2342⟩,⟨(R u64 Z3220 64),Z7116,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z677,Z4489,Z677,Z677⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5097,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u64 Z2471 64),Z6006,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3534,Z7359,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,Z7751,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4764 u78 78) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z5320,Z1965,Z1965⟩,⟨(R u117 Z2750 117),Z6538,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4044 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R (R Z4912 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5505 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6852 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4239 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u124 Z1436 124),(R (R Z5022 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2377,(R Z5792 u120 120),Z2377,Z2377⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4605 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5160,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6138,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3578,Z7431,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,Z7837,(R u4 Z153 4)⟩,⟨Z1100,(R Z4787 u78 78),Z1100,Z1100⟩,⟨Z1998,(R Z5359 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2786 117),(R Z6634 u108 108),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4086 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R (R Z4933 u15 15) u79 79) u120 120),Z1302,Z1302⟩,⟨Z2196,(R Z5562 u120 120),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6973 u95 95),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4313,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R (R Z5042 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2413,(R Z5824 u120 120),Z2413,Z2413⟩,⟨Z3413,(R Z7262 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z914,(R Z4658 u120 120),Z914,Z914⟩,⟨Z1814,(R Z5188 u120 120),Z1814,Z1814⟩,⟨(R Z2611 u122 122),Z6253,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3632,Z7498,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,(R Z4825 u78 78),Z1127,Z1127⟩,⟨Z2026,Z5407,Z2026,Z2026⟩,⟨(R u117 Z2843 117),Z6740,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4117 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u122 122),(R (R Z4954 u15 15) u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2241,Z5673,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7064,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z658,Z4389,Z658,Z658⟩,⟨(R u96 Z1537 96),(R Z5069 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2450 u79 79),(R Z5864 u120 120),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3458,Z7317,Z3458,Z3458⟩⟩,⟨⟨Z966,(R Z4694 u120 120),Z966,Z966⟩,⟨(R u68 Z1851 68),Z5226,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R Z6314 u95 95),Z2667,Z2667⟩,⟨Z3682,Z7593,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27265 ok27265)
