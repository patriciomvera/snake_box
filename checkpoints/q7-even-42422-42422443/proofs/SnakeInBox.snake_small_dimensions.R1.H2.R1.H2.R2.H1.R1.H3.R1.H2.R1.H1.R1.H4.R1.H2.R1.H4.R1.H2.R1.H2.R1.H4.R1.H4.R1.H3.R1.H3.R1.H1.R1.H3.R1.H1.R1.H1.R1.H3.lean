import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33228 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1121531562716496056) (lf 6789194542823244169252) (lf 90117)) (node (lf 105014166282391) (lf 13825515598) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504365) (lf 102266258800686) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 9372063005305799114848) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1812062219) (lf 3195163) (lf 107758448410692) (lf 1812062219)) (node (lf 7046766631) (lf 1117010364258517078) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 131953878499386) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3422740499) (lf 3408215) (lf 3422740499) (lf 3422740499)) (node (lf 34637770711055) (lf 981896874993221660) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534087) (lf 126458199326806) (lf 52232104534087) (lf 52232104534087)) (node (lf 7315693613) (lf 738668410522861582) (lf 7315693613) (lf 7315693613))) (node (node (lf 85232590831888008332066826) (lf 3506559) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134702859493557) (lf 125354929586206) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 1080977167783460942) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 8560262109091584475156) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1204363) (lf 139105000063164) (lf 104464745218086) (lf 1204363)) (node (lf 10625756950164750401552) (lf 16644087928) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 9371873826633658515502) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338129) (lf 1130488178931875862) (lf 6510338129) (lf 6510338129))) (node (node (lf 95117487743115) (lf 3309863) (lf 15570108496) (lf 95117487743115)) (node (lf 1400875) (lf 1144037459715145824) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 963872580610719802) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 8560009903114404757516) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83418980840616371656237060) (lf 3277151) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715618958) (lf 117653516222492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 126459138850916) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 104463134605326) (lf 8523751535) (lf 8523751535))) (node (node (lf 981886983751221386) (lf 138547391594524) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16577454265) (lf 8855364983772758523934) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043033) (lf 9371954909019137376334) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 7969840199041750106134) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 188423) (lf 3383707) (lf 103366441533496) (lf 188423)) (node (lf 1351717) (lf 1035940073407561804) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 12080283700) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 16845668388) (lf 827491) (lf 827491))) (node (node (lf 113810124972175) (lf 3277113) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055131685) (lf 86867055984668) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521091) (lf 13690896460) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 7305793435686459179020) (lf 909421) (lf 909421))) (node (node (lf 10671546515) (lf 3391851) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 1144034160575987740) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 8043708269816829296716) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 82473304375316) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093911069) (lf 1134993976442454046) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 9371927861033094037534) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 1135026961187029076) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523817079) (lf 91269800181786) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1384583) (lf 3260687) (lf 972880879913992252) (lf 1384583)) (node (lf 8412526040113757855876) (lf 117656670355540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042021443) (lf 1144013269855010868) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 15235334214) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473613) (lf 3211591) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 1144016568389681180) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 131955220676686) (lf 5436448781) (lf 5436448781)) (node (lf 2056431) (lf 6936651389728249266190) (lf 2056431) (lf 2056431))) (node (node (lf 10268893333) (lf 3424633) (lf 10268893333) (lf 10268893333)) (node (lf 1532083) (lf 94568603549726) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 8265123241897275113548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124957360) (lf 91269397528596) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 17044242358287) (lf 918833288956182580) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 125355869110316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402653) (lf 9371927891819419615318) (lf 8389402653) (lf 8389402653)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548875) (lf 1040507) (lf 882795692287361060) (lf 548875)) (node (lf 105014032031887) (lf 688135) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 11677630510) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 9298276032309361573990) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624254603) (lf 3490079) (lf 1044942872669569092) (lf 13624254603)) (node (lf 7046832169) (lf 1008926172224684122) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 7600977394952135344186) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3211609) (lf 14161191059) (lf 14161191059)) (node (lf 97318524510351) (lf 1117004865827602460) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 139652339056726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 747675609777618958) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590957989897410068490) (lf 136348368306183) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 8265105228598277226574) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 101166881374256) (lf 1597587)) (node (lf 123156108132504) (lf 16912523388) (lf 123156108132504) (lf 123156108132504)) (node (lf 138551150149804) (lf 9298122879135705120814) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332689952801) (lf 1130491477735243802) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918813498284261508) (lf 3522861) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959775267) (lf 1144039658604183652) (lf 3959775267) (lf 3959775267)) (node (lf 7047094345) (lf 1144016568389894202) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 98966046916740) (lf 3440993) (lf 98966046916740) (lf 98966046916740)) (node (lf 62125695688745) (lf 136347495596060) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 139653278580836) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 107761669537806) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214830107) (lf 837756401035460638) (lf 2214830107) (lf 2214830107)) (node (lf 12819259543) (lf 963857187447930910) (lf 12819259543) (lf 12819259543)) (node (lf 1008925627905540248) (lf 9298239990318203011150) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 882787996645490710) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1237127) (lf 3260681) (lf 118759604551736) (lf 1237127)) (node (lf 95119098552483) (lf 113258758045774) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551768223) (lf 125356405981236) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 101161714188344) (lf 1859779) (lf 1859779))) (node (node (lf 113811198828687) (lf 3440955) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538124849165) (lf 1035914782559158300) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 125358016593996) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 76972122832908) (lf 909411) (lf 909411))) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 1035953265466703900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369477) (lf 9371873843126332932172) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974385) (lf 693635712783958036) (lf 1974385) (lf 1974385))) (node (node (lf 4093878285) (lf 918828890909671468) (lf 4093878285) (lf 4093878285)) (node (lf 1405189058262794264) (lf 9372026940224896368670) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510305309) (lf 1117019159478976596) (lf 6510305309) (lf 6510305309)) (node (lf 8523800663) (lf 101165404979226) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384581) (lf 3195157) (lf 882809986878046270) (lf 1384581)) (node (lf 11745435815) (lf 123151745449991) (lf 11745435815) (lf 11745435815)) (node (lf 125907840311491) (lf 9150566944242804670516) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 118753900347480) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3162443) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 14362001436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 14362001492) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 6936669404126758780942) (lf 1859755) (lf 1859755))) (node (node (lf 10805780629) (lf 3219847) (lf 10805780629) (lf 10805780629)) (node (lf 12550824083) (lf 98966650126366) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 8412724216084984234060) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 96766955749396) (lf 958547) (lf 958547))) (node (node (lf 52228882915343) (lf 1026919677798285319) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 138550008840236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389238813) (lf 9372026971011221946454) (lf 8389238813) (lf 8389238813)) (node (lf 13872496543863466033208) (lf 8560136014899087638560) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 6789194543922755797030) (lf 1138821)) (node (lf 855771900802187406) (lf 14630821978) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570810909) (lf 125356003328046) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232641437727) (lf 1130488178395004942) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11476885643) (lf 3277089) (lf 13288210502) (lf 11476885643)) (node (lf 12416524455) (lf 1117012563281772634) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 8855355991966666555450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 693631314737446924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013756563) (lf 3391835) (lf 12013756563) (lf 12013756563)) (node (lf 105015240155279) (lf 963883575726948380) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 131956025983066) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 792711606051405838) (lf 16980484325) (lf 16980484325))) (node (node (lf 120407194820747) (lf 1089564) (lf 120407194820747) (lf 120407194820747)) (node (lf 9002839869819446395028) (lf 8043699237328807100446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 9371909873022863589454) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056371) (lf 720658410059857942) (lf 2056371) (lf 2056371)))) (node (node (node (lf 172037) (lf 1148555360443678910) (lf 104465416306736) (lf 172037)) (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (node (lf 69823216705567) (lf 9298140893534214635566) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 137999044821018) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 25840603766799) (lf 3211569) (lf 25840603766799) (lf 25840603766799)) (node (lf 11611234443) (lf 1144046255673950320) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 8855419042361449857082) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 792710505600253964) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84023517438318590189256710) (lf 3424613) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 1035945568885194780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 139653412798566) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449731119) (lf 972855591146553358) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537051025421) (lf 918821194328277022) (lf 33537051025421) (lf 33537051025421)) (node (lf 16577257623) (lf 8043744273325080887326) (lf 16577257623) (lf 16577257623)) (node (lf 1117015867454455960) (lf 1080981565829988436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980582645) (lf 127553416003606) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 335889) (lf 3195149) (lf 104466221613116) (lf 335889)) (node (lf 125906229436579) (lf 981897977524863054) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 138550545711156) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 15235252284) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7600842271574581174406) (lf 3195197) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511147) (lf 11543085084) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 138552156323916) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 127552744914956) (lf 614443) (lf 614443))) (node (node (lf 3825410071) (lf 3359091) (lf 3825410071) (lf 3825410071)) (node (lf 3959857203) (lf 1080990361923141660) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 1026932871938080844) (lf 5704818709) (lf 5704818709)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 34636831121435) (lf 1144008872278605868) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622837) (lf 98967589650476) (lf 16711622837) (lf 16711622837)) (node (lf 8389353549) (lf 1144046255204073556) (lf 8389353549) (lf 8389353549)) (node (lf 16712130775) (lf 104463939911706) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1646737) (lf 3326229) (lf 972881979425620030) (lf 1646737)) (node (lf 127005338427555) (lf 138547391594580) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 112162668904506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1859678) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715085) (lf 3457359) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 15435874332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756131049612) (lf 15435874388) (lf 129756131049612) (lf 129756131049612)) (node (lf 9224444023323630321834) (lf 84671925010446) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563942553) (lf 3441021) (lf 14563942553) (lf 14563942553)) (node (lf 31339638464533) (lf 9297996769550045495326) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 8855473095452583051340) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 103364025614356) (lf 974899) (lf 974899))) (node (node (lf 52231030431767) (lf 12483338298) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916399583387) (lf 7896125292435443646508) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034767) (lf 9371954915616207143002) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905641238745) (lf 882793494203629600) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138823) (lf 139104664527037) (lf 8560118003799113007142) (lf 1138823)) (node (lf 53328528793629) (lf 15436128358) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 138550143057966) (lf 139100906021045) (lf 139100906021045)) (node (lf 105784551419033653416149022) (lf 15234875406) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 80999653353768227677749252) (lf 3227941) (lf 1044953867785797712) (lf 80999653353768227677749252)) (node (lf 15637749925) (lf 1026943869403299936) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 927843783457488954) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 6789122472035066576908) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 3539291) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 1080977167783411740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855776895118) (lf 131956428636256) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980484269) (lf 846754801579950094) (lf 16980484269) (lf 16980484269))) (node (node (lf 837756402512576650) (lf 9060384796) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416606375) (lf 927828390294700062) (lf 12416606375) (lf 12416606375)) (node (lf 123709622509769) (lf 9150566958536455831630) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056518695862450) (lf 828744800177422358) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1220741) (lf 3162371) (lf 11811815472) (lf 1220741)) (node (lf 11476967587) (lf 112159112200268) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 102266661453876) (lf 12819325087) (lf 12819325087)) (node (lf 15101264032) (lf 16845635616) (lf 15101264032) (lf 15101264032))) (node (node (lf 81605370651179753903570950) (lf 3309875) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550758563) (lf 1144052852877934716) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 9298194943326812946490) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 846753702068322316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526737) (lf 1008926169741606940) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 138555109113976) (lf 6107603027) (lf 6107603027)) (node (lf 16175194287) (lf 127552879132686) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537319477269) (lf 963857190602063902) (lf 33537319477269) (lf 33537319477269)) (node (lf 1107986675349635222) (lf 9371909846634584522782) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 137453652033738) (lf 1008926169741606996) (lf 137453652033738) (lf 137453652033738)) (node (lf 16980549813) (lf 8560009910810986151962) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598057) (lf 3326221) (lf 891816086621175868) (lf 598057)) (node (lf 125906229502117) (lf 1080977169192976462) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 981883680853753908) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 16845881406) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2214731791) (lf 3195205) (lf 2214731791) (lf 2214731791)) (node (lf 97318390243469) (lf 12080021532) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 119860592590926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 6936642382528994508814) (lf 2056429) (lf 2056429))) (node (node (lf 5972893717) (lf 3539315) (lf 5972893717) (lf 5972893717)) (node (lf 1482931) (lf 1135039055815114780) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 1144026463994544204) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124990184) (lf 87970862596116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 52229017165847) (lf 11678048302) (lf 52229017165847) (lf 52229017165847)) (node (lf 136901614280857) (lf 11543412780) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389402709) (lf 8265123247394833252438) (lf 8389402709) (lf 8389402709)) (node (lf 2089207) (lf 10335535130) (lf 2089207) (lf 2089207)))) (node (node (node (lf 7379454317793767374980) (lf 3277079) (lf 891820484667686980) (lf 7379454317793767374980)) (node (lf 1384489) (lf 1008923970718318599) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 119859250413626) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 5903597691702104670220) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1204243) (lf 3260753) (lf 1204243) (lf 1204243)) (node (lf 34637904994343) (lf 17046683676) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139655) (lf 17046683732) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194637) (lf 720654011073822734) (lf 7584194637) (lf 7584194637))) (node (node (lf 50029859676187) (lf 3383707) (lf 50029859676187) (lf 50029859676187)) (node (lf 101716973740181) (lf 10603888670) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 9298276018015710412876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 111830139851395718072385586) (lf 107762072190996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 963872583764852794) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150619963546) (lf 1135001672419541036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 9372026973210245202010) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933528) (lf 972865486751203360) (lf 1121531563521933528) (lf 1121531563521933528)))))) (node (node (node (node (node (lf 90119) (lf 1121530463204868280) (lf 96768029491236) (lf 90119)) (node (lf 105014166282383) (lf 13825531982) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 9297996778346138517550) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938767) (lf 9372081019704308629600) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9597722763) (lf 3244315) (lf 1044942872669454404) (lf 9597722763)) (node (lf 3288670245) (lf 1135024762768031830) (lf 3288670245) (lf 3288670245)) (node (lf 127007486189767) (lf 136351925076026) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 1008918473160097820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 131955757547606) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 90169483231246) (lf 8389501005) (lf 8389501005))) (node (node (lf 85232590957989897477251090) (lf 3539327) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 101716973625493) (lf 126454441230366) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1135020364117213262) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 118757188632596) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335435) (lf 2089087) (lf 11140726822) (lf 1335435)) (node (lf 123705863954585) (lf 16643981319) (lf 123705863954585) (lf 123705863954585)) (node (lf 138551150198964) (lf 981880382318870574) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510338081) (lf 1130507970141470742) (lf 6510338081) (lf 6510338081))) (node (node (lf 112711552835723) (lf 3375405) (lf 14496284760) (lf 112711552835723)) (node (lf 3154485291) (lf 1035953267547095140) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 981886979388637242) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 87970325725196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 810731505810817156) (lf 3318163) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959233624260750) (lf 119852807913500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 131956697071716) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 7305793436785970806798) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143888236565) (lf 138547525812252) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416508055) (lf 9150512888952648220702) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930377) (lf 9150611994532729618510) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131061) (lf 846759199626461206) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 319495) (lf 3178761) (lf 855785090578890808) (lf 319495)) (node (lf 55528894341157) (lf 1135019265209892940) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 843875) (lf 91266109538342) (lf 843875) (lf 843875))) (node (node (lf 113811198713999) (lf 3309881) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538393350181) (lf 963857187447488540) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 117661435084876) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 882782499087351820) (lf 893027) (lf 893027))) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833297) (lf 1080987063388209180) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 8412643151291691417676) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 5903651739295679725588) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537050976269) (lf 1144001175697211422) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279119897) (lf 9371954882630858309662) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510305365) (lf 1144034160575987796) (lf 6510305365) (lf 6510305365)) (node (lf 8121147495) (lf 792718203121172506) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1646727) (lf 3293455) (lf 118759872987196) (lf 1646727)) (node (lf 1368103) (lf 117656804573268) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 8412697181293080428596) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 16845946950) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5435957261) (lf 3227975) (lf 5435957261) (lf 5435957261)) (node (lf 130304812884133) (lf 13690830876) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167947789) (lf 136353267253326) (lf 5167947789) (lf 5167947789)) (node (lf 1958091) (lf 675618015739559950) (lf 1958091) (lf 1958091))) (node (node (lf 10805780631) (lf 3449251) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 7527046288075924013086) (lf 1466531) (lf 1466531)) (node (lf 103367511405016791359471638) (lf 8855419052257054507084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132506990739632) (lf 6936768486617095995412) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 34636696870935) (lf 927840488210939956) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 126455380754476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304397) (lf 9371954913417183887446) (lf 8389304397) (lf 8389304397)) (node (lf 66527500640313) (lf 101165807632416) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286739) (lf 1007707) (lf 107763145932836) (lf 286739)) (node (lf 105014031999119) (lf 1106004) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860061) (lf 117659421818926) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909873183) (lf 792710506875322380) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 10403045515) (lf 3178785) (lf 13154107460) (lf 10403045515)) (node (lf 7046897705) (lf 1026940570734198874) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 918836584202731578) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 81373255860236) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3227993) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155303) (lf 1135019264605519900) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929432590) (lf 123159932829786) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 91268994875406) (lf 16980517101) (lf 16980517101))) (node (node (lf 102815008776339) (lf 86870344319004) (lf 102815008776339) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 139648580960286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 8855401038958056620110) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 6936669408524805292054) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597603) (lf 14093884496544365527102) (lf 103365904662576) (lf 1597603)) (node (lf 123156108132496) (lf 16912449543) (lf 123156108132496) (lf 123156108132496)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1130506870898262042) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828891447050372) (lf 3408175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745468587) (lf 1144039658738401380) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 8043744288718243676218) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 91268860657676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 98966248267908) (lf 3514795) (lf 98966248267908) (lf 98966248267908)) (node (lf 62125695688721) (lf 138546787287068) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 131956831289446) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 891790797853736974) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944730714125) (lf 10603446277) (lf 15944730714125) (lf 15944730714125)) (node (lf 12013854871) (lf 1080950779504394270) (lf 12013854871) (lf 12013854871)) (node (lf 1117015867454570648) (lf 9372062995410194464846) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852564565) (lf 107762206408726) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1368199) (lf 3293449) (lf 12348801080) (lf 1368199)) (node (lf 125905424130211) (lf 963883578881130574) (lf 125905424130211) (lf 125905424130211)) (node (lf 1144019321196232862) (lf 126455917625396) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 16845832248) (lf 1859747) (lf 1859747))) (node (node (lf 6420178585566483398790) (lf 3473723) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 1116979577059786780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 126457528238156) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 9395896332) (lf 909387) (lf 909387))) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 1080989262411497500) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973385285) (lf 963882476215369804) (lf 5973385285) (lf 5973385285)) (node (lf 62129722499121) (lf 8559982885914686996500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302559) (lf 927836090164428844) (lf 1302559) (lf 1302559)) (node (lf 11511308765289616048152) (lf 9372080983420424912926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107603021) (lf 1135033558256894036) (lf 6107603021) (lf 6107603021)) (node (lf 7986798679) (lf 103364428267546) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646725) (lf 3227925) (lf 107764890763326) (lf 1646725)) (node (lf 127005338443943) (lf 125353251864660) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840344261) (lf 9298185932829023305780) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 124809066037336) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3457357) (lf 9731956877) (lf 9731956877)) (node (lf 8707655931444491223180) (lf 14630469660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049668) (lf 14630469716) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056395) (lf 7010456380421731205134) (lf 2056395) (lf 2056395))) (node (node (lf 12416393365) (lf 3375485) (lf 12416393365) (lf 12416393365)) (node (lf 1482805) (lf 7600869293167915466782) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8486529206778466173004) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 101165002326036) (lf 958515) (lf 958515))) (node (node (lf 52231030431771) (lf 1116991671687872519) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559979) (lf 139649520484396) (lf 105016045559979) (lf 105016045559979)) (node (lf 12839366270349736509468) (lf 9372062999808240975958) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 113643491687329514818043960) (lf 103364830920736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1204357) (lf 2056411) (lf 792724800190939174) (lf 1204357)) (node (lf 855771900802154638) (lf 15033491552) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570745373) (lf 126455514972206) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 1130507969604599822) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 13624369291) (lf 3326241) (lf 13288325190) (lf 13624369291)) (node (lf 15637749927) (lf 1135026961791287386) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 9150503897146556252218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 8559982881516640485388) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161240211) (lf 3440987) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 981897974504865820) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776895174) (lf 136354072559706) (lf 130855776895174) (lf 130855776895174)) (node (lf 15906676941) (lf 96766553096206) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073901723) (lf 229383) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857884217955877012) (lf 8265060166213724373022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 8265123242996786741326) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1859795) (lf 87970996813846) (lf 1859795) (lf 1859795)))) (node (node (node (lf 303109) (lf 140204511772862) (lf 882802289357127728) (lf 303109)) (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (node (lf 69823216607263) (lf 8855473078959908634670) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738332016672) (lf 1130506871300915232) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 25840603750411) (lf 3244337) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745452195) (lf 1144046255808168048) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 9150566947541339553850) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 792710506539778060) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256777027746147745798) (lf 3457381) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 91882494582086001678942224) (lf 1117010363385823260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 136355548954736) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 118756785979406) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946378253) (lf 927828393583034398) (lf 1946378253) (lf 1946378253)) (node (lf 855785096216887446) (lf 8265105202209998159902) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1794139) (lf 1117010363385823316) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 6936696432321592819738) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 598033) (lf 3244301) (lf 882808887366418492) (lf 598033)) (node (lf 99517413531813) (lf 1008919575154917454) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 139650057355316) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 16845865020) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600842271574514024582) (lf 3277119) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915460059301) (lf 918828887084204060) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 5534689832924518449166) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893719) (lf 3391859) (lf 5972893719) (lf 5972893719)) (node (lf 3959840803) (lf 1117019159478976540) (lf 3959840803) (lf 3959840803)) (node (lf 102762974708232082422267924) (lf 1080976068271833164) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510795824) (lf 6936696429023057936404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 52229017165851) (lf 11677319173) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 102266124582956) (lf 16711622825) (lf 16711622825)) (node (lf 6107537437) (lf 1135043453861691476) (lf 6107537437) (lf 6107537437)) (node (lf 2040055) (lf 107762474844186) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1384601) (lf 3162391) (lf 12751454270) (lf 1384601)) (node (lf 15503515811) (lf 138546787287047) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 113262180548666) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 2056286) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879456909) (lf 3178833) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 16107044892) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 16107044948) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 6493974567954688507918) (lf 1941613) (lf 1941613))) (node (node (lf 14564139161) (lf 3473789) (lf 14564139161) (lf 14564139161)) (node (lf 33538661720085) (lf 9371783745845017919518) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 9150621000632472748108) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 104463537258516) (lf 811091) (lf 811091))) (node (node (lf 52231030431759) (lf 12483354682) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015911211163) (lf 9298077842039919706156) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 8855473103149164445786) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905641238713) (lf 107762877497376) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204359) (lf 139105000128748) (lf 101166210285606) (lf 1204359)) (node (lf 10625473221738958618640) (lf 16107217008) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 139649654702126) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 16845488142) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 81000833945388945089052676) (lf 3309861) (lf 14496235600) (lf 81000833945388945089052676)) (node (lf 12416589993) (lf 1117015860944044039) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 8043708259921224646714) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 6936696424625011425292) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83417800140907063963435012) (lf 3195229) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 1117005965339246620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855776862350) (lf 136354475212896) (lf 130855776862350) (lf 130855776862350)) (node (lf 15906480301) (lf 103363622961166) (lf 15906480301) (lf 15906480301))) (node (node (lf 981871590588432522) (lf 117656670355484) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416606359) (lf 7896134291938117009438) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930391) (lf 9298140911126400680014) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 8560117995003019984918) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1351813) (lf 3293443) (lf 118759067680816) (lf 1351813)) (node (lf 12013838499) (lf 963882479369502796) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 7527109350565335220276) (lf 17114325179) (lf 17114325179)) (node (lf 1843360) (lf 1130506871569350692) (lf 1843360) (lf 1843360))) (node (node (lf 81605370723237347941498886) (lf 3178809) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550758539) (lf 10603446300) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 9298239979323086733370) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 8560136003903971360780) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 1080983764853276700) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 139654620758136) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 5903633724897170210836) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214830101) (lf 981871589245796382) (lf 2214830101) (lf 2214830101)) (node (lf 1107989974287171734) (lf 8265123216608507674654) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 137453652033690) (lf 1026940568519524436) (lf 137453652033690) (lf 137453652033690)) (node (lf 16443547829) (lf 87971265249306) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 79791760605869320014184452) (lf 3162383) (lf 108864268189756) (lf 79791760605869320014184452)) (node (lf 6641602578041397330052) (lf 1117005966212005966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1080962874132299828) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 15235317828) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473615) (lf 3227973) (lf 3288473615) (lf 3288473615)) (node (lf 130304007577765) (lf 918833285130780700) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 666610816484802574) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 3252619) (lf 3825475609) (lf 3825475609)) (node (lf 12550840499) (lf 1144046255204073500) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 6493992585651732906004) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 34636831121423) (lf 1008901983103090734) (lf 34636831121423) (lf 34636831121423)) (node (lf 1116994424494424216) (lf 117659287601196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510256157) (lf 8855419057754612645974) (lf 6510256157) (lf 6510256157)) (node (lf 16577781975) (lf 127553684439066) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1138699) (lf 3293463) (lf 8560181070686570725444) (lf 1138699)) (node (lf 2751782949) (lf 1026938371710943318) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 123157785346106) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 6493893502061884063756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (node (lf 26941189316623) (lf 927853678659469340) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 119861129461846) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 720654012013346830) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738724379) (lf 3408255) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 117658348077086) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 9372081008709192351820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 891794095449096212) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 1080966174210916410) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224218816401005428890) (lf 1144008871808499756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690001951) (lf 9298276025712291807322) (lf 53332690001951) (lf 53332690001951)) (node (lf 1121531563521933496) (lf 118757993938976) (lf 1121531563521933496) (lf 1121531563521933496)))))) (node (node (node (node (node (lf 155659) (lf 2056315) (lf 103365099356196) (lf 155659)) (node (lf 87421577519247) (lf 688133) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 112161863598126) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 9298194966416557129828) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10403029131) (lf 3277083) (lf 13153992772) (lf 10403029131)) (node (lf 3825541157) (lf 1135024762902249558) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 138550948364346) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 666609716033650700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122169870) (lf 1026932871938015260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 136353804124246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 7305658328797149446158) (lf 8389500973) (lf 8389500973))) (node (node (lf 85232590957989897477251082) (lf 8926167047) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702591025301) (lf 131951999451166) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 1144027563506171982) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056439) (lf 9932881940) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 14093884496544902529118) (lf 11140841510) (lf 1597579)) (node (lf 123705863954577) (lf 16644104312) (lf 123705863954577) (lf 123705863954577)) (node (lf 138551150198956) (lf 1080959575597416494) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690018385) (lf 137998776385558) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552868493) (lf 3440941) (lf 127557845188696) (lf 112711552868493)) (node (lf 3959791659) (lf 1117018059967332359) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 1080966172667183162) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 6789140486433576091660) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83572884127876) (lf 3342687) (lf 83572884127876) (lf 83572884127876)) (node (lf 1450033) (lf 123151745450012) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 136354743648356) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 882783597659455502) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143888236557) (lf 139646903238684) (lf 18143888236557) (lf 18143888236557)) (node (lf 16577405095) (lf 9298086841542593069086) (lf 16577405095) (lf 16577405095)) (node (lf 136904298930329) (lf 9298194954321929224270) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566565) (lf 103364159832086) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 581639) (lf 3211529) (lf 104465953177656) (lf 581639)) (node (lf 88253503491431971867082756) (lf 1144026464464650316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 119858847760436) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 15235153968) (lf 1876195) (lf 1876195))) (node (node (lf 96217938911371) (lf 3359035) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941055082509) (lf 981871586225405980) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893003) (lf 8560172032700990390284) (lf 893003) (lf 893003))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 1135030259721961500) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 8855365009061525962828) (lf 14698569875) (lf 14698569875)) (node (lf 16040714415) (lf 6936669407425293664276) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946329101) (lf 1144001175831429150) (lf 1946329101) (lf 1946329101)) (node (lf 1405154423310975000) (lf 9371972897029367824414) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510305357) (lf 1080987063388209236) (lf 6510305357) (lf 6510305357)) (node (lf 8121147479) (lf 8560081968405024210970) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1187973) (lf 3326223) (lf 12617236540) (lf 1187973)) (node (lf 10846892702916925472774) (lf 119855693643860) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926090784102505085681668) (lf 8486484157588052852788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 1859664) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3260743) (lf 3288604689) (lf 3288604689)) (node (lf 130304812884109) (lf 13825064988) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 138552290541646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 82472901722126) (lf 1958059) (lf 1958059))) (node (node (lf 12416393367) (lf 3473785) (lf 12416393367) (lf 12416393367)) (node (lf 1466515) (lf 95668115193886) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 9298140910026889052236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974965) (lf 7010555462912068419604) (lf 974965) (lf 974965))) (node (node (lf 52228882915351) (lf 98961684070407) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 131952938975276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5704884253) (lf 9150611998930776129622) (lf 5704884253) (lf 5704884253)) (node (lf 13872496543863466164312) (lf 7969840204539308245024) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548899) (lf 1007675) (lf 11006509092) (lf 548899)) (node (lf 720663361889681550) (lf 14362386518) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33538661785629) (lf 119858445107246) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451359) (lf 15234859020) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11476787339) (lf 3211553) (lf 127556503011396) (lf 11476787339)) (node (lf 11342766245) (lf 1035947769988956250) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 7896125300132025040954) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 5903633720499123699724) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3277145) (lf 12013723795) (lf 12013723795)) (node (lf 97318524477583) (lf 1144026463994478620) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 125358956118106) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 7010555459613533536270) (lf 16175177933) (lf 16175177933))) (node (node (lf 120407194820755) (lf 98959536390151) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002857885867424759972) (lf 7600977379558972555294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 9150548944137946316878) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056419) (lf 84672461881366) (lf 2056419) (lf 2056419)))) (node (node (node (lf 7158066364012550996100) (lf 115457101795695841518534718) (lf 7969849220534656024624) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 16912539772) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576082975) (lf 8855419035764380090414) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510288929) (lf 1130507970409906202) (lf 6510288929) (lf 6510288929))) (node (node (lf 918828891648401540) (lf 3457327) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234467) (lf 1080990363332509798) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 9298122885732774887482) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 6936768482219049484300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 139646433132572) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 136354877866086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 108861181181966) (lf 8523735119) (lf 8523735119))) (node (node (lf 33537051025429) (lf 10604290078) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819161239) (lf 1134993975838146590) (lf 12819161239) (lf 12819161239)) (node (lf 1117012018962432152) (lf 9372081009808703979598) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564533) (lf 10066984982) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1630343) (lf 3326217) (lf 127555697705016) (lf 1630343)) (node (lf 99517413499043) (lf 963883579015348302) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 131953475846196) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 103360737558588) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238059478307651596) (lf 1134993975837704220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 118756651761676) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 3457393) (lf 1677910037) (lf 1677910037)) (node (lf 1080961228892078224) (lf 1117018059967332380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973385237) (lf 981896874993287244) (lf 5973385237) (lf 5973385237)) (node (lf 62129454063665) (lf 84672327663636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18144022454295) (lf 963864887183458348) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622761) (lf 95669054717996) (lf 12416622761) (lf 12416622761)) (node (lf 8389353557) (lf 1144040757645852756) (lf 8389353557) (lf 8389353557)) (node (lf 17114800375) (lf 855768596964950042) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1253521) (lf 3277077) (lf 104459913527358) (lf 1253521)) (node (lf 15503532199) (lf 136347495596039) (lf 15503532199) (lf 15503532199)) (node (lf 918844288368394372) (lf 9298194940028278063156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 15235481688) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715087) (lf 3408207) (lf 10805715087) (lf 10805715087)) (node (lf 8707709976289488486540) (lf 15033171996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713499443340) (lf 15033172052) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056363) (lf 693632414249074702) (lf 2056363) (lf 2056363))) (node (node (lf 14563877013) (lf 3391869) (lf 14563877013) (lf 14563877013)) (node (lf 31339638579237) (lf 102265185058846) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 9150611993433217990732) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 846758100114833428) (lf 974947) (lf 974947))) (node (node (lf 34636696838159) (lf 1135006071070359604) (lf 34636696838159) (lf 34636696838159)) (node (lf 105016045559963) (lf 7600977387255553949740) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438240419868) (lf 9372081014206750490710) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 136905775456473) (lf 855771896439357472) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1335429) (lf 2056379) (lf 8560081975002093977638) (lf 1335429)) (node (lf 855771350710796430) (lf 15301910628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11658617006051033448476) (lf 131953073193006) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 69825364353055) (lf 78071970005006) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 127556637229126) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 1135026961925505114) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 9298077849736501100602) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 84671790792716) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 1008919572671741980) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813011087502) (lf 138553095848026) (lf 113813011087502) (lf 113813011087502)) (node (lf 15906676909) (lf 6936804512115580141582) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868947) (lf 1105948) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002857885867424645268) (lf 9298077834343338311710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 8486484171881704013902) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 6789194535126662774806) (lf 1859763) (lf 1859763)))) (node (node (node (lf 565253) (lf 140204511707326) (lf 107763951239216) (lf 565253)) (node (lf 3422855203) (lf 17046757502) (lf 3422855203) (lf 3422855203)) (node (lf 1432179320012783646) (lf 9298194936729743179822) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1843416) (lf 124805307940896) (lf 1843416) (lf 1843416))) (node (node (lf 43433863667727) (lf 3260721) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550791339) (lf 1144050653720461432) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 9298140900131284402234) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 96766418878476) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10256777031044749778950) (lf 3539301) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11216124826914660876304) (lf 1135024762163740700) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 138554572243056) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1044913185855619086) (lf 17114734831) (lf 17114734831))) (node (node (lf 4093878299) (lf 927828393717252126) (lf 4093878299) (lf 4093878299)) (node (lf 1107989974287270054) (lf 8855401012569777553438) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6376087579) (lf 1135024762163740756) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 7010483408616565243930) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 335897) (lf 3260685) (lf 107764756545596) (lf 335897)) (node (lf 125905692598437) (lf 1026933973664432206) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 918833285667848244) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 104460249071678) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 103915460059277) (lf 11677319196) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 13825114190) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 5903624714399380570126) (lf 1958125) (lf 1958125))) (node (node (lf 2214797333) (lf 3424627) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 1135033558256893980) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1117004865827668044) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 720657310548230164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18144022421519) (lf 11678031918) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 112161729380396) (lf 16711622809) (lf 16711622809)) (node (lf 8389353501) (lf 1144050653250650196) (lf 8389353501) (lf 8389353501)) (node (lf 17114783975) (lf 10335420442) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646745) (lf 3211543) (lf 127556100358206) (lf 1646745)) (node (lf 15503581351) (lf 139646903238740) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 12482936890) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777095) (lf 15571116136) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 3211601) (lf 11879587985) (lf 11879587985)) (node (lf 26941189349415) (lf 16643981340) (lf 26941189349415) (lf 26941189349415)) (node (lf 129756131000460) (lf 16643981396) (lf 129756131000460) (lf 129756131000460)) (node (lf 7584194661) (lf 6789122473134578204686) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 112160789856286) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 9298194953222417596492) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 811059) (lf 882786896194338836) (lf 811059) (lf 811059))) (node (node (lf 86441664369572614550798350) (lf 918836587491065914) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9224227824150620029098) (lf 981879282807242796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034719) (lf 9150621008329054142554) (lf 53332690034719) (lf 53332690034719)) (node (lf 136905641107641) (lf 87967239110688) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1335431) (lf 1139548161054703804) (lf 103365233573926) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 16107233392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100905971885) (lf 7896134300734210031662) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 81370504888340) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3227943) (lf 127550328914000) (lf 81000834017446539126980612)) (node (lf 15637815465) (lf 1135030260460388448) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 8855364999165921312826) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 720652911562194956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980732527781374738436) (lf 3342685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781442908838841073806) (lf 1135020364117164060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 138553498501216) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 855761999895183374) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952621714) (lf 119855693643804) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819308711) (lf 8043708244528061857822) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509721) (lf 9371927887421373104206) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389599349) (lf 101165136543766) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1613957) (lf 3416479) (lf 11811930160) (lf 1613957)) (node (lf 11476983971) (lf 981896877879017548) (lf 11476983971) (lf 11476983971)) (node (lf 105015911243935) (lf 112162266251316) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101264032) (lf 90166597910564) (lf 15101264032) (lf 15101264032))) (node (node (lf 81605370723245044590043142) (lf 3211577) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6862972516324592599178) (lf 918821190502694940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 9298276008120105762874) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579047833768) (lf 103363488743436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 1117012562409111580) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 139654889193596) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 6789077440436839301140) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477261) (lf 1026907585385365534) (lf 33537319477261) (lf 33537319477261)) (node (lf 1107989973884518550) (lf 8855419026968287068190) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 137453651968154) (lf 1080983764853276756) (lf 137453651968154) (lf 137453651968154)) (node (lf 1135043461982748852) (lf 90170288537626) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1187975) (lf 3211535) (lf 972880879511273532) (lf 1187975)) (node (lf 8412490009117514285188) (lf 1135020364721520718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 1116991671688134708) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 16845930564) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957263) (lf 3342661) (lf 5435957263) (lf 5435957263)) (node (lf 103915728511117) (lf 12482723868) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 125358150811726) (lf 5436448837) (lf 5436448837)) (node (lf 1941675) (lf 81373390077966) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 3375481) (lf 5972959257) (lf 5972959257)) (node (lf 12148170915) (lf 1144050653250650140) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919587504) (lf 7231862348601457147924) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52229017165839) (lf 837768495663366196) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 119858310889516) (lf 1531963) (lf 1531963)) (node (lf 8389402701) (lf 9150566962934502342742) (lf 8389402701) (lf 8389402701)) (node (lf 2023655) (lf 7010555469509138186272) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1006739467) (lf 3326231) (lf 108864805060676) (lf 1006739467)) (node (lf 3288670247) (lf 1035945570965700694) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 125356808634426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 78074720927756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 34637904994319) (lf 112155823800348) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 123159664394326) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 87970459942926) (lf 8389501029) (lf 8389501029))) (node (node (lf 50029859659787) (lf 3441023) (lf 50029859659787) (lf 50029859659787)) (node (lf 103916265447589) (lf 119857371365406) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270018969750) (lf 963883575726997582) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056437) (lf 8560181044298291658772) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282395) (lf 13691297868) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227823600260169882) (lf 9298140892434703007788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 9372063002007264231514) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521802424) (lf 10738188320) (lf 1121531563521802424) (lf 1121531563521802424)))))) (node (node (node (node (node (lf 286731) (lf 1024123) (lf 104464611000356) (lf 286731)) (node (lf 105014032031895) (lf 1089620) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064438813) (lf 113261375242286) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938719) (lf 9298276031209849946212) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 11476770955) (lf 3408159) (lf 8560262135479863541828) (lf 11476770955)) (node (lf 3825606697) (lf 1144031962022789206) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 139650460008506) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 666609716973174796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3178841) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943849737030778894) (lf 1080976068271767580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 138552827412566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 747675608838094862) (lf 7315497005) (lf 7315497005))) (node (node (lf 85232590957988797898440714) (lf 117656670355463) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996881045) (lf 136350046027806) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 8043744299713359953998) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 127553281785876) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335443) (lf 14093884496544902529086) (lf 8560118009296671146032) (lf 1335443)) (node (lf 88521290481808) (lf 16912449541) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 1135002771931168814) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018337) (lf 16845553686) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 774698310208405636) (lf 3457325) (lf 15570108510) (lf 774698310208405636)) (node (lf 3959808043) (lf 1135032459483644004) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 1135009369000935482) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 738667310071709708) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 810731505810817156) (lf 3375457) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695688749) (lf 126450682986524) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 138553766936676) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 882783598598979598) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537319477275) (lf 810734803271188510) (lf 33537319477275) (lf 33537319477275)) (node (lf 16577405079) (lf 9371873817837565493278) (lf 16577405079) (lf 16577405079)) (node (lf 1117015867454570696) (lf 9371981930616901648462) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566549) (lf 104463671476246) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1171591) (lf 3227913) (lf 12348686392) (lf 1171591)) (node (lf 88255274414894044227608580) (lf 113258623828046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 123157382692916) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 16845766704) (lf 1892579) (lf 1892579))) (node (node (lf 113810124955787) (lf 3391803) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538393350157) (lf 1008893184392282140) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 123158993305676) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 107761535320076) (lf 892971) (lf 892971))) (node (node (lf 14429708439) (lf 3375473) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026328744) (lf 1144037459110920220) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 981902380672499858) (lf 9150512914241415659596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9372026984762097385646) (lf 7010456383720266088468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4093878293) (lf 11543814188) (lf 4093878293) (lf 4093878293)) (node (lf 11511308765289616048152) (lf 9298194927933650157598) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402715) (lf 1135030259721961556) (lf 8389402715) (lf 8389402715)) (node (lf 8523800679) (lf 96767358402586) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253509) (lf 3178773) (lf 127555966140476) (lf 1253509)) (node (lf 11342766243) (lf 119855827861588) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943860034904068) (lf 8855419039062914973748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003056068993060733092) (lf 2056272) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3342663) (lf 5436088337) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 688156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 139651802185806) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859787) (lf 5903651735997144842254) (lf 1859787) (lf 1859787))) (node (node (lf 14563877015) (lf 3187075) (lf 14563877015) (lf 14563877015)) (node (lf 12550824099) (lf 783713202218582046) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 9371927886321861476428) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 792714904586289172) (lf 958563) (lf 958563))) (node (node (lf 34636696870927) (lf 963869285229969460) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 136350985551916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389304349) (lf 9298194958719975735382) (lf 8389304349) (lf 8389304349)) (node (lf 13872496543863466164280) (lf 846764697184600096) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072827) (lf 11006623780) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 14362402902) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570810925) (lf 123156980039726) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 16845471756) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13624270987) (lf 3244321) (lf 972886377069412422) (lf 13624270987)) (node (lf 11879653543) (lf 1080983766262743130) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 8043699252721969889338) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 82472767504396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 3342681) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 113255335444508) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 126458467762266) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177901) (lf 792711605111881742) (lf 16175177901) (lf 16175177901))) (node (node (lf 102815008776331) (lf 229381) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424759956) (lf 918821191039942686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 9298122896727891165262) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056403) (lf 6789122477532624715798) (lf 2056403) (lf 2056403)))) (node (node (node (lf 106501) (lf 140204511772910) (lf 855780692532379696) (lf 106501)) (node (lf 123156108083344) (lf 17046683653) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705583) (lf 9150566940944269787182) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510223393) (lf 124804905287706) (lf 6510223393) (lf 6510223393))) (node (node (lf 1171471) (lf 3178801) (lf 1171471) (lf 1171471)) (node (lf 12550774955) (lf 1144040758115811430) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 8412697184591615311930) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 7231916387398939181068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256524826167014998022) (lf 3391845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672337) (lf 981902372551442460) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 138553901154406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 9530114062) (lf 8523735087) (lf 8523735087))) (node (node (lf 1946378261) (lf 10603446279) (lf 1946378261) (lf 1946378261)) (node (lf 16577454231) (lf 1144001175227105310) (lf 16577454231) (lf 16577454231)) (node (lf 9150593986187843141784) (lf 981902372551442516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852433461) (lf 10067099670) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 204817) (lf 3178765) (lf 855787289602146364) (lf 204817)) (node (lf 125905692565667) (lf 981897977390645326) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 136351522422836) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 138001326522428) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390292645) (lf 1144001175226662940) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 136353133035596) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 9396011020) (lf 811051) (lf 811051))) (node (node (lf 2214797335) (lf 3482023) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 1144039658134208540) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1008918473160163404) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 6493974571253223391252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18144022454287) (lf 1026915281966759980) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 7527055302971760164908) (lf 12416622745) (lf 12416622745)) (node (lf 6107602973) (lf 1135039055815114836) (lf 6107602973) (lf 6107602973)) (node (lf 16712130791) (lf 855768597904474138) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1384593) (lf 3293461) (lf 12751339582) (lf 1384593)) (node (lf 11745419427) (lf 138546787287045) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 9372026952319524274228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 16846094424) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456911) (lf 3440975) (lf 11879456911) (lf 11879456911)) (node (lf 8707709974640019669132) (lf 15301640220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 15301640276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1663147) (lf 8559982882616152113166) (lf 1663147) (lf 1663147))) (node (node (lf 12416458905) (lf 3416479) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286613) (lf 837756397747126302) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 9298185946023162839116) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 8560136008302017871892) (lf 974931) (lf 974931))) (node (node (lf 52228882882575) (lf 1144013270325116980) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399648923) (lf 918828887621337132) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 9298167939321234718810) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775325369) (lf 104464342564896) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347516) (lf 96768163708966) (lf 1597573)) (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 136351119769646) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186958) (lf 137998239514638) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 42334217805837) (lf 3195173) (lf 118753564754000) (lf 42334217805837)) (node (lf 12416524453) (lf 1144034161046044762) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 9371864826031473524794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 6493974566855176880140) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 1026933971449659420) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 139652607492186) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980484301) (lf 101164599672846) (lf 16980484301) (lf 16980484301))) (node (node (lf 120409073868939) (lf 113258623778844) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819308723) (lf 9371864810638310735902) (lf 12819308723) (lf 12819308723)) (node (lf 103972048137830297449857048) (lf 8855419053356566134862) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1728691) (lf 96767089967126) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1155205) (lf 1148555360443678910) (lf 108863462883376) (lf 1155205)) (node (lf 11208532131) (lf 927853682350473292) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 9298276001523035996206) (lf 12819325103) (lf 12819325103)) (node (lf 15101264032) (lf 137999447474208) (lf 15101264032) (lf 15101264032))) (node (node (lf 81604190059559036492267526) (lf 3309873) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11745452171) (lf 1144052852743716988) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 9371927876426256826426) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 101164465455116) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10256777031044682629126) (lf 3359079) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318524526761) (lf 1144031961552699420) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 139654083887216) (lf 5839167571) (lf 5839167571)) (node (lf 16175194319) (lf 9530228750) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888187405) (lf 86870344761374) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974287270038) (lf 9298122870339612098590) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825607806998102042) (lf 1144031961552699476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 720660609083113498) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598041) (lf 3293453) (lf 7969885255928744820796) (lf 598041)) (node (lf 125906229469349) (lf 1035941172919189582) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161584323) (lf 8043699249423435006004) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 138001460740158) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1140973581) (lf 3547567) (lf 1140973581) (lf 1140973581)) (node (lf 103915728511141) (lf 1135002771930857500) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 117661569302606) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 6493920524759159963662) (lf 1941731) (lf 1941731))) (node (node (lf 3825410069) (lf 3473779) (lf 3825410069) (lf 3825410069)) (node (lf 11289668610479358230546) (lf 1117024657037197340) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 52232775721031) (lf 1135019264605585484) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856689) (lf 8560009907512451268628) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636831121431) (lf 11677319175) (lf 34636831121431) (lf 34636831121431)) (node (lf 136901614280873) (lf 113261241024556) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510256205) (lf 1144052852273938516) (lf 6510256205) (lf 6510256205)) (node (lf 17114783959) (lf 118757591285786) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646761) (lf 3227927) (lf 891820483728162884) (lf 1646761)) (node (lf 8486285992611741450374) (lf 981902375437156438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 16846225512) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 792721505079378060) (lf 3244369) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 26941189349391) (lf 16912449564) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 16912449620) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 7010483402019495477262) (lf 8389533805) (lf 8389533805))) (node (node (lf 32437673631771) (lf 3359103) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973740197) (lf 113260301500446) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 9372026965513663807564) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 679987) (lf 8560172037099036901396) (lf 679987) (lf 679987))) (node (node (lf 86441664369572064459407374) (lf 918836587625283642) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 1080958476085788716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001999) (lf 9298194960918998990938) (lf 53332690001999) (lf 53332690001999)) (node (lf 136904835801273) (lf 10738073632) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1597575) (lf 139105000128700) (lf 855775194974240806) (lf 1597575)) (node (lf 10625756950164884619280) (lf 16643981317) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916332548268) (lf 9298086850338686091310) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510338137) (lf 16845537300) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017453136398098436) (lf 3260711) (lf 770128) (lf 81000834017453136398098436)) (node (lf 15637881001) (lf 1144037459580928096) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 9298086856935755857978) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 720652912501719052) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980840614172431630340) (lf 3244383) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715651726) (lf 1144027563506122780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 139653010145376) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 855762000834707470) (lf 7584211047) (lf 7584211047))) (node (node (lf 981886983952621706) (lf 119855827861532) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819308695) (lf 8265069173412979130398) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043081) (lf 8412724217184495861838) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 7305757412386998288406) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 122887) (lf 3514795) (lf 127555160834096) (lf 122887)) (node (lf 8338730055520019054755) (lf 1026932874152804428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 113261777895476) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101264032) (lf 15235055652) (lf 15101264032) (lf 15101264032))) (node (node (lf 96217938927759) (lf 3227961) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 927828389891653660) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 113263388508236) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 104463000387596) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429659287) (lf 3359083) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849681) (lf 1135026961187029020) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 927853679062138956) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 675621314274443284) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214830093) (lf 1116979577932939294) (lf 2214830093) (lf 2214830093)) (node (lf 1515577) (lf 9298140884738121613342) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 1117012562409111636) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023543) (lf 8560036932408750424090) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1253511) (lf 3244303) (lf 12617121852) (lf 1253511)) (node (lf 8412526037914533249156) (lf 1144027563976278094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1135006070466052148) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 1022435875957178438) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2214731789) (lf 3162439) (lf 2214731789) (lf 2214731789)) (node (lf 130304812916909) (lf 1135009369000722460) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 126457662455886) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 5903633721598635327502) (lf 1958115) (lf 1958115))) (node (node (lf 5973155865) (lf 3408249) (lf 5973155865) (lf 5973155865)) (node (lf 12148170899) (lf 1144052852273938460) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 9298122895628379537484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990128) (lf 90169885884436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 52231030448159) (lf 12080685108) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638710399027) (lf 123156845821996) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510190621) (lf 9298140915524447191126) (lf 6510190621) (lf 6510190621)) (node (lf 2023639) (lf 792721500716531744) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1812045835) (lf 3162395) (lf 972885277557784644) (lf 1812045835)) (node (lf 3825541159) (lf 1080981567239487574) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 126456320278586) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 5903624713299868942348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 25841409253391) (lf 963882476215304220) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784527) (lf 125358687682646) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 6936714440123032567822) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 123155906297886) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 981897974504915022) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 9932767252) (lf 2007267) (lf 2007267))) (node (node (lf 88521357582479) (lf 13691314252) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 53332689936415) (lf 9372081016405773746266) (lf 53332689936415) (lf 53332689936415)) (node (lf 9187586568371679461560) (lf 127554087092256) (lf 9187586568371679461560) (lf 9187586568371679461560)))))))
set_option maxRecDepth 524288 in
private def p33228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481e0778518952b2a546ef80790c1e03bc28c8d9aa3ff34748fa87f70d6647f43c8878523fe480c8fc8e38a40b051c1dc520382e2480607a8078a3ff012402583b88f1b1b843c686a90eb147f63708c7d8d621d623c6c78d1ca647f440a8c7ca3fb349c2058aeea3f318bc73351f7912e21123c6c6e10f1a1d7a8f8c5971093016c424890c8f1b20548f8878d23ea47dc35886eb23f213c423a51fb908e256c47b51f99c1e399c37584ef1cba137c66451f79cce1bac01e803709de397470784df147d47d63708758a3df011c191489992b62262555caa9155601e23c6c78d0dc220543be86a923de1d6c33182d70841067e0b98078833b067c010819ca3e718246c751f185ba10928f7c78d0f0a1ed435487fb06fa198a8f4c3e523d216da8f6c53d08b6123a8f5c3bd076a042c0b28148a3d3233c46b8918a3cf20443ea873b1061240e07a822c91db258c48146d38e46148436988ed0a09479646b88ce927b253c49e497792ee2314413c809104e1dc41f051e3a1de25aa8f0c0770699477e8bc86f0a2ab190c8aa51dd8f8e1c9c41251db81de03328ecc6e70f2616fa8ebc47b0cdd475614d83daa3a7131c2755187896a01e2856c815239e0fec856836706d2461a43fc96710fd4746424805aa39f205437782b9057642aa4a0c88f117f256c45f48ed928225bc47648c39246230a8e6c53b0ac1472e33d86baa3931c343ac51c78e4220928e2c7390ebd250e4a186d2a3871cd441751c18e1e13448cb51bf903e1e042dc51bd8fae20ba8ddc47b212546e62a1802c92db20542dd879707f920f641e896ca36f14843a951b586c24572420c84112d6205a8d9c2b50de146c68c286f0887f205415a843f0e8620dc3c583fca35f032428c51ad855e45422e0c815032e135c2e091aa9057202441551ab902a0aec0cb83faa353123411551a784523ff241ac735106944f639b911ea17f205485f43cb80b644f41e551a58576063c8bbc43922ed454640a836122a1468e2c185608b5720541b0843907ed169e2d380750b55468640a8441106d467e0a3820e86930a741a24347869201bc1a3519d902a10ec854519b902a064c85a51998fbe051c1de457d828e15de2be87890aed465e39b86f0a32b134c267802ca32720243e38727104d19ce3218672a323191c39e848d0fb61a1a62ec7a718b9463e2228830a31b0a4c1468662927f191c3258276922f210449f86d2907f20fc48b518b92de24428c3c4d7230d46260498195230f13540165185899a132401650eba1d624428c1c02903354606049845d022600b28bfc41b0e320ba28bec68b0ce145ee8ab897ca2f31924325802ca2ef20541b083fca2eb1f24307882491d7253c47551738e2e20828b8c96d12de25228b7d0af128d45b638d911ea2d71c848b4c809104d459e32287b70e22198a8b2cfef1ee606dc75f516381920ad421e831ea2c30ad418f515f8c8a1c5488f515d8fbe051c1db515ba28e25da8acc7970afd455e4b1893aa16742cc369515588f619ca8a9c93d129e24128a1c82d22860c0a8a8c43907e94386870882ca29f05ec871514d8a6e157a8a5c53d0fbe051c2bf4825901220928a4c17307b5451e4bc896a915b253c456514590120a9c2178307105a450e456894f12fd450606980d1004201b40a4513f8792016c89ec8c110932514424513b86ca1e6408783b6a273114c2484677809619dc1878276872b00ec146823704bd0e2e1c58783072944de07a822e814f00dc16e80a6a26b21a44b4888c830b14f42dd4183830a00140c1513381be086a898c109020e1e62897c35b07e944b63ef8148a2571ce405680a70e1a022415b86f0a2530d641db512780721ed4095422b8fba08aa892c23704b9448e0268459098e123a890c4ad09d5447e40a82af0de1447639e911b898e1bc2000c00900021544232511980960a4403c4123820a048a88bc28707894456082816b0245444e155871b09961bc2888c16f044d443e02684b100f144367ff874d1fed442e1709104a2134414054871b05d1441e0788226a20b00dc053489792d2225a881c16f0459000e00480030002016c23e884311bf259c46f48c7918e25bc4435101885a02d40fa50ff81e602a287ec80f0e221edc40e50fb820604a2865c813219543e6404843121aa431c41650f780da16a287ac5370b06157a879c7450a3943c60c68191005943be4bc88c4a1db08141de50eb907a25ea874c147042917063cb85c0a1cf121c01650e584b20baa871c809085e1cbc153882b21c3431c1f250bd8c821eb438090bca1bf051c2bc50dd86b60e4a86dc6450cc143663ef8798a1af204c26585bea1ab20242188177080e0a941f250d389661fe2868c17f07d1433e1b08798924f42bc49350cd902614f4865c4d10b7142de40990b6a1931ea4382840f102d430e40a836107e91b0640490c3108225ac36388c7107a25ec414882b0eca1b0440b46c787c61dac36350c792f643164b788c6a1872024462897707c61dc441450c186a20f8285fc361056a0fd285ec2430cad1b1e1f286c7102d42ee25a86bca173216c4b388f2a16f134485ac53d0b8142ce4b78940a163114c25687b308e142be4bc8976a15b16fc3cb83faa15716fc2a18545005908ae323873f04ea1a1a114c22900da08aa854c7d9106d1ade036807306991ad635a80770d6d) (ReplayFast.packedGroup 6 0xec12e45bd902616f22ddc8130b750ff640a83fc8b73204c2dc45bf902616fa40fc80f103d02ae01b80aa815300dc054423f8c9608fa094c0390251049601c8124819f011c06740d3808e034a343c6470d0d43ee01c90fa829301240a440d1808e0342065c0470195033602380cc815b00dc05641278072049a933c0390255198e32286628ccf191433346858c8e1a12341c6470d051a06323868084b700ec12d42618076098212fc03b04bd11be01e846e88db00f42364473807a11ca238c03d08e111d601e847487eb20541fa43f7902a0fda1fcc81507f10fee40a83faa193201c86446658c8a1992334c6450cd120864078820903b203c40e481b901e206a91cc03b2471211e384884694871c3c52151d99026476249fc04b127d42c601e90b09d530b1c1618ea8907320e4007408f8196023404786f0a4cb34d460c832717d1498e249864908b61e62930c6e905760ae43cc925f8a7e1504016525d8e4e19c292dc4590921496604780cca4af0ad421b831ea4ab011c025831c9cc7191c13a8e629b1f363c3078615176d363e5d286131b1d494e3808243059549461b084392331493e1a18e0ea47f1f1c3e48de6a0433c8417d902087ab0f5491f46618f66434c330524d8fa215e43c087fca4271cbc3938c34900700942699212900320043bd8802a497487431f523582e208ba90ec5a32439359691a8b0b1aae173c6b2524982ce05943fe52478b4215ea922c5a50c79490e39b9241898e146291fc3d300f148f6697847b1a0d48ee0dd81bf1d0d48e6030801d04bd48de00c801b033548d691a85e50ba6370291acb2b0b962cfa916cb891a3a086457b52298fa60f5409d83b698fb1cdc63e4841900e2102913d0af125947f637e87a523f70a9c217872f12ef201c4bb51f98f0215a43fe51f78f4a1bf440bc807102d47d63238e62914f253c4535147a00a3dc41b89040a1ff00dc01e84f4a183178c5034e6f8e6e146a733c2a72181398e35087cf11dd0b4616886f0918b1a844624a85950a098c19283029cb33d6475181ab1f75383e39b875e950b1a84399875a92ef205c8a3897691e3253c4784a718c0a2092526ca29132200dc01e85e909ea27f2462c7330eb1210642088c48acf159c3cc4a43806e00ec19d82ab05d522964988963114924ee3da893a94731b943af493b807200ec1ac83d1072124ce39b875892170194034834490631cd441848ef8e661a0a423c645108d216e49d896311dd211e3d986a90cc108c61188037007a1bac279881310b6211c54985cb14e1211e40985e3108d224e4a7893290b7290c51e85cd108f28e42e88a64900b204440a831108951e46393866e8f1b256c423805a8c6323ec10e88d51125165e29891fb00b514ce5b2842f16d908c6299877d0f0a47f48fa86b30dc21d7c3c68a85149a48bc35086890c9a20143c887491cce38e42cb87f70c6201e42d0816702da387c7078e63093a39640188e270082392c0ad8e6701ce1b843af890b057e0cec42d82311cde3904142837100b647dc1224e6f8f221e141ca83b89cb31e9437e864107220e3c12083ff0ca6205c498896312e1242e40a890a9c1f1e4440a877d092600ac42d833b04ba0e44485c4212452394a42dc7910f0a09dc1dc46319c96056c73380e701e603bc19f8e0f1c3601f401f86310172216c4b3888b23f2087a318c811102a072c0ed844b1cb1165e733877d0f0a48bc71c80e70fc21ff473784a702ba18c429888f712b6242c2cb85950aaa43fc249802908a639742a78e1f02d6049287fce630aae39ca299c77d0f0a47f48fa86b30dc21d7c526922f0d421d243f084f71cce38e407392350ffa39bc0ae86310a66125491680ef244d14ce7338e6f094e13dc3c787850aaa1654485895b11ee14cc87f922d0af603bc0b28078a1ff136c2489139004a397426f90ff1c1d48d673392350b4201e40778e1b09fe39ca91ace6709ee125473184fb1ce548ce1858276a46315b4109522fa40648043fe522b920e21ce4b38872a43b169403c520182de4802526c6e10dd6011c0268517243a1fdc915922d1499254e4b789530ef148b67338e6309fa386a526c78f009201343c2857b149a39bc2ad8e62a45701247135229a4522f4c2028bd0a45310242078c38a44f0f5403c5225843a380e70188769c772424434c96910d1088671d8220a447223c110521f8b8e487a910c8b71246218a6b0cdb90bc6358290fc5d10b9a353a90ec04b00921e143c883b8a43703ec0985219a43217bc2f885f31b21486690c8da10c06378a90cc6050c1236226eccd930c1e376290bcde10bee367290ac5f90bfa361a542c6e1150a1d7a909c4930a394846024804b0779483e68a8d1d0b8a3342906c7ad12ab258c4aa8778a417256c4855209911647fe4b3885aa3e7087471dc90b1c07256c4474ab9957247cc6ef4ab98c0a183c6cd4a85a3ea1e348fe87850efa2a143fe83d50d661e143be87fd07a22ae451680789573193440a834304c2321440a842117d2314420082431c752a165428ab91c05454e3e5855f22a619ba701c811102637fc6eb85c31c052ae68fe91f50d6620445428ab9102637fc37586e10b4a166c03c8ded01de146473986031b592a168fa86b323fa204c37586e123fe16942cd8a851ce52a5647a885192d22142542ca950c0a18245428d8f00f2)) (q (ReplayFast.packedGroup 6 0x1e0c1fd533f86c24cfa9acc36907f54d5e07880aca6ab03b406853538e7a09cc343535182364d3e4348874a69b1cf4378534b810a066a9a4c72f10594d1e3dc841906b6207436e83faa68b0d841db533386c210ec999919ca6872154436534180da0d2a99fc437056a0ff22c9d22b0b254cf63e08828a677044c2a3802503354ce638c841b10394c663e99318a66f09d41de4a95952a027299ac10b02914a161e89284a6671b941fe53318e32207298cc7b526314cbe3e99318a1a31cbc868532d8482194a995c73d0fb61234340532982322d6a3d6c2430f5a194a993c6d107d14c962198828a63f10cc98f53238ee220b2990c40512994c7e397882aa50b0d64942531d8f7220724a7c7d90e86253a98dc7b10ff9256e21682a712b54c661e887fca62f0d641e8838ca62b0aac176531385560c7a988c7bb0f314c3e15586f0a61b0d6c930912ea61712fc398850ca6130fbc3cc530784322bca982d1950de14a1e3dd9286a60749841fd52c98e7a4b22980c7130f76436a97fc7cd10654bf6041802ca5f71f3c3434c338e5e30ca97cc5850ac14bde12c8662a5eb1f6c3414305816a1cc418252f3909625aa978c07700e616c28d1c53723454bbe37782eca5db12fc05a87310a11477e07884ee87e7065c0ca83f323bd4bae0b885b100e208b2974c17707c54b9e1ad838ea5cb0fb40ce42e385c61bc2952c53725494b8e4348842a5c3096496fc7150cd14b763898470a5b70a941f252d98e8a1bc296bc2af07e94b561ad8798a5a7023406952d1855e44ba967c08722094b360b78078a597132c2dc52c9891a144a963c45708d94b163ea873b105d4b0e8638828a583235c47b52bf8d1211dc34052bd8d1216043f252bba2b6205a95cc73f0d014ade11d825aa56b114c24752b3902e478c1f152b1896e1a02957c1cd1f4d4ab6085912ca557153c7c252a984323ff2953c46511ba016a952c5850abd4a8e38887b710354a864b388ff8fca1ab647f895c8cc31ab4330529f8e2611ac86d529d92a625ea94dc2b506454a661df838ca52f022c065529582e616c2949c79f0d1a1f9a948c8b710894a3e140878ca51b0ad41fa48cf8862233c935528b8116034a944c68d23af1bfc8eb528784b20e328a0d141214d4a163da838ea50704cc439883aa503022c066527f8db6206a93ec10b033149ee2638512a4f31d0c93bc7cd105d49d63a191bca4e70d441f452718e2e206a937c8f1122949b638b881ca4bb1d048de52478b0e428a919cefd03ae3b9289fc287227d486e14a8260a4031ec43fd51f9853a1ae28f5c7a10b161f928f4c53d0b71475e2318650a37f0a9c1f4518f853a1af28a9c7cd228b1d04417514381de034228ac6e30a29450682587e3214544ae2298492a21316143f250df901a47a2369c4bb0da543464049142811f011c04748038032200a855c64322a5399e90891ea92f300dc895496f902642aa4b4c03722111b1e40386c68cc3191433049678f96475a4b1c813237d2586397914492b7203486849598c8649724abc7df21bd25463c491f8929f20448c7494d901a399a4a2c04124351e4632187909287012c919493785364802498c7d1248d24be0249140825700dc09543e5901a0f92328c6410ca1046e018811a8cdf190c337424580660912232c03508c90276017809c813300bc04c409b805e026a04fc02f013d04ce0208132826301040984137808204da09ac041026904be020812e823f00c408f40b7807e02da05dc03f017502e601f80b8817b00fc05e426580860992090c0310241119e01a8466848f00cc123411d8062047223ec04508f911fe022847e9053202441446718c8619c2495c96f125d212e4bc884a91ff25e449b48f992f223fa44fc945113d21564a28854916b251445a4861928a2182472c94511f1238e4a288e491b7256c46d489d92b6227243bc95b10ed21ae4ad886a91af256c47148a991ae22a2444c92b111124964a789429247253c4a6491d92c6258247ec96311f9246e4b1893091ab2354492490f91aa247246ec8d511b923ee46a890e91d3235447d48e791aa239a1abc92306ad22de49188b69143248c450489b9246226a46cc969123523464b488d8917325a4468488192d22202262c967098920e64b388388ef325643bc484d92ae1de2425c9510ef1131647484c486af22e41ab405b909a016a422c84b00b5210e422805a9077210c02d400f9076003a870c42f0e5e20240bd82a721c1233e46788d7130620b28bec71f0c8645f2935c60d086205fc1f1877710120f9436887710d9a20b44bd891192de24442db43e1901a0f821f4c80d07d10f8e40683e287cf20341f3482d901220b22dbc80b0b6d194e32086528cab190432a46578c82195a92dc04d24b549660239258a49f1c3c9274831902220c28edc04723b523be32388eea4d31c3470750ff8e1a43fa118c80f046147b602691ec906b204441a51c39022470a8dec811237944b6024912c8cef0a3c33b40a781e6029a8c6c645231944e60269138a2ff0abc8bf51638e8a458a8b9c80f22e545d63969174a16b204c85a418590260612897c815225d44961469124a22b00e488a41238072048a13bc04b04ed124e0268492892f013424b4491809a1242247c04d091d1256026849490672044419482f902220ba41bc811106d42a640890a884bb) (ReplayFast.packedGroup 6 0xe541d88f388ae343ec76e80431e160e8c78b83ab008a3cb432c854f1e5212b42b8465980863c2c4f283711e060e5432d87b31e721f8c5364571a1f63b741d580451e5a42c422985730cb215c479c49858526472a32fc7e30c9e2a922b9c45308e115c61d580431e160e8c78b87e314da27ac2a783711e523c0c32f847087633c0c1b8864f13d10eae0218f0b008a3cb470d857102ce15b425785ad00920ec41d583a30ff619ec931457180863c2c0228f2d0092386c70c857300ee0ec41d5826d0ae2498a2b9c0431e160eb42b983a31e2d15ce1df80431e1601147968e1b1c3215cc038804907620eac89d85710f32498c22d85470cfa123c33fc4d10a3115ce33f8efd02c63ccc0218f0b008a3cb40248e1b1c320eac53485710ae601e44c389890b0a26122b9cf33008a3cb42588f390fc6288a2b8c5710ae61e6233fc0431e1601147968e1b1c3219fc2b88573275519fe7999495042e18f433f4a6987620e8c3fe467f9e66010c78580451e5a29e45348585153619fc8958f290a9e3b7499790fa8cff19ec33f87f8a92b189c79b54939dba0dc478b5491846e096aa47c0f3220952361b087dd076d522e1b382b907e95226334829921b5521e0b68122a8431e7ca10548581e613baa41c0ed252d52060248047042951fe37782b9237216e2a3ec4cb0b7951ee0c991cf07f951e607a9234a8ef14ec2db5417a82e2572a3ac7b1267122164308884a63b1c2c20c931ca8e71f4c1db4763a57620923b0c7630daa1d824b3c64312cd51c639a919ca8df058c0a451a18e824682a36c66f0fca11dc2c08574a8d71ec493852a18e46190c34792a0a8d31d048545467849a509aa32c48d0fb615d2538c7c914e1518e13983b8a4471e3491154618fa6433aa2fc71505d9466e8cd81930dde0ff2a2ec6910fc94476323911ca557422c95590a2a19f2054867545b83264e22a2cc4d10a25507ea0f8652a8af0d643ef83b6a8ab064c2d5545381c20cc404c945190a222c2a27d41f0fc951363f2944b8d5a19baa24d1690d9a0f82a23c91d129551163ec91c2a887088c2ce863ca8831cd48de543f922e228aa1ed36722d150ee112863ca8734b1c23684530ae9434e23a84b521a550de14c8260a86b11ec8ba860f12fe23c4282543390221f649db54318e421be4295874ea85f0a941f0542d8d120c943a8542b8fba1e62a07c7210f821a44a079168a53325fc4be8893123a194c3f3824125315076a0e897ea853179c604542786b643741c6816b024925264958948a84b41744be54238d22194ca0f87e6a8431a44328541f9256257a996c893265950764918750a837176460454198fa60f448945417a15e2092a0ac7a9080a205aa09d16f104950460b685a8a5ef1c5497b530d902a4c32a07d16f0e9d5036a068167029215a41d4940aa81b0434087940b8fe21fb43cc5409836607849ce4139804e008409c936ca80f44c49f954058926123c891934ca807043c0868798a803020c0759105015243bc06593ff898e1d149ed486591ce21929fec73f06354fee07681fb044d4fe60b3856d02914fde07d811ea5f71ae497d86be89eb13d436d84ec8c63039c318852ca7eb0d9c15c83faa7b3126c227811d27b211929f9c1690249446e38a86628cf311c423687132235088633c856b0925016636e86ef09e101560b780ed230d014602c805500a208842c853f18e121aea28dc7bb0cd1145628a851a91bb253c1a5485991ba21629f7c6bd00e616ba9f6c7d9088e20ca9a0c07326814fae097800b04c94fa64a78346a7cf0d2c14d829d10014f960b7822ea7c701c411753e18e86112485453df8daa1b8c27853dd8fb245129edc71b261d4f6646e8870a7af05c42d753d58e9a429a9e9c10302494f460789234a79f127c3c653cd86b24e1a9e5c7d9106545663ef814722b246629e4c7dd0e7e09d434153c78db61bbc17453c58e324c721ddc285006601040a891d087670eec3c583b2a787291c3048a64a783044404283ef03414efe2da8b12a77b04443cc53bb81f604729dcc11d269e25129dbc3590f314ed611d825ea767196c12f486f8cba1afa42bc05700a60164122889b10de215c9d8c11b000a02629d7c10502494eb61d3839b0f314eae1d58798a7534d0c08e53a78cba11c29d2c7df0af14e8e4308920a7430214054539f88a644ac34e8470a73b01f405c809b2737214442e539982364d3c098539786ca00b205dc07d01754de69bc885e910703fc0c0813110ee220a9cac65908e14e4e0c0884f90fe213a877c08301d60332413d0af21de209a9c8c80d271e2494465897f104d4e3e3b68775271b45a49c5d0c707c14e2626885bea1cf497c9b685750286439a9c3c7d30769440e07a9102a30f00f48c353858a7a15e282ec91d0fcd3f96830905d0c523f929c1c84b12b94e0606d80d91fbd4dfe0b5837f07b54df604080b8a6f7039c06e8ef2a6f321dc0974f5d806200d40198f5ca6ef1f7434353758a9a0472402c0ef0622201404753738b06161c67a53718e0a1e9c40b536f91aa21f29b6d25f0af14dae3cb8578a25712b48955369855a1bc29b3c91d12f94d962038ad8a6c74d8c200840315a14d8e5e9840d15b9481e2638737240d4d862088ad0918f10b41539101118e0f929adc2af26b64ce286cc81506c243629afc16d24cd4d762f28d76a6b7))) (q (q (ReplayFast.packedGroup 6 0x1c3437855ab92de065401652d5902a4b52a67c743299d0c2618480ef011d56a63c087890ff936462bb87d112a215d25dccd9117722e9c3018bc09b2356a46c8860b1bc156a630886071b390c860b4822686330c843728318ab4f1a749e455a58f022072ad1d12f0f721b7440e55a1a0ca071c7c25587ab0e13aaacfc163029215142dc559d849e08faaccd2dd09e113b627684f10e2615ca0fad59903e9249e8e389270c65566e0769280ab3322244c0559782d204949d781090b7d565620183e2ab2703c46f7c0852209371e6e385c30b92171c5954db9967236e42f38deeab231f2c2c292a0a8f71e5ca3d558f8dee5052ac6c79d0ec5562e1588094ab13562459285e3160556262f485e71a9d561e38d910509e9561623d868d215521fe0c0887f10cd537e07d94deaa6707f42de4dc79b8e2d142e68b249b8f17542e78dc6aa5b128422784fb2a654eee0a693baaa4f549c27d952c921b47444868594ab07145489593a322461cf428c558188da4e8c22a8512aaff123ca8e8492a77b044c9de557d89c20714abdc07d2af5279603989e4aaf7035c04d55798e26198aabbc44f2a9555d631085b50c3108ce1198264aae700d425091d0aae312bc03c55138102544aa04c4e1281155be3f787f5226155b626d852caad74744448821caad30dc4a7c42f1896e5592173c2e70dba0bc2ab3c029274d55960b888e0a857009c13b83652855558e0fd9400aac30084882555f82e654baaaec4b508e1556e25884928757096c1d5825eaab305cc3fb84b70b59555e07880a8aaab03c488255538ef60e9c1c7531186b24c42aa8c029089a05242aa847ca747114c256846c8c37037427f86210b6a02e49d1861aaa9f038c26f809aaa9b01fc04d552d91ee23d446b88512a5a552e24e847caa9316d45dd5225829e07349128130aa8f05c4aa2c0ed045953c6461887aa9bf0534a7894deaa87035c26f84ff273955060fc9334aa7f01f406b80b8aa7b500c0a44941843625041e4553b87520ebc3cc5539895e123aa9bc0fb29dd54d604180eb015154ce2ae847caa630e841cb8798938b0a6488749c3938a270c03c552f853e0f6aa96c009013553de08294f6a79f01149e740138026006c03c552b8022006403c5529a2620492a93c49d09f614b29d8c85127615496271809aaa4701b403885b0aa431154237551f824e449c89852a78fa21f3c2494385808a113c953437786ee097a1bcc12706f20e143cc54a383b2528aa8ec73d0d05546e1bf9114810f021c04486f0aa331974237551789fe077405c53a7896a4e9aa8ac301016d52461469490aa2713f405c551185f602daa87c1e126f954360ff9400aa17082494b53ab8e1e4eaaa84c1672669541e55f8ac50c122b3a54ac0eb2209238601b80f100f114be25080dd09be01f454a852e91a3126c227847d08ca234447055058e8220daa81c515098e144c9ef874529b14f163e285370f421fa44ae88f90ac5487e20e93c4a41f115c2394d61a43e483c6b085d90bba353290fd21f241d35966b285118a22540c2f385e31601540e2888b230bd23532288c5d50b9a174457e43138a1e1444378430986120c4c37853d981fa06bc2a893d8aa0303f41b8811a90df12d4437465b8cb60e52a7fc84529fb230c1e254fb82b2153471dc11d1c761642a7cc285078953de0b68124a1ef01c487b54f584ee008c06554f3853e0a5c33153b9829a03ec0f281af277153c69a7811ca9df06eca76c21d226a0472a75c385252153a63dc87b704bd539e17482ef01e602a2a72c04700ba0c8c1a554e386de055c08d54e1829a537e07d812ea9bb19143238d252972348a6b9c68b1ae5002e0058244a9b703aca6cc0830195535e01d803705dd23063f188c0a9ab01fc04c54d382da16c29f1c07527c54f4e0b093d2a9a305a411754cf889220da460c8c1078d210e3c6884310a64ec643493b0a99b008409254cb873a4c4aa64c01900ba02a2a63d4a50249531604180cea98712bc2d854c190f204c2a5fc92511960f9aa5ec06f00da0f6aa5dc07500ee0f6a717c1a91c5d52e63478d20a81f1bd4a0754b782c6080411354b582d2499aa59c13124561642a58c68b1a5952be3488aeea95b1a3c3488b48a957035c8e854a9820a04a2a53cc411892118c61e54a5804202a2a51c14f02615286a4d949f8bb652762e48ceaa9372b9c2e18aeaa9331dfc40d5497896e1aea5a8cb510d1a2d2aa4ac0c10a314c1e9838b84a7570d0c3af532f8c8a192423852f790a202625abc06500ce08ba5a6cb4d16ae1a2c5a9529182d6499a931c97b218a0f8a8e5c21916f144ee32286491c3712cc2384e19a5220cc26ecc17300f20a6c14b82ea9b1309dc1dc4aa58c1e2e7a54dc191031a45e253cc6151b1129b63bf8a698e32206a4f5c823243237624f4c33b0eb52796037822e93131c843e09168930f1eec97b4985896226122c9c3db0fc2164c099438980820e2477248499092164232fc8451186445a1d8c6d50dba0c7a1d5c71521b50e260218f0b008a3cb41d583a31e2e0ec43da87bb0cb23ccc32f84b1095a3ce41c48f288cbf1eec3da80431e16011479685731e52261479c83898fc6197c5368f030a9e0e2476e465982ce15b42b8c4af0b590ec60218f0b07463c5c1d580451e5a43ec76e85711e66059c2b684af0b5a42c43d987f11e52) (ReplayFast.packedGroup 6 0x1a244c3560f86ba583a56fc5cf15bd5ace3a09240ad632034489891912aa479436783e8ad5f12cc236560f855a583a22ac6450e2a4b8422a96a8ad5b13d425684ecad4f00ec01b82e68cc7146cb538662ad57009401481989e1b07747865311a5c2261c98884572d4d4be63e292f8ad534b844c396a7896a11b2b52c4c709e159f6231967cad471dd449256a1840a0ecab4fc7db11dd5a76a5e9110859b025c38382ccad3701cc0368344ad330c14b48918b11555a5e3838924ad2b0a6c1a24f199e323e8c0ee8ee09e3307640ea8f189dab3cec7aa81ef1da93a3674f8e7903de3a32b49c2af06b6105c1fd52d1882e4b42b48c5390c165a3e25f85b6a36f1c8c8db568d8b7616f43cb86ef07f55a2e3488e08ad130ff437286ef106e1e242df5687a6825962a11c6f528455a160dc81bd1d115a0e04380a8ad0357c40cd54e7a9ce0214177567f883646b2b3ec6f50d225084b3dc9490ea159e626391ae88ab1154378567781e602b2b3ac6d52ce71b8c275567188aa11cab37c71723a559b63928750acd71f3c341566984a200b285fc437217d599ea44964508d9460e0129182accb10f4b1148e980b623a4296502d80e201d41134f659eca153481656638f8a16143f456618d120904331448b809a122c016565f852209da958c5ad0ae24ac2b1ed12506360c8c14a963ca897512c3f3565d82ce0522b2dc6b72cb303d4113565784ea4ff299bc7dd266d5826b0485b8acab024c04284f0aca717942e78d66aca301240238212a653064c4b6c96d0dde16f2637d32918dd593e6fe8dab0c0637aab26c79707de16fa8dcc81507fa1e649de81972371476e18d91db0645592e1b395ed07f9592635e8662ac8b522403b84b52c89591e8c68276ac8b096c331552789c2549ab21c80b0a72254a85dd18d0cc642ec33456418e2a0b5c3318669096a463ab1fc073052204941c8563d81de0d32ac8c7a12b215226334948904b558ee49e8672ac730d8499f853d032e150c733826f005958de3e087c91b6558d63868737098e490c2898a950ae613ba8d7c745235d58ce15a843d07f958c6263870d24862a54278562f810a02aa996c6910f3e1bd4a0e8989064a25fc99682e8ac5b0a7cb15c4b10d7d58a613a95f5077a0ed401481650291589e13a87dd27920ed434483bf0fcd50b639f831b285a1a0ab12c6890ea1588e15a912eac43030428a561f820605221f9c4cb0e1a0fcab0ec2b304de08fab0dc6fd0f4a194ab0cc5bb0b7a1514b0bc4d700595856139823eac27150c26a85b8ac23132c8b6560f849a08fab06c70d2c17132c96596098f261bc2b03c7370a315816af693f4ac071a44a128988a97f2034a5f5601853e1afaa0ec7210dea2624348941cabff0a8c92955fda33a1b94aee55fb8a7a255aafcc2af21852a1654291f4abef0aac38786f08edf18340bf882b10521b34365876f21bd57d611593c92be712c4247513d8e1e134489e41f58e5e185405a81f5105957c629e92caabdf0d841fd55ed8046009c0cd496390421b6c4b1543f864e0a8ca1f82ccabd7008c15694e692eb103c15183272192494c4548974a5774aec8b455e9a82a478c99052e986a2100c974542f86a21004a175303902a4c0a1f9c81507e553be0aa94eeab1b0a14a7e54ed82aa53b2a9bc14f2a6d549e0719526870b126c1c2437982d60de2a72c06129c951fe15d947ea5431f2c9505261902a4982369c6f90da553e603693ae813f128404f522581fe4892a15c14f29f1186e040861a927f24fca1554358f825632a04c0dd28114f162c293c48273019c09c53ef8e5a50d29c7c4b727dd1b26364938e919f1834467550182ae5402a89c0dd2a25545e06e9516a6231914988539d81ae4e7202ac29f00a9579e2e78ad4a73f12d49cf536588024d929b0c40f26c14a4e3e19292abcb12cc2d655c78962571aae0c2992b81568e20c95a2a7670a649d94377852e0dda437c29910dd546625a9518a8431bd4a1053cd87a24f324b3c72912cd088625b8220a72b12d49ca535b88364d6a9a9c7dd26a502ee06b80baa70303749c0537b81d24dea4acc7c712b125160a689448f231f1c3c84943851e250a095c1690255575607595d4952b020c54a55e382d24eba1c4c03f071115ce2568572a98b03aca6255e1888e51a2970c7bb25c14ad625692b484631b641185139895a44e2892c03b2249577e3a280c90645577621d90c2ab5f0d7cad74e3b82b238eaaedc33b26294bb630592eca53f1f348e146ab8d564a7aaecc2ab0635575e05a873108661854416897f115a23c418386d10a1953ae25b85b0833f0a6c0cf485982d653aa233c46d2af211c204fc0e309be119c42c809ea9d753aca9455d5810643bcae9c7450195574610292812b9f1d1494b5281840a4a02ae6c07700e20d2aae5c07700e20d1439c834cab931ecc33155c78cf61242ae2c6db0a31570e2cd8576ab83197412f537581fa05640d79374ab7f1c3c3ae55bd824a499c010801304a64412addc0ef252d42e685c852cab731b94377851ca9df1544a7755b7803e11c2adac2990cba56d415f825d00564e9aadac8510532197402b805309324ec404f836b09b6097c0159518967f1b5437282e8916b11542364891916a2242591cdc716722c8c2ec8b3eab671f442bf55b18126024437855af86ba00b2ad6c737098e)) (q (ReplayFast.packedGroup 6 0xb6e36d86e30eb50b3e16782db0de15fce0d88ea2afe31cb460f56a9ac265aa2234c713230a11a4016545f855e517a234c46909d55fbe151832705994c2e05a930aafdb0abc1a257eb8e12198e3dd8662afd31e2441757e78e8a4c3abf2d7bf10355dee3d0977aaf531cccbd457e38f42118ca2757e18f765edabefc7332f29509e1ad8393020a509abeec4cb2f7e49b2bedc97d10595f660138198a57f12ec3a792bf0a0958eeb1d8904a85b0acca1657a98e125ea2bebc2a72f4d513e348944f28415a5e40682a509765a5a944c7a125115f563e091c6af735ee42e78aecafa743ac538530d8f72106498657d18e4229c2be7c3ff07c95a8e20382a50df65a8abe6c42b13114e0e3d0853727055f2e8638988af93191c35a8e74a4a73dc4a548fca914b2294929572f8fba5cbaaabc0852aad15ee92f857aaf735ee468557c7886645a2be2c70b10415f0e396817708621854931882caf735e5c57697b92f83132c93897bf8f0216e2bdec7330fba5e52bddc7b9103d5ede2c285370f4223f448e97b70aa54e36217872f054e4e32bdcc5e5198d5edeb8c9108a58710c486a861325855ed629e90d8af6756c40cc57b182ee10c4931916886db1a4437a87c10f4225fc4be854911262474329836d0fcd152634886410f8220243d0897f12fa224c48e854912a95ebe06487452f5b46bc377831eaf5744941d94837906e1b8c8f457a98d361d6abd3c7310976245ab87c4bf2e1d5e967018134af471b9417657a18e1e0baab0bd6132c2e16e2bcfc72d0c2a2092a32c68d12b14af699592bd28c95e7638782ecadb7190cb6d46738e4e19cabcdd0bf291609dabccc43b27955e5e68e85e715d943a63dd90e90721197e143865eaf2b1f142c2853711da24742af92bf22114dc62049370a5e70d449799414ac931bd4492564584b65914b24539786c64e5abc9d1e90dc646f2bc8d06320ce1f8c820578f812e3ad2bc6c19303095e2eb178ea2af131c2c40d57878b0a184c851506b9ee615448354663acd2198a1bdc37b0f315b5601d80390725587e39684bb272120de3eb883682c30584b0f52279312489cb6a50e984ae094413b4895888643a241cc35506a620e444a8244af0b1ee440d578381e24f92bc0c1932c651de64048778aeff512420f4bb38e5e45a2552c28d04ed29e653c8613154929e653c8bb2aefb1c8437b92baaef71a44a1097798a961f92bbbc1191eb1512640987392225364e8bd86728ef31b243bc895523ca25f4a2446c98d9e1b22356c68d25261ab44ac4bbb97765ddc30a860d1b255dde6f8860b1b4146c602588150e1a1ce499f82b504de062cb9d91b0aeeb3c6c0ee8fea97772f0c5dd8609173d46ce39c91b2aee7418c82a854f1ee1027603e80d7013957de39c95f6aee312c42bb453f8af215dc29f8490aedf5314106576d851e0d12bb5c7d710655da63dc9270a1bf05ec86f48c782ee231abb3c7d9088e20c2bb2d0651e3607bc7d25731ae620ff2b44c44103265a22bb1c3f10de15d8626384eeaebb04b4bae575f883657e2baec3bf22514d4607d814d26a15d6e20c95fcaeb30e3442c8392aeaf0d8421d841b25ad5d56a919234845b05c41164935a9d612dc49a53c5825a0efc9e257538e761a029c1c7c527064422987c71914da4c3aba8c4b308e959a601e803b0cd1198eb348662a87312d4a1c574f888e479a94ad4bb25294be629b92f8ae9b476c1379188a4ab0ad439c833b24aa290c4098437267e0c6c0cb819504de45e48c495f6ae9708dc17557498e1a5d1e26584f0ae8b178c2f38b0cae871f942a58650ae8305142a08114ae7f1a6c9e4573d8fbe4812b9dc78706c210e48bb818f2422062c8bc573990d623da0b2c16523a95cde3738798ae6b12ac4865733832651f2b98c2af08515a8eb5183e6ae5f1cf4340572dab5e1e62b5dc5372d755caeb0995f4ae531b3c3ba83e0ae4f05fc0bb8b40a70b166c3e89384a85b09c4a1657258fa61ed41e887fe87f30ff41fc835b085152263d99488ae471e042df57218b9a179c5a0571f823227bab8ec7450a315c6e0c99176ae331a2422f90daae2f12a4296571586b658cab89c7cf0d015c463c1878b0ffd5c3e39889248a931f942a49420ae1b012c0268686ae171bbc175570984ca227c43c57078f764b52b82c19326655c0e11b83b8ae0308dc13b56ff8e3e1a3c3e18670adfb482410e56fb8e26436ab7cc0fd02354d469a8812ea26b44d410e56f78d1e1f0c3f356f58e261992aeec2af2bb95aee32196baade7235402d56f1a26204a2b0ec3632c395bbe26885bcaddb4ef40cc56eb89a246bab3dc7ab0df259ec8eb56e984de4f3298bc7b5262d5b9e2219336ad430d6426596c704de58742de831906fa5a82b72c44322b95b8e05f80f6adc31c0432856df8c861ca449256dd8a7a1e62b6dc729122d5b660158469291144263d091088d0b1f7434256638f42598ab6bc74509a21bc2b6ac46328415b4e04281a0ada311c427a56cf84ea0ed2b66c7dd04ea0ee2454c691115158b69e4962d04555b2e0fe8226a2131f1488456c980ea24d603986be91531bec3298935123622a44a582cb0d9a1d42b63d47d2c2643c2b62c3a110b15b0e290874ead831c8c34886f508c61484a10894992921d3ab5fc29106315af60bd8bc0ad771f2c4aa56b984c65ade1df83b4ad6b) (q (ReplayFast.packedGroup 6 0x42bc414843116f1226622887b9175a329c44c87b9310e10c45fc87c1105225ec86290d5165522663dc8bad08a2329c218988714de29cc3e0987506d61e6c44c8dcf048a5074b01940f02be129c32f48998f72621c2288ca7175a1f04c3a87bb0f6a1c3c44c8c27264a25f448e88b311de372c34698870f82208c3cd87830ef62582477c7b90f6a1eecc3a9887175a1144653870f1132309c45987c1264a25f448e877b11de1a243e088230f361e0c4b0c44b2d6e1f9a459c7c1264a25fc49e82a70862098ca32896121a2372c05780b5064a1ccc6c1875d130a145c25c84c71aad22663dc988708a2329c5d684310f8261d445982751132372c8ab87272fb522ce15587b9310e1144653833b0e721c3c5d684310f821e6c3c1877b063a02bc3ae933d0d1225f44c0891d11121f9c1df83b9025a456c0fb489984c609d4a328dca88a31ee467b8b790f7261bc228897b107a2264457c5e915cd1146c4387c123ba20a498f842b08a12266c3a878323ee0ffc4578899198122be2158433251a302244cc78121ae05d42659875310e47dc1ff87c10efe1df4573841303822f6486582af0e36335499681f519e657dc60444c58bc22b9a228cc090f064a34c408cf0848b1f04bea936728b902ce3dc8af6816311dcaeb400d854e10ccc4387c130ea0dac3cd877b0e6623bc340826308ee43444b095d7016602c419a88b3115e2264262800d08a209128adc177165532ee3dc8cf698071f0463f8cbb0e665e543418681279232b4131847718064cacaeb8c9e9aab1ee45c485d916f12cce3e48b329057456c4154b29833a4e8415782ec96132c2459485e91aa9123624697ff25924d4c0a29194974718245d158958dde143c1915893854e5c3ab58d6b10b6d58ee3c0877b0afd4c8e404872d09762494465897f26460f822b2c12d04c658ec2b2588f8d6a429ac45c721105562263c092cab10f623cc4487b531161734c4358918d16259ac43c781310d623e3da87b91a7162263dc87b5311234e2c46c68b21056226c44988b8f6a33d2c44c7b51613178c2f38b08b10f4b2c689588592e224744b9893d0f861e6c3c1877b0ce25ae43f358758f7661d467752bd8f361e0495e5883886e42fcc40c3812d9d61fe25882990d7d5b3e3c1877b2d9d1d5e3ab86f087e70fcc86b587d890e15fac3dc70f06761d7ac3ad8750bce1eec577575d8f8623fc4ac45618f361dec476891d0ac25d743f458798e5a18244125877888220cac3ac7b90f76349ac33c97f12fa224c48e9866a84b1f04a1297d498431c8c3928c208cbf03a432f58739a261a446865871b06e61be67b8ae70baa33aac1bd83730db179c2e68aea9c0f1a3c3458e06b0d701d403986b9100161a6354876086db0db4bea58678f825deac32c7410a2549f6045927cb0c71c8430987c9104961862578492b0bf022c0cc585d81ea0d32c2dcf3703aa3ebac13c4d1304d615e2fc87c9238d1ffe3e987feaf5b1f044124091828e1f7c3a280c90886225410997ad30ae09bc134985926da15f42bc809109021e5c18f8937076d61660b88079095e1452c2bc44322b24664aef8487056e4e5abd6c0c90e8a03d4bd658558046009c0d05853a2124d9c53853eb90ee22749f5585180fa02dac27c7b1103561363fa85690f31612e0b48122b09321b408f456b8ad61452093c02100da049ac23c73723914b6615a92d8b08b1c343af476f88621dbabe4c6452f9146ce40a91b2a227204c88956d98e265b62b25c2b92c955b5e40996d68c3707a430d413980be04e2bfcc7c92ff15c1e32297068ce71f1c33957618e1a5d82987c80f261d5cee374973aa3af1eac8eb561586c658523d6c7010f590156023805486ef08ec1bb5843a21e01e494cc0470a29164e0a98592986b1e7c94c4c2980de1afa60fcc29186a11ec60f523ba4763d540e28e9eb08360fc40d97e50ef61b8c417583f8daa1b6c41787890b7160f636a91bcaea71dec8e147d58faa5d4aa0ac4f109ea4f7c264955d2391244e489891912aa4794367c6cf07cd357e6af8aff8bce178c57f4d5f966a17946af46c38d865052c1dc5cf0bca33126efcddf0b9e2cd2c1cc5c30bb62baac1bcd150b9e2bda2b1c0450082158ac1ac5d919a160b6c1698338bce60c62f18ae2b05f176c2eb8ae2b05b33442f28af6b0571c44b3458298a963de2c13c0c921e5511e37a869128ba511cc12c7230a4a1d3ac11cd290d2234da9ccc0fb273146de37c91b6afff1f6cbff582199da17cc675581f99b217cc66d581d88162b42c0dd1092be22ba2c0cc45308dd4c9e862918b264d27a6387873913d1605e06080f6b02b14943a958138e421d3aa28d4510661355ec078d56b023204c323873f22255c6638186fd16095656448821aa60b1cdc98254b382a652ca272c74f2e32139232bc17b2b2909161228656a64f4c9c2db580f8c821bfcc05580d8dc613cac05c80d0e5e0a9c492545d8f3e51726a1c5250a56350abf3c80f2fcd60262d696738e1a12dc25996732391601e3a293128edf49ac863876eb00b184c6ef48cd85561ce419d831a8d9747944c188cd107e14ec302882d0d9616dac01c68f12cd60063858e0eafff12342bf57fd8c1e33eabfdc72d0c1220b293fc5bb0b7a1e0493f57f98e5a183c41657f18e5e5fc2bfbcf711eb2069c0de8f4d27423a2abfac2ab0639) (ReplayFast.packedGroup 6 0x131c289847715ae19bc2c78939127a24acb2190b312ca194c1a983550982130c949958d001d1dde40687769aab08645754bc78ef630c44198c31088e35545e385d911dd41c639a91c8978f30c42228447310e23bc2c5861d0f6a1ee483884f70bfe306405a922d178d41c661887b919ca4974683504f9862410e3bd883292c31a344b348ef92c223ba798d1e323ed372e962988e8eef182c3bb495b8c82372c4a386548eef05fc25f9893119624544ad87770b6d221e0bf84bf2202221c8c590c50b6e1ddc8df4de7a8e233ca32ac7230ca930c60068c3119f1373e38795da9b972034beb4a6f8f7615ccba88a6e9b4b1f0ca364d758b9e541a6abc70d1973132c2754c31801a1ee46188cb92e8a35ea65dc5d91a7932e63dc800d1a7a1e04965800d2e4130c62f18c30996b1e043bd859d027a15e2656c7c5254930c63dc800d1a79300e077830d2ed92ff60fd959a97f317fc6ce4bf397e620a46604bf38f7233425e3cbc72a464bac0688efa978f3fe49aa8f3094e7179c4c8400d8f7200345398781259660b25b8c5e715752cae3c0848c95bf17342f38b2e95af1a34a264a738a220036006896192c232ea006cceb14e6621c00687c130ea1e6c3c0877b0c121814674814719aa15e4bff963b0b0233c423b868d11fe1e42539c00d19d618345bc49958e5e5f1a4b0c781259622be4578cc08cab1a44b61400d801a19543c092cb11df1ee4c3748cf8bc22c8a44cd4fd10f519563c0800d259614463dc9836801b1ee400683f3b05a33da006c511310e61d437e800d07e6064c32a943507fe16aa32ac72d0e5e19521f9d83307e520a62f38ae287e71444c3a879b18ea0fcc477896087e70034c4387c10f361e0c3c0844307e633c4b13827512ba466486590af19d245d466a46558f061e04bc081932712301a228c5db0bae2c2a1c0c58b2f710d5e1ab800e816722cc68a400d8702621c22898750f721a0469a8381310e11443e0800d01664774412872f0caa173c56a87b931062d5232ac72d0f721e0432a98831bee432c6d246558e5e5fc48658c30816725f448e897f127a224c0068381310e11443e098750f721e6c3c187810ef620a405985e511321a341f9929328ca1f94ba183bf04c6152c38083b90caa4f4c120838b082e0fb45fe90d717e5226622880b312fa1ee4c1b84510bca0e04c4387b90ef622ccbef8d2e81670e0405948298f7211442d99836801b0e0400684510f7220a464a889915be32d244cc381001a1ee45b8988708a21f04c3a87810ef6432caf88c9f195a1cb4bcf85850a6e56144be97df197120a61c0800d0f722dc4c3a988708a21a043e087810ef6172c65a90cb193e5e7c4bf897d11264a248eb868918051a06c3397d48cbf1bf43e0865e870311441c086810bce2bc2340d88730ea1bf43e0879b0cbf1a348ee897f12fa224c48e97428ac3121c28943f3a3ba29cc4be40b18e665a7c340826301610e0622898870f8261d400687b9070210ac41485e30bce619c4be9837310e1ee43c0877b07e6320463887332be25e5463b43f395e626444ca982d0e660fca1c0c451310e1f042e6800d30ea1e0c3c0838112e225f48fb882507fe1cb439785612196301c9468c728ac331e4c418c0c87031e0c22898870f821734c3a86fd001a1ee43cd891d0ac2589c1c0876307fe178c2f398370cbe31dcaf88c708cbf0fd437791e915d10e06396872f180e302c8668c0c801b621c3e098750f361e0c00683810dfa47dc8fd943512e225ac393891d215e20a4215843116ca589c5c143818f72621c228800d113223b41ee87c110460e04225865f045611dc9528ad71712341c68a91a9119e1cb46724ad7b10e1f0422887b9113223b441183dd0702112c32f822b08ee4a9448d987527921a248eb88b399a257c4683465f8f72621c228800d1132247448d865f0f8261d4414897b218a22cc346928922122e246688d0724d657c468a4a6f8f021dec2ba48b38f7234ba1c0c7b9310e114400688991236197c3e098750f7622cc5378ad70ac229cc6f395f1209e35d41c0846323ae410c83487e308ea12cc8384ad7b10e1f043dc8a73178e233c6fb4a73923a455cc4398750f061deca3296b9252529bec4387c10f7222cc0068899123a29bc32f882d12f643145c48c19054e0f940bb8af694df621c3e0879b0f06589a459c7b9310e11440068899123a197c3e086cd0e4e1cb499e856112f643141f288b3176e2f1c95e8ba491671c9cc4387c10f721e6c3c181771166589c5aa48b38e5e2b5a44cc65f12fa4cf234ac4d12c0d0f7e25d980e801b00341ef84093039197e2188b8887bf1ee40068be9080e2bda006d88708a261d43dc836b0f3600341ef87c11712289c5158d3508620914a0e9603281e16342c7865e8ac3621c2c285370ac10f7e3dc800d171210c4c4384510f822bdc0bb83de8a934b2c68a43df95ee1e043bf9837305a0704a2490cb183207d4672400d857e621c22887c130ea19043dc877f0dfa173420583df0e92152441485e312fe25f4449891d157660dc571944930362b54344868d0d2a602c0068af08a9310c455d43df88161144c43987511320f7c2188b850a925f5244cc451310e1f04c3a882930ce2bca228d8870f8261d444c845111662264477845092c31bf48fd8c0891df102c573445188a231d2459d1f712d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c36f86e70f2619142b985750a2639847328e6d1ce213ec90a5399829a4e6242ac4f70bfa2eea04cc8550131220e2da855d11055a3e0788320a81f03c40b882269ceb39d4a078e64acf7017c11752158aae335a4f5d21513d555060b19540a7374e6c04c5649910a060297ec04725f90f1e13f83c6a99b533488256438c4606fc0a7821caa8b07fcaa2563f8b220e042ca562783fa08a2b0cc07f01c20262ab4c1572ad1542e188950aac0f05bcb65560381da4442af5c16f2cb1536618894d8ab2b0b8454a55858106029a8f7c0e52b2a0cc28b8c75122e2163a277c6e70dae5214277952b014d1ba6ac2804b0dbe1ba421e91ef2b0b1e54ac255db80e6089aaebc0ed06415716b9396bd159d5076a0e8d36ab3705bc89b558d8bc2176c6eb5585a2f258caab8c37f252138fe73a8e5b0c9e38fa8bcc18b031e45e2a7ed52b2209526657c94718b92345a9c1d38328db1b5ca4c49d194862742a33c29304ed0c7618e844aa8cb0bac212544d82c6089a97dc4b725f5369e38f87231b4d39162ea8d169c1b38fc72282c51c194e0e37387930b724e0aa21c07100de1ae2a0ecc1b064e2faaa07c74d1c894c9e345967aa4af36dc6c286031b854946322864b05ae0a5412e521181da089a47fc7c30f3e1a3447f8670a36b12dc35c51a1ae3e2692637cc6f1ba1370639c92568577469499392a52e76494421c91b505221f7c1b092111b8209cc15d925f07b6003486c519ba3363eec0d98ea2a33706a40df8e948af73dcc7b482fd1db9122e2458f59037e3a2a245c1bb0af50aee95287df06c210e490891b524a2051c0b982bb031e062c2454dc1a64e494421c91b50522098c3ef83612336051cbcd8dc108320f6ca5d8173234205cc2bb84772886342c67c98210abe33c29c5c4bd097e32fa9c1cd1715f2175469e505d88ee157a6e0c3610872466cc384b2381ea5a52339c58f0d2241744b8455fa3ba45ec33942bb887246d40b58173254a494414887df06c248440a383fd0abe5d0415d848a919f233c6e38b230bb637022bdc1c51d45122e3ef8273091615ea8d0d1a10a7d4c9e9528439236a0d8491492510522466c99393679a162b9ca4e8cec9a1760e457685cf1a154d66606832717b9403681c900d058a3b2a2afd6330abe09da1fbd73107ed4d4e015827309214cb636a95c4a64f051c3ef95c30b36255c3c087f92876443a987c6d530194b6e21490be9343268420689eca57b1c5434e95c8a54b10e41b0919b1422281e503928d8b9e2642935c3810fd1485e35886b300f147ee5e9809715b9478e3bd878121a9473679785032121472684f909309fa3cda8dfc7d10b61456e39b804d008e131c28b50b39d963f540d58f7e9b531cb4bd64d8b895e144a2c6c73f04ea16349874ba1ac2643c4b0c49c58d425c4a4b6c03b13890fae6d48c81216634dc1f5896d2d190fae1f5896d8326362a1f5c96d2dde0facb8d8ba0a16742cc5ad8dd12be24d728abd7b91b8944063d89460a167440430a90b2a2ab1c5412795eaa2035e345c250d5809201342bf50b3a19a33826c5cd030c262e125d0cd8b0c26183c5d04d8b976a18546c550898e36474a827c4730ae65a94821ca950a2938063ef8deb86c61e626d4d799190130c63818d5297e745e4409800d0f32150ca33802c83eb10cc0fa4bc78aae156c7d74b2b940e282c03c4ad7815202b4387808694df138427f939c944f054c4414977809a55c232bc3510cad257e20392da92731024152842f12571cbc30b46cb8f921b2a477c3b5040e0ee2416c1cf1e3d0fa6302853b0d964c9c1f4897b0d9a20b2459c53b2d1d21063e48613105920a619283188a231f2c28847bb801a204c37384d72e591ee640997370b7d1ed625d980f12fd1d9629b87c90ef11cae32096488e53111cbb5468390820f9a335c8930f59185e4bb86170ed64e2a30bd1690eca25da2c7c6f7102d1636343868308b257ca2b1c29904b9157e1b382b907f9152604380a68a231ca48aa4461825252a49ac444590265b721abc3811c02160c6f54355841e022c109432b801a00ec01c8390846b486490b417d801a5d62080c68730fe1a0a059c28d2c7d003647780b30b9a621cc3a87b906aa00343488d34801b0d54059988711de00341958c3130ea1ee43cd836b0a6e16143e287e512ba23e42b189651126257c8c5864110164e0c5138b891a6a181c37a944f239a157c3298461020211dc11a817d2d2216dc67284b930c905f60be817f06ad0d56ba98c30816702cc1aa8c310ef64514c44988711de00342c287c5186261d43dc877b17e65f8c2f191c31b510d5628888ee816723bc1aa85e30f0202cc9658bf281670d5405988ee86ab30c4ba99875310e23bc3dc87811a6a5b042a48bf286a71ca4ac2432b9862111c821400f8d221a34695400d801a23bc2f185cd001e02ce2f38aea801f23bc3c092cb10510036618904f088a111c21d988711de61d432087b9001a28b46428a291a0e2e2460c8d2f28822cac69a8ce50dea5b043bb80b2801b61d4c43868d0f8619ac618904f088a111c21d88ef178e00343dd87b50f720dac3cd8781190a28ac6838a2717123064a20872b0d6a34d437a800f1a2a4b2c53788b308c65b04bf1967d211216342c7832906565bcc30b400f8e560a9c4068a2714561a343e186410b9633443bb8ce50e82) (ReplayFast.packedGroup 6 0x109c8a584910c8e4f243f5853e8f571a6c20089b500f2291c3078a608d3710044da8079129e29d229fd72d2a5d10061a78443136a01e400b894f0802051c29f87ab084e262c2d887eb0922452c34d8a5f153e17c454b469b8d362a242fe8a4e9317005c2218147114a109c2cd898b23320d641ed498b802e253c13a84912296262c52285cb152d262e00b82750922452c4c58609147a17944ce498bae6e28da47fd2a5034122963ef83b707661e5c13a84910afd1eae4da8079069e1004952952b0026032444a90cd034114fe1a7967908020d3c0a38443136a01e400b803b007a14fc38996690cca1e0cb1d95c7233114fe009952b136a01e41a7840121fe109c2c087df028e110c00b894f0a7e57c42cd86bf279212442bf91590f2e098c8ae83bf0f5622945548ab114be2ad4557872311fd22963048a5514ae1ab452d47ab95162a5c5478a8d15221eac345975c8a7f109c0a38443002e16c43f58491229614fa3f5d3c904ea1fdc1d9453fa54a051c221853e8d3717cc3048a528a7f06845ab820e884f1f7c0a385790a7e1e5cb734401869e26d403c8037007a253c21387eb08021a6cbb089a9114a355c54b48a5806e00f4bb0860f1aae293a34dca450c0a183c51e96eb146d10064da8079069e109c34d87eb0886005c4a788a5148a28fc302860f147a28dcc1380c909264f2413a86890d7e577c18c893b05420aac15a832513c2272420089f4914b26d403c834f084e1a6c3f58017129e2294afa848f13521ae44c589971336183c52b868b14b1266e558868b155d265e01c803d132e297c557847b1efa154483d4997806e00f43078a4f0996265c27987170bce29724c5caab0c1e2952452d679069d1fae4a787eb147510063d6840111491faeb3c8037007a26a453b84cb133613cc38b85e715051a6e213834f088626d403c803b007a253cb8f869b150e28ec54187132cd2199428d87b30d12279c54087eb14fa1af43938a43310a43244e647eb8e2659a43d9803b007a146c22183db2d9d1a6e4da8079084e0d3c22180170fd6181430789a5279209d4afa869b2bbe03244c549a5807600f44d389a50f6619a436d8713235e28da4d2c03b007a1af44d286650e2628da4d3c7092cd21e044d28a4f259628da3f5c037007600f44a78a450e2659a433287810f662ad43f586bd2ec226a49658a968fd71e0c221822b2d9e4cdc23b93c4884f0d3c4da80792a56004c3f589a72dd6109a4c5c31905560d32213d71f084e178c5414427802e123cafa84db0072253c4d88a5f155e11ec2138ab1131614847bd854f2342423c49d85ac884f5c7c55b8017007a290c4e88709108e5facb3485ad156a27bc3c18585081e5e0421390569363183c50049a9935218143018a5e935326c454349a793665c7c4a789a7156e173454b49a7ae3e18142f18a92934b032400b803b007a124c8d78e6f0db659a433287b30d791fae1a78443136a01e400b894f0fd6124c4d289a9134e1d1406495b9063e0c944d9860515162a347378727264e2a3a4d9c5cb14ed269e4d4894f136a01e41a787eb134a269c53b89b18c12292a4d4c94f136a01e41a787eb134a202400b8493304e269c5258a7b14fa12ec23186ff1352290c4e689b12db624b494490bd150224ec4f349b185420a94b8d89f8935329f453d8a4b007a1ae453f85213119269e4a789b500f20d3c3f589a5006e00f43078a5714aa118c4d38a590d721a2c84184e11d89269e3078a5508c6295c00b8493007a290c4e589a70aae26a42d68a5b0d761a3484349a9807600f449d89e30486402a4d3c463007a41f24d2c017092600dc01e8a87155e2aa423185cb152e609c52f847b1d82262c4e880971349262e52f803d1562148483b47eb8886005c39f822b04ea57d4c4a91ae869f26d403c894f002628d4b9089c31012262c3a284d1136e5c24866814913721f2429b9727136226cc4de89a927920d3c34489a723ae0d6449d832b112626fc1df89650b0a1faa4d4c0170926144a1a7c6412e121f749e482750d12475c496884b069e0d441de8437135126ceb8f85e31381262e4d989b70c1e26e4af889b10bca262ab90ca35136a01e44a78b2b2e425d0caf89731146e18545225743ae8618543088a86ae87297c3098a4aae635cc430a97378bca265ab98c94f0bca2692b96c7df001a0d642225721946a43344da80792e425c4ab93c037007a13d2b90c61314195c7e3db982aadab00341ac96d4ae27253c51857098f421ebc4df893b134d28d64da8079129e2844518860d135926d64a789b51469294602580490f2e1e241de49bb8096011c37786e3064526d694c89b51406183c50749b5809a012c02487df0afe1e5c29e83bd088626d4306861514a126d64da860913754a6602692989123224410f5633895a60621b4c18b06d258caa55c02f007e52aab79cc1b2dbb10c46005529a6be0034a9456cb901e205421156c3af722c92b5ec549308941e6b5e908109fa41e2b5ec50309fe41da6e3c5b91ac936e637387930b72233e4678dc71b714bf616e84288c9300dc325864925f95ae637386d709e55ade45e83c4aa17013c029950b0261113e227847cad3f5c24097550b90f2238c23e521581de542a736c1a52a99398614f91869bbf2c84593847b161d2246448833095bf2b7c6ef4e5b81fe52ca2bace5b2276)) (q (ReplayFast.packedGroup 6 0x26a401b8f3107c100de00889f1002a00f401b92e1142900de00a803b007a00dc28d8a14806f271c01b8015127626a420489c9135200540068a1514421c243ce8a1b102e1c94193832b12e500de4d48015007600f4379851b069d00460358a31002a004c00680390076437420b890b06b6019400887d908760d2c4ea8991140e2844a829689019e28044d68037016a0bda01bc01500ca019c006803900764374113834b0026105c485803705e90d2e21d80150fb2003401c803b21ba105c00989d5138e0c9c4188a1a85ef00e401b8e7b036e3b5a17ace97038a3d3a034c93b002b13cc514801513fa01a44e3801313aa277c17a8689139e27d44ba8a1485eb26e450d89c9002a277c2798725145227f43d486f700d2271c207832722e101a6009806500d226e41a584f3139627b200ac9ef140227244fa89a90a421be44ef8039007600f440387a9002a205c17a84e320120dcc7ba42f5807200dc01d8e8506e63a9a00ac5210df21cc425d806513de269c0088013019e277c00a806912e625ac47889230ea61d3c34482f70a0e385423b97a70faa0bd413b8f0685ef148437c803900760bf417b82fb2f4e390c72a8e1d1c7a0e741b88e4893f30c9caff49ef93de269a4fac9b9143527be4dc8a1b135251a44ef801313aa1bdc21595e9087627c24f6c4232d4d26e62798a29218213cc4dc89fc93c314dc4c549dda0563ad4164900293a31b54417495b8dea256a4e1c361077926ce3d889b194d2107a4d3c06b1461268683c8f251e4e13ec7914995801a50ca333c73728b10af621782a721bd01ae4e482bd13c2199cb8f8a151436004c03280690696019c01c803d00d651ac59589fd08c63de481a8327138e27444d389de8ccf28843e0866712fe248c009806500d20af41a589e12e3e2724397803b1436285437a86910ea20c9c4e389d12d4e45fc4ef89f107fe228a333c9c90e5e26545d989ad085610bc4f892a5141a29c49948a10884f06ac7e3432b924600ec01e96690cce1bccb1242cd89c240ca161c00d21b90af62138a29059a270c0338039006e00ec03482bd07fe0b0c16396d513ce3a044ef83db06de3a9215ec9c32e3e2854380870b101e0b3419289c905460afc3978013006e004400a803b1c1a26844ef96d508320af44f8842f104e4e444ae84b912760d643788a2106561ccc1df929314312686b8f8a151366270a166c9c3059a0ffc4d0971f2daa279c4d882bf0026019c01c803b00d2242c50a83db048640041b78f5a93630b341ff89b093430b341ff842713425b544f649a1884e0b344e1836b13410b3621382cd1451228e1a8938c859b0b344e1971f057e004c01d890b13be28541219002859b27244e182a30e5e00344f096d5083226444f8842f104e228c166927113f9270e21389dd14521c2c4f789c3138d27be4e489dd13de5b544ef8a2106a21f049c68403132127be4ee84271452279e38589e38f6220724eec42713ba28a24f0c427145127764ee89c70fd6106c1ff89f113be27241a8938d0f8228824eec41d138d2746009806500d210741a596a6939f00ec01e96f4939b101449549cb8026019401b803b00d21c6c157834b05d5272600989d4925710bc49549c5855e45da4e1d4d7055e27c24e0c7c90bf21d8a4dfc733138924ae153892a8c2f102430b442794e6109a4dec42f264126e63868a4c936f051c1d9465f92fe248cc0940138cbe24ec00949a58e421d423f5c70b309d004e213865f2e26019c032803b007a01a403589df0f5e1fac4e389a5142a5c7c42387b30cce19a434e8a2914361bcc50c840f0e421f1c0098762934b26cc4e347eb93be197c3f58a15134a5c9c4fe47eb807600f43f549a5884e00e401e8463132204647bc46658fa64f2411582750fee0ee49c3844327f1197e21386652e2626a4510879d00ce019401b803d00d201ac00989a50cbe25ac85797d51b5226dc34493c9155a295cbb085e3148126deb8989a914421f044d28971123a25cc44986650f3a26dcbbc96e08ccb5c4c033806500d201ac00989a512d642bc8ee89a512d642bc4dc86652e7e2862332ca212e2601a4033806500d6004c4d2896b215e5f5433286891b5225c448e8a6b1546295488491a914f526964d489b70e0a28843ce881707fe42fcb6a89a4937301a4033806500d6004cb898a212faa286a332c03b007a4f245568aa30e1219924dbc9c71486286c155971313522884033806500d201ac39086f71372535c1ff89b69373109c4d4871b0bc627f24dbc013286926d639086f70ec526a651484f39352019c032806900d62cac4fe84f3251a28424d9c24300ce019401c803b00d201ac595899102323d7a279c717006e00f427949b1adaa277a279c4cb09e526a603589a900ce01a40328b2a935317944c849a7823226424d2d0c9102e10244ee499d80824a0a4cdc2b5267e0d848d482750fba577c73349978bfa36a24c5c641241923fe0f481e11f21229677d81e51dbd1fae3d992de8f571c6c175469b819256e4aef453f88f64532213c06700ca01a40358b2a88030d64195434f8dfa1c144e7401780fa035c9cd98508027253c4da8079080229d400b8401069e26d403c80132dd629943028a6080270d3c00b80c9136a01e4a958013112a433447f4017880226d403c869b278626d403c8017069e110c3d58147114a) (q (ReplayFast.packedGroup 6 0x1cfc15a843704ea4cfc13d91db01160c8a5f6ce8b09be3dfa529c299053e0e42377d1af08861bbc53d826f2bbd030e06183392fe9262e1a8898a856f09d415b4a1b8e4e1c8461949d7855a56724e9c45708e1194614d829705cd054e0a98595245601aa246c7c10be62092200c64308f61b4a160c53d09190a0e34886f50f3e19044eb89d314361c8c5298c1b10121f042008c0d097e61e4304897f048a50944498923124a057c32886533026269425182830582149c70c44019812294c60d8a1b2d823014af88c0b0b0a1002529d84117da303250dcc0714364f7460d4a1b980e40046068f910d2230245298c0b1436172c6024a1b8f821934b378edf08be15cc50d85150b0218dc0ff8576a0031f048668c091816161450d97e308be59bc6024f91981e3e445f68c0d18125f042eb8c049f23303ca0d8c1897db579c6044bcf81fe07840c04b63979e2fb405a8b629efb33341938c0493930ad499f8437137627227bdc6450f661e627bcc7c71a013dd648a89191eb7479451b4f4f8e2a5722798c3590719001613e93eb10be02dc00280072d3d3c9e06b96fd148d0ade39e9377091203242218323056e0acc61a802d02825b9a792c42f26913c8e3d987fa9e0f05ec4af4efb8836611c934829d240e0d1276fd66f0ae626b276bc28d2e013b1640787330e161bc2760c7dd0e7a5c348c88273091a2a3426992c8891b1f7439e970d09193abe193966c9d4f1f343fe4ea58d52261a742c085033120d622088349cdb1c64c274e558e1e493c70089329c934f4c1c84e438446089403c4e3d92ce45ec8ba4e1d8e4e11ec30790aa9c2b1c6c40984cb26d22ad2374c1e302a22964a789116802300443744e0d802245e2700c011242d2fce0088bf28f7700443dd4977802225da5d0c01117411236008848c9bb30044c2c4dbf8022610a62ec011260911a60088468986b00449cb4c21802243c25d8c0112c2d2d5e008930c968b00448d84b2b80225cea55bc0112c712ad600896c6956300448dc4aaf80225a82556c0112b5d2aae00895aa833f00440cf4aa9802251ea551c01128fd2a7e00891ce9537004454d4a9780223762549c01121cd2a460089302951f00449b64a8d8022497a545c01124c12a260089180950f004492543d580220f52541c01124392a06008922e94ff00449014937802224da53ec011215929ee008919494ef00448c44a75802246124b7c01112dd29ce008911894e30044887402d802200b203cc01100f129ae40a881303390b3653584e3059929ae75884dd1d5d299617682b1055e0662530cebd058a401226cc3ed0845024e04984d8812300440484a5f84464912415c82b0b1d1d0e3a1873b04ed2976a74881c94b748cc0f681db1f2529660a8812e94af1f44c264839806620e251ac725146900ee253803a94ab037cb21458d8fba16321f4c7c907d1221e21688868cab1bd432a42358c3a08d2529c72130a502ce00680b2949f1e3c20743738a420dca4fac81525b126a621996dc90ab208c42a464b8c963802228c5d908a1266e0a689f4893703f44d4444f8936113a13dc437133508ce13d8232949b1f34c3b4a4b8e423082523c0d730a129161b29740948700349734a41801a4b521c6c00d07190e4e0068392871f00341c747bd801a1ef251fc1fb290528f600693b28efb1df43bf87810ef60de251dc00d186920e61a88838946f2034b514a358df650fa518c70d282922a63cf88a894531f74b144679a65e19e2510c00d284d286e3cf944e9433202cb874a158f924b0a508c79f284528364099608940f204cb064385806a0e12500c04b29c927f600884b7053a480a44ed5170c52482444e49f581f6046a4f8c00d0cb527be0f7814d01f6157423e94c08077189401d49ed93da3fbc7fe81f31df927b64f6907303b63cda4f6c1df03ba3c824efc9df171617fc67349df8c0217f45bb490b9216104c2088bd093ab433cb7649cfaf7233b2335c66b12fd272e38b911c939300440cb86e309a25d3228bc6d50db6145a4e3c04d009214f4ad949b9a59651f426595f1256a47b4257912109ea18dc38d9592935b49ec28a95d527bd26a60d694e2872300341c849a7a3e658fa4c8c011272e4662163c2c7036258624bac4f710aa2eec2f88bc0928756245a2493b8aba4892485d36115b111f643088e30172002423e4257824a00a4037807704ae56f4b68489d83ba087242dc02f01ae20ea1e9c3d3270d20c6038806f0d79200e3e2872308f61a3c337885b0a091dc600887890ff256a414f92cc8ceb03243a2843d253519ce3e087c71be9151e3ce87a71b7d146e3ce87a918b9141e3078615176113ce06f8e6c881f05b4a9444018c1e09121f0c723124623c429092be86e712ec3918504869f022c4014135a9e204d2165c6fb05460c9c165434b9ee206dc75e432b804a00a40d042f78e360ac405182ea85eb0214b4093a080d7054c0984069802201e40cf829d0ff5019e15d971b0a8d019638486a92b9100f6247957f092619d428c403b82b215640f7963f2456251201cc4592ab500de1db89430771005614184ff05f602ec42f889d0465004e976926f2d21004600a840100d628c40348a2100261dc43e18011143210ac8f34013877e01a400a96d507fe28844d480370f4a26e43398a1a80230054b6a83ff002227c400989d5054e) (ReplayFast.packedGroup 6 0x12974c2072a114ade25997512d5e4b1cae48f7b2d565c1c95b52e7a2764b7a7a5c4f5004a1334acc4095899a025275dcb950baa2e42750d2590b7d3a4e75d8ea09d133a247a581b71d254b7e36b86e709d541ee1c7907b07154b661f68424859b4d641668b00a5ab2b441938ad4a59b0d641c752c3855a2e8295fc2ad12dd4a96556838e973f4f1c28c4b939726331cc1a8cc097272e4c68e85e319d92e4e2eb85dd19ed2e365c68b930a422e7a6c4c94f1b1122d625988b4a51301dc944529b80e201b42d6528d896e1af4944c0730b591d0e11b874285a30b7c1684f6f96da102c5c44ebbad0a3aec0db8f6e9d13068c0d28e88a17b0a747944fe9880610446424d9f81460294ac343cb82b60f2a091c12307ee108a6b4c295276a0e549c34d439a86367c6a185211ad13d5eac380a89e7b1b6c9774e9b8daa5e8a73fcf3d1d36071c0e48e7e9e7b07041a54e9b9d3607147a94ea19fd23d5c0e18ea09ad71a443478d6a969b1d245a64f3b9e7a3cea5a1c749168642f42928afa9f733d5c75081ab1f712d36a568b4c85c712bc24a42d385a60b8a2d7d3412b9a16ba941c71b09e148261ac8390a0db406c4334fcd8dea1e7ca0f945c98230a0c6084da78e42369a7cdc43b26893e6636d970a9f1f1bdc37a8d269e3b3f3483681e91e393d4691e8ce49c0f381cb458e049e0b1ea42c7494182b6250274ec045008600fc7824e8385ae0d1a017c031006a00bc74140df81be3a7279dcf8f1e7605447a84b93971a2e4a692d209297234927cacf99029e056c7ca874d1f35037e07280de9d3b037c07480e11d393a060188033005e3a0284ec62f0c464272930c515095e4982937c08b0a3149ae292852b197d3e660a7815b1f31482634894b081d703ac041920921dd1126075808321de033c22495d8a4c31d0428c8515099e124a919c0e524653be677c92329e7b055479e5133829e5e9410d4ef981d23be244bc07d03aa44cc44b888d064e4bda42dc85b23fe02ea92fc04b051e01e2925cfe11e2607547cb51799fc207347cb4a5b94b63c847f781d51f4d43cea6f8fae9f1f055c0aa814d1f1d3ca6023917885933ca478d8f3905923c0a7efc94f27964f748f34f0f8952127484a488383ca220a758c0d701c63c3a74bc29505360e2a06fce9701be039c7584e979d2e038c7ef4ef394f643ca73dce7b1de6035c74b4b8d8a5614945c645eb8b6a17aa83cc7d320f1491679781d51f593cf60ad814f1e7923462ae88d0a4674e049bd8f0ea1d30a5414d83909cf7037c06c8e7a8d3b0ee4892869d21d148be3179038a2e31bdc3ce9170a4571b6437584f09efb3df45ea521d82a23d0290cc73f2e19485e7ea8ff7039a3eb2906c52119b53be606d8ef8a26b013425680789cf3036c0708e78826703ec099412182aa44d40905209a99e033a903cfb103aa3ce279fc1dd03aa3cfa607c2fd28a52f7e5ef8327181d1ba607f86e8a4071c5486dc7b321b5409e0208031107621cc2d485551289406e43994e0a03325140d68875273222042028182a02b1e3c3c2816302e215e25fcc5f517f1219626e93d8889f13f4a898865089d404680a9011051209f480c5011a02a40441409026a02b09fc1458287202922f680d827d205122ee100946e912f086c90480b680170a14a1588bb117a21cc44b800b025d22660a6889929c1001617d80049f131fec1dc9443046e19a2773c1a503463a2a771c1cd03a63b8a47fcadd157605fc57548a59dce23fc4524ee79dce3e240f78fb6a3e743dc91a51e784064d524f7c49d09f627ba8edc55109c6071457e51d78f9a1ec48ed4ec7a3ae138426e8ec6a3b7274440d51d7a10a138c7654f2da39213fc27d8f2ca39f08fc5464fab850a0a1c8014ea98aa23eaa4eec9dd14c33aa45304427884e3ad28dccae30b8a2baa48bc2a7122d141625c8504a363072475151a9835e3d628d0d5a52195004600889f4a32b003432387dd276d464653a916ca313106c8b951858556191438a86f08c2f0a9430b437b801a0dea49cc7051271396e0a880fb06de047a000c4dd0942038c29688f711ea236c42880012a49054e07f84a71cb60e040a94843851600c40ab93ce8cef2dec5c5860516f919760188842859f08dc33b804b096a197489282cf14ea54828c0c0fb294545fea01946ea2f705c42d4514d900e4bca47fc1cf11fd210697490c71081439e9af90e6a1f31f2430990f8920311ec4a9890122992dceae28b729b7f58846df517981de01e21aac3550341456632e94369d0f456474381af1d2145660d981c51e914466024804b07654026121846320110a4e025829300f1443e10c88c6a1ff1f3c3fe50f1ac66144a873d6f12522499c3e7986a90ab187442a50df8f62207a86ec2a7297d4326a83860d0c2a2c4a860c6050c122c4285ec52b0a3e2c625a1cb431606148458a42c98592193c5f050ad9f8e3f54855c74d1fb53fce06483b094f31f4453c4df19fe63a8caa18efc94f35dc43fc49eb94f218042fe85f9173508d690c823490ab21542f98601173908d64f582351be1228e20188a2a11f1804c45507da79a4494819507b86ba097283cc00d07a21fea83bcfaf073e412a1f2c2a7085e0f92819c35907a20e42800c1b91d453e463d0926a9c331e7c48d891d0ca61f9c12083bf0719245e39289168ecb1ebc1a887649867)))) (q (q (ReplayFast.packedGroup 6 0x131c28b84ea9ae749ac90644d389a6562a6b6c2551e9d2b26a09875292d3008c11e89688b5f3bbc17d8fbe889311247dd8f9303ca3ff2224d453039a074c7d7423ba7ba08ea166cd731ad908ee2d785a70c7608ec16680f502da4722166c5af0b4e0b3431d4385a7c25dba166c5af047605b43a492c5251a2b249d790ad059a51f426d85ad09664a6c94482e3104604aca6693f32cea0034bb493012d26009c9f5844927a63cb41c28d830bce4252564c2cd0b5e08ec0b685ad096613d2166c5af253608ec0b694c705992746a5293f2859b16bc11d8749258a4a349c682cd221a53dc85681a527da05848bc8ac8859b16bc11d816d0b5a12cc3a492c5251a39d494d82cc91a3207c410877b13a10b36af1816d1022499c207800d0f1216ec6b2881b044e4f8416643859e5a0e1477390911f5a427c46890849dcf3b9c853861b1e713b9e5a6874d036a40aa1c2c45706fe0e1c692924b07093b8e7638dcb9e5a2bea166d2c50e924a8c38c86b5271a42b40d982cd169a16d46e548a5a71a06cc85645afa4ee08ec36f87cd1022103a0e7d10d215a3b8c452874d039d08ee4a791cd04761d24773863b0b5d08ee11d8ee71e6a059c3ec882f2bca59d2773cf3525fe49dc97486d50dc6613c2de987084774e3c7738f352682072c11d8167220d4d069a0938f9e6a4bfc93b92e9287d463e25b918ea70f07740ec8ee49e6b3cd48e68ee6a68347349f692c50e9218ec9c78abb261f44340dd937a9e6b49dc36f86e322a608ec3e680eb239a4fb4408930f1e6a5e64a0a530f83aa4ade8d48abaa39b08ec078817123934fb41134f2d9e5a47348e452798f060ee2930c42508460b841c850dba1b650ac7ac50db8376509a6c1d0951b06173c6cd5095961e2c742e68b129f1303740748f129e6b18ec87b4eb1a6f606bc8564e9d804a11c25b1cf931ffa07bc77e48dd9e2640f40f9903084771d2411d88dd27ba4fb45b1823b25364e1a5b1ceb101be08ec962874924c20b8c5b181672bca4f2c1cf802f075a3a742d3928d0b5a1874886937b036e404424c815524452d8e962823b0e924a3496292611d624fb411d81b716c62b22773c63b0b4d3ac69f6823b02e23a0e94d82269cf7038407190389cb30384758434b86963faa0dbc1b7221926c672c8ee7212a3d3222bc9b1084508ee11d92850f9a49dc36f823b102239ec98783d120660dee1bd84571be139ee11d92790e9239ec74190329cf71f3493b823b1cf65e643a492c50daa1b942d18f23309e1092791c00d05d60df412982590d721fea73dd2770daa39e6c278b929be3386c9d38f22971f0824945423ba4ee4f7c11d4a659cf239ea334cff71be23ff211dd2ff289e08ec93c874914ca19a40b8965894cb07f4334d5cd268218ec2d442c98bd2179c5c7423ba4ee1b54c27823b289e4bfc26c8e7f305a2b9a11dc2c90f9a513c93b86df10221fc49de91d725fe4ba436a92c50fe21fdc0b881fd0e92089c26c8a651596510cb5794890cd208ec7c442c9a2a64e34a278bfd23ae05c497f81fd24ee1b9436a92790f9a204411384d900de0bb495b90db04c20b220e7c1d3039e3cd2a2cc52115c9514e7c681d91fb1513e93b943f8daa613c37185bd1ac950de203840b17d13c6678c8feaa8673be4886937b16c654dc9d953eb929e09da0dbd38d036e4dea925cfab2099481e75184e11fed006e00d87f70fea4faa5b1d10d240e492c3a68b62a85707047b85427838e3faa922c3ef2489508e576941f998e179467644519d8e122c57e84511605506e0db8eb4a82b3a14a0a87b3277950560428f572d56386a9f5d3bd157a39d29ecc08507de0662922c37508412d8e9228ff685933b1c4ee8b6305913ece0e38f45035e3eca9e2c74d210946a69e291a903523d329e7c4f50e2e4a8c27884c908e14cde38d82d50de14c360a681571f394b7686b84f52e8e150c25992dca5df1d2497741a3a21a42b498681a3266d4f1e38d984f119d39e60728e78a78b06ec8d4d1a91f7506b60d581ad1d794f0e38d82eca12b06dc74a4385a09a40fc8509095211a3ec40a880e907094ed60a7815b1f394ece7d88f970e9a3eb2919c74d20e93be69198ef8a04740e481190471f5a3cbc002c0db00094e6e7bf81af1fa948369068cc686f31fec8988378a72f01840344ebb9d7617a475d85d3177d450e1889142958f44340d490ac957b03cc03445dd959a2af42ee8ac6a42f0094c305179a21a42b40e6921722f21d347d852afa55e3eec7c981e31fdd13ce9c68ec709e54e3675a8ed10e9a3b2a957d2af1fa2075c7c652af83a24aba9c3c94f01a14e063c58114a6f74dec7b448dda5364a2446e537b9f0e1d347bf53778aa2137457e536d9ed2154481a53699d8e2b8a9b0c2dd2ced3b8e88690ad039e3cba452d0ad039e3c4a0eac8a51dc63bc40ea8f8ca693253c49748979d963eb444b8f2e9dc7073c77153458e922f7c9ac85c51ef903be0778068a64f1d2421484252e0e29041ad8647264d4cde7b4874d1f0d45e68bc8fc6a64f39d452986b8a61b42b488681a31efd4c161fc8424a21b44347f0530384b240ca7a2c1bb038206a47a252f78bb22b9a91bd5ed246e49be0cd8a7b24dd4bce33d83b8a5df2f7c93285c726b119e627a8059098e12cc33c84530a252b2eb09918295932b245618ac1157e5644565400582a2) (ReplayFast.packedGroup 6 0x3061cb8a570419005e5ef80c1101e51b400b80f7081e1f44a914017a546030400b81cb0e9213cc3eb92c5228a46f407586d5309e548c49a9235215a4dec8868ef9070a03f409e85b1034612cc846909d29dd13ce2799523246a005c0c291a91f7d13ce06093d1018251aca9a8017030a2994210d1a9168617c484f41a383462d3210dc41d152903de0b6935f083a533206fc0df221a42b42798851111a3e5410d40c181ee005c0c28d61018251b440787df081d03de060816d09ea12cc99785b101ee1f440b6935f024a04247d640f7901e05b42d887d1081e44ecb5c40c1802e061407b8679018210840b885b129d612cc452932b1ac24a8c52a4421919e4a8c72c8896818303dc21080c1002e06142d0822f0159108607b8679002e061428a8a65095e05c42d8869d1ac103de00b85230e924a8c72c84f5175a03dc00b85a1084203b41174421b09e1c6472c84f5030a02b405f842081ef03dc5efc0170a4525063d986af0ff5148e0c288ce81ef1d249518e5909ea2eb400b818501ee613c8eb87191cb213d44a0817109ea072c1008ef50be2148a07bce5909ea4a8c3a480f7015a2eb649a8b959b064302056c48b01592996532820c92a314542b6821485272f7c9ac85250b86335200bc01703f60a4ca7b8a9505ca54d4af88749119e4a8cc278935261e3efa149c01703f60a4ca7b95f123d21eee36d88b508a24a8cc278896852753dc00b81fb0116011c3dd80c1119e203c95186792ea2225c2cf85a10fa2613c3d8920100f20a4c36b93bd053225440d047bb802e07ec10488cf2546396427a88970b3e16843e8984f24021b5436e87190f76108244bc4f50e9224d4763910d26f63b2486086230aa2353a3ddd6e307930a4c18d40bd85fa02f20a1c3ed24c1005ea7b80172ed646f4bc983ed0daa1b8c0a193c1010a0cac93092a3309e386ca918f568287005c8de976b040e07f4bc994f70e92050c9ef8d612546396449a88968287005c8de86e50daa5dac3eb92c50e92167cc2784d91e464b6200bc0170a7a47a4bc695f12c261b6c1e493a12992050ca9143c9802e4334af891e9116a1b6c29e94f70cd21eec40d83c90ef607e40b894c30afd1eeea91923508a119a68f486db2c265e3429e89c702871f44c2787bb0845005ea7b8749002e548c33488cf2546409c49a8029028648d470d889783964dec7488551218119a600b95230cd2225c0b885b100c601dc6ec4a658ada145244bd4f7112d29566c18b4d2119225e2458fbe8cd31d2400b88cf254624d4a7b8e5909ea3d246c185f1168642021e4ce5929ee072c1e4856d14a90f265328e5909ea53dc0e5855509160f243348b43112d02f606d80bd15fb48841984951902a063c1f883ef1c1a473ca054017802e233c34ed32d309d005e3e8801703f225442b68afd27821a744674afda9ee072c57e8e5914ab122c3348ec714a92bf62458f2d15fa295426d8d6094ab3cb45ca862319b5005e2cf94f7002e07f49e888cf309e4f3c38c8941876210869a29039175a2d0a00bc7d129ee084c1f680172782021493081a102261a7200bc0f70fa216842cf94f70396005c90093cf052635cc81140179ac2084c1f68ef90fa21f840e5855509b613d44a087fb08420afc00b49418fa21e04858857e8d3b203c900984f0dae502a1e4d03d1f2e3ad47b48fe12302380c52a40179e76122c00b869d065225047ac8f93079225124a0d13312823e7234ecf9722663f8200bcf3b09161a747938efd002e3a8a793c21b23de222c14391ff1d6e291c78b469d89163c4c75a8fe122de3c9a210c4210d3a084a903cf9727323da234ec44306b21a74819516fa2de40f28e6c11122b9159e28a86df0acd3bd6a118e998b92177c2ed8d4c8dbf1b9c36f8518968f205498443c990f6230c1e48e99168e3bd28b7d4990bfa607a5a3c87510f22144430809d064e291a2f8cb470be22c7c2f98b128be317c42fe8b40968f2d1c58a86091671430684693c5206942565769091b05e2b9a844d405047a55fa5e7c081179d421607290848cf35a949ef86d90cf12bf69038afca10b0a1c4a04897a76a225a57ecefd273a3a8a056c8cf2546613c38b87192ea202b47638afd1606170c5805027810a37bc20d81a09f7f342c5734fb79ffa06fc7674e91a21a4deca1981bb0c5e3a427d9d6ef24b216f27d6c387081e290436c86ed28c93d4e99b91049e9f131cac34ec9a13e4f5481e4bad9d6a07147b44b959e6e4e7476742c985922e542f28bac9d233dfca6f8fac9cb34a8c25993cf2ea1148e7648e911f0a3b3c8258faf207a427c2578523261a396414390269b074dec8ed938c9aff42546c185e70baa35fa7a4d37b038a4e327a2cf85038a3b3a764cf2d1d233ebc7678fd91e6e502484f49499292194a6eec443076135ae6b590c11626183c5974d6b966e2d043018b1e859b35ac1664d8dac9e377430486051b1937766cc860f1bb938de8b5916f134938be7178e911c6e5002761d53521122a52271c4e31d86137476444e389c2138c8404f438daa1b7418d4e9f8dee50d2748ce9f035206fc7484e9f9f6e06cc74f4f3995f22bac3028ae89e6b3bbc7d98f45036a3d0a777cfb31e8a3d4a71ace351f6e06bc7aa4e35835206ec7a44e2f9c5e38d271bce37035238c2773d2df081e1b6437584ea9c5707040d48e2a8a2f)) (q (ReplayFast.packedGroup 6 0x1f444d98b8d189a131438587b1118e17641ff91c516f231d45738cd513be443c60444c58bb233b42628cf6918f204c39b90b72b6229522ecc9b30fd65e5c5c98cbb13662e346268cdb0c0249a446385d9189a1f4429e8a411026103c5c6822918a248b45fc8af6918f18042ec83ff190a33949168af7084a231ca248c1899b717645c44c4d93661fac4674bf982323d525c6c2bb17192f7e40487c7253a477205fc739017e4c4a5ddd72d083d2eb6381892a972b4f7c3ae43d787ae01e25c6c9b30fd6108cb9688ce9607347c67c85db15f126ce58187b116c25ed44d94b6382323e124d9cb6116065cb44d94b61802e342c6794b038fa2005c46788130a7a103c58182290c5e0f7452083eb16c237149838ffc96c308a45798d19189a4c1cbbb4b03830a064c3174903990210bc60a46dfa18e3c92277c3512f85114601197d885271aa4adb8e00802f1d2400b82930c8e4944228918f0aea117c3a497c91c7e5372228c0170526167c2d084ef24a21142277c57508be1e1c37386d70efe52149cb84ee88a339942ba845f0f0e1914323877f0e92167c2d080ef23f21b7c71f8d42883b60f440d42938526005c3a494791606114416e841d26be03dc4814b038fa20a4c407840f002e51e45819361120739644814b03a8d60a4a264c4c909e103be02380ee92073b1c310848b160522d6243802c8d6f05c448144518d6e548c8f085b08527005c149936128f235840c294f708a118beb96842289931324b68445188a2233c45a91e88c4318847fb8623213d1886310862f1ff92d1e3c183b4968707a477b4b39a0420be417e8f0a964b07c40f98ee4962b051c1144427884e3da2560cac1162a078c0f38ee4962b3bc40f68f8c95833c847d381e11fa12adea0d8f6894cb18a410e4a57898e496252aca6b277a066c0cc83ef0889293e0d590ac93a3072c1144017802e51b46dc49a99d9607147bf401b80362d8a116c0f1045924d69e9848a81bf2afc58f86011629006e9c3985a802f006c06f8167002d21ce085934a802f005c97594eb221a3b242eec623139d03de72c84f481bf006c00b822910e624d406f816d275e53ac56391790bb9037e49a8873002e08a400d92a302da548c9d7957101ee53acba880de926b21cc210893502da4ebc86b88ce926b5da49af4873935224d45c94867a776219c099c873026524d64d480170452006c95180170e92548cba88935218244349bd8d830aa206ec9d09179158126a6af8801b002e08a44678749254624d4886937b03765b0c31790a1295e2bd24bacc35076d250e4ba8bbb10aa2e9a44ec0e7113920ae390882a914b182c98548978e6e5252443c70b11891eee37d8eae8a0f182428347438c16221a357c14d27ed1a7607889d08267053409946798fb23e6a334c7f72abd17c63238ec489cb1cdc93d44218f12293a1bdc6af1ad90de6146874286eb1be427240b18fb602c2109c73930f5073e21b8ab6815b40c47e381eb2079006e00d87f71cea02b43fa87d1002e073c409853d088a08a4109837b21ae2e4a109c7f704260dd43fa8e7510260de42108b4708ad158e919906e8427132c96e92832489073e46780ad80361fd43e8946d309e1b6c05684452c9a0dd422b40ad803651ac3fb8017015a503ca9a85f1039d02b600d87d1015a084a00dc7d1003653dc2b1881323b2103a06fd19b22f2037a2b1c7d10036233c056c80f28da103a00dc0ad0036158cb1782e51cf117c6b1782e5309e35922b1d46b052757c4467401b830a158c6b08563030a005c056940f0fa2203c3d8946d309e4804a9a86d505ca1a7441785f103aa15a4a30940d0762068c78e8293003517c60568017281e4ada2b1d46b0a45073e8868ec9215a073c311954886f71e649de93d8815b005c1bd80ad0a7a08a43dd85b8884316fc45a8450815b0dec6b087d1002e1d24c27920125461b6c210869d2592551ca2180ac8843203c3d8946d0fa20dec9008421277a613c38c92a31cb2005c114819d2bda066c20c8b4707da158c045856914b617c2210d84f0daa1f444178017045210822f8cb8d16d22dd45b08b8120122de2279cbbb10aa2fe21bdd5f128d613d491592e70fa2167c9e3932708521e5c1bd8390870b099c1dc41a3ade626a42168c868037006c81740c1810e3d4a00dcf0d1fb9005e00b9571002e006c06080ed27c9030600b8173039615540d194eb0b624a54259836b26f644340a381bb26a23aa490380e50181068e00b87f726f644340dd87f50fde3b243118b25034614f44678b3928d6172c58141a3a21a3b243118e750346115c1ba8799088a203c46741a39cea5e345a38b390b6a42b2060d10d26f606ec886937b1d92188c090401b802e006c060952327c9030600b801b2f061fdc73a87f50fde4f9402e81a3119e204c29e8deb1741006e1c2801b002e05cc2d880770966548c060808527423d5c26588cf2ed24522060c01704220e7c106401b870a005c3fb937b221a06ec00b87f7221a030400d92312ed6145427991e92be23b2436d8623309e250a279c7f70be23b2200dc0850fee39d43fa87ef0b3e05cc1f68397088a233c0d0880f0035030600b87f71cea061410888cf101e03021c2c01702e60e14a7585b1096613d45ca4385802e19a4109c7f7119e068e72c946b172904f61099651021600b2075d1e9119d) (q (ReplayFast.packedGroup 6 0x46ec6e4513b88161f2466f8fad19c51da66a983e10ed144ce2ea85e71b791da63b487a4a18f0b8c31e47699b4e1da269fd47d1a7d1da620586f712561f24863860f0ec650a422187a70ed243e4678847b0ac90f861f08d07221f179c67443e187c234f430bc5e719f10f864e78617190a1f2469a8ce50e42183c412897b0fba462c1f0910c8d931cfc138868687c3204c3238d3519ca28b4307917512fe25ec86283e10d920ffca1b840318a20fcc9658ab50f2e29521f0cce5085e306439f822b07c2257e4dc8cd08d931b244af8cd10df2443a4afd47d02ea0f944af8c1930222fa2887c4bb07c2602c39f8c18a21b339485c8d148c2f185c6a9c5e718e91b062ea8c788c2f185c6a986c10f49408e2f38cf49aa744f43d2c5e719e51b0620586f70e42175466c90231a25185e887840b0f92354c2ea86c11a221bdc39092bb0c2e1e9c3d28bf5226636ea6a9c40b085610bc6a9917512f620f488687a70f4a3024ad38cee9aa744ec60346c1881644f48b7860f0d8205d4a3e85e70bd2354a8b7c5e71b0144f6b959080a27709d49e6513384b24af2887c40b218e45d44bd883d21f244362f3858f19e543e63d387a91881431e2f38cd4a173180c459509d8df2587a840c40b0dee24aca14506f8c1e1b7a489c53b02f6180c48988b2a04f100c36f50238c1e50d22b2c7cb279a1594a0c5021aec244ac272501b8e7a59aa809c42f1ecd40263c587fc9df73bec4f35001832644f43c993889ff7037485c937c9553597c1de49bb89ae13544dd4a5188722cac8808a51155126ee4dd802c9fef10e49944fdda0c63e942ac90649f9f0abcb8d43e18df20f82489c3510f46203448948b382f622ca1e4c68f1c7902fe221833b017e0f227e1c45721bd3eb637b879d0e42163c3b1897312e224f448e87909f3b10bcbe583e48f231a3c3c885570fc92b5e56b870f05ba27a40604f9b811213aa7cac2b52fd91b3636686829eff070c80046df885e1b7c4a64e3f84d64ff26b9cd731a311ee63dc97f88f2b38fc75e47878f261e1c3ca4f6797661ee686383e486cf03cc16c94fc85730ae41b3823e8f2b1e5454d87b890b7157482d403f807e216a7b0c2fd0602404a7aac26d2a393d4e1b094729d673f0c75981ab1ecd3cee36d86e30eb13c9e37086eb0a313c8e3c087890ff53c761d891c48ac7158c8184a4fa6f6293c9c645178a2e485c7a74f0d90261b6c37184cb2d052016402870b0e320d1a785c27f050e405a2e2c5d70b8a33aa28fcd7319c2147c6664d239a4a348c0078d329dfb0a5c1d94ef9852e096a762cef70a4a3b1277bccf30b06340a77acd0718ee10146214eed8ca20b9c1c1c38307b53b6e52883d49d8b33542c18cd6893701fc0408e7c858f40f47678f8520ca412c24d9343058d3abe35094669b9f3a6c1738dcf0e1e56fc4f88395046e5ea4b234ea98a26573c28a4b958e1a2e521c2c7890f2e0e1274cc7d31ad93a463e992790ff920b674881d110593a467e781db1dd92f3e7dd8efd03ce3fba442cbcf110a543a73cc81309a24afc4f94de3a0e6075c7d74da19e7e3b6a5e1d1212b0517663d485d893d727ac6f18bc30c22368251dc691147519ae348866a9ceb1a943e78483257139961268f309c7f06fc7f54e0d8e4243e2701c7a906a21a0a6f5c1c1236137663a291849b8b17842ed8c268cbf197cc454c2980e230a26dcc7d31ef5360e13a83b29adb00349db4d4f986a518a6a1c3630771342e80d888a99b71f04a0b87e68b6f1c84be985b6998f284c4e74a7d832629f265dcbe108c62f52626ce992371262e406898a8b174dcc674858b1a092fe69b1936517a1278666089e119912eee2ed8b938bbe33021abc3571b6e161c2c18dd4971b31dc2c18c7496c334745768b038822311a485c81309a24b0c4f943d98f4e1d8a1ebc3d907ad104e4858af717d210346284409881250dc5e984131909102656e8ad108122bda550c2ad00592a7614491d095332a642f085db19ed2a6697b8af6942f204c8e04a139426285a52ac24d02f9285e7fe862d21450a4e35882929427187c3118ffa93e71c3c8cb49e98db61b8c3af49df952a02ac044851893b732040bd8d108ad73b7417d8f608acf15ac2b349c78c0210c4a1790c72679270e1b083b702e652f4a5d8a73138526ce84990a70cda40921e4c2ab13d21ce41e4475d896e1d722ecc2a50d05147639b851c8b4312dc3b044c58dce2a6c85a40eb81d651b4262459f99da34742f18cc681d7131437380ea898b16842cf84c5189a17643d889b3138e5ed44ed49c7938e231a4edcbbb189917662ec84c50b42167c4d989db1426231a4edcc4d13664a7c4ef859f0b4213142ec89b3084a0ffc19d82d7118e276c0328a9d13e62a848fe8a988d6f09cc01645d98d6e1fac35b85d9098a16843e8859f119e14f452089c7118e10a235bc5d90d6e1ec4bda8b608d6f17641ee84c5002e233c1f5978d260e1adc7fe49df8fa214f452084288bb317648eb85d90846233c29e89948bb317643f585d9098a16842cf83ff1606109419d82d7118e019451689f313b247f450b48c786820d0c03c45d9802e33cc00b85db15e51316262929f0bb2005c68c45d98bb25e6426245d9898a1764317c7b1083917662628017253e33cc31784c5002e4a7c2e18d10898b176467684c5189a1f443d8853d219e) (ReplayFast.packedGroup 6 0x319a034c3d9190a0aa4af080688a2f3af40d98fca834b3fac75e81a51f9509ae3a287cf2e1a09aa27cd7f71efe0d2a1f4c00d09f109ae3a28e7504d6390a034c2a900d259e4b758d6484cf3afc0e28f7280d3099c4e782a90d96088c0348d65308e490c2729269096242f2034c3d9139e1b2c111822504ce01a415486c107d2359438986352d4a579428b46c184461cf43ee92b10c69145e761851684cf01a44e782a904ce18d2289d55b0a29099e133871f0c75099e26892990e7a1f74958867f0a2604ec0b980c70912353c2614069939e0aa41ec82670c6a18ec03487d3044a4a6436085a315060f544a083e884cf0aa44e782670d951c7eb77961303f6618428a4267a53218d43e9822509a2168c54190cb2a663b6c13346cb8c76273a133d6ef21962e843cb826711dd1b0631d86a78e7a1f3cb8684c11c861a9624186a52e5d130e610896e89831f3c3538f5484d709ac353966a87d3306468a8d3d02f60a9c4069213247e10bc8b4897f12f634d46838a2b1a4e34bc449893d0e5643147c783e90d1645f426184c11e0e1dac71b827d1072194a337c68f1c6d0f6615495e107b1159601c8e6e8a8f297c72a4527ace243c21ecc3d90a4e0aa2034c63b0446089431a92990fa638042d189330ec20f54034932d0f0607fc10194728a4f1254c3892990e6e281c55a82ad2c6113e61eb87fc88f3046444c43f3864a3fca1ecc3d91aa50ade3ee82b687b30aa41ec83f30c2e1e9420586f7125613e43ce87c10b1e5df44b9842b127a149cb3c84790bd2332a293c7c118163eb460944f988161bdc4958c172cf22c2223cc71f0d1e5bfc337826308ee1a6a1f9c2a90c2e1f7415b873d2e1a191c8408c150bce24e41f991331c2a2fda1f9c40b1256179c61843d985520f6423c8d091c8a4e0c2a38cf907e634dc69890f918a614dc37b8643229911e688784f908f259e42ea85e9198913e626891af0f4a1f2420586f7125627646098c090c861e9c29b914d17fe00343c3854688f3102c23c8c1513b6344448186cb07c911e620586f71256175460643d98fa60adc1ec8616856f486415b43f38f921f2c69843d98bce420467942a985525d9c1ec40bf86b2110ca0c907924524f4c35486b1017e41f21f0c5e719d50f664e782a907b261c215eccfb181633a425f86090a720af21ecc3d907c20fcc23c8c950bca329a1f9c3d91a7a0f6468383d907c20fcc672860f088645d44be88ed123a33dc69c92f9195a598c096923d077e360a1f9c47908860fcc6af8db487e7398c672872d0c1e33dc7a88d2f0a6e159462884030d810f861ec8c8507b234f41f084f909b60fca27ccd0719ca1f24307917512fa25ec47690c519a24b2c3c484f9184e30dc65697df183d13e6a3e817525961e4c3c487971026228c1f283ff286e28b46288a5515690f862938ce519a2341c25d97f10f92183c60c8f2507c225fc2019437301e31447528d2687c3183c3e484bb054e10bc79286df12fe25ec456893d301e4314b9493230de62a141f090790d12259c3548e0487c331b42118c6b08f6211c95a905887b3354c1ec83e108f217a466143d98c2e0f8423c84f907b111e639c88130e1a4b2c2658a070f2657dc27882b3259e017455a43d98f92102c3dc872d0c1e11e4381943507b233d23dcc5e9197d13e629384958bd211e62f38cc087c311e427c8c0b1a12102c217849528fa05d41f291e513060f843e08bb289f311e4605852708f2342424ac40b175a179c6a54479a85213e423c84950bd2334c31d863504466022363c42f0f7113e623c84f90a4f1c346ab92cb099651f431d854309e218d4ac98e1b00ca0b64c3444f9892a17a4669449588161f242f3892b1272228c30787030dfa438c0ba947d1aa22fbcb548c5488f3339c153840b0f921cbc21785e712562ecc413870312f625ac86286c702ea34fa171d12109290aa69f682e284cb190c40386f70f3a1a3c3e1858f22e225cc4b8893d12462474b7f866f0e9e5bdc3f2827d08f2149c27c815f108a249445082a705520992171c2e31a0e0b8c88743e18bce36ca171c2e307c234f22a3c7d310260f4474c907926320d642a18421259a40cc52984251be24b848da43e185c6185a1e4d05920ae15647cf42e38a8e0b8c69a4373afa642e2171c54707c2273c1b982e3193e31fc1e48cbc85c7273c1f0854706e60b8c55c8ce512be45d471e897b0d1e462c85c8dfa92bf37dc70490b921d65f52171c9cf07c2151c1b98ce50c1e34bc23d90931c7a0b8c24b912b092a26e4863868f21460094014908b00e235e405493f31ba6153c5f64373990a369c1b98ab90f9220944bd918b22191da63e99319081e4a12360ccf70846314482c8119218e52d47b6437399ca183c8ba897f11e224f4697847b1c7a624428883730d12098c3608403286e349c4c38c508d831da436090590846261cb078d6f154e2ad23b4c42512be4162360d12b1372480c6b7454787c21da44d985471a6617546cb8df30c1e45d423d897d11da32b46de45479b4e1b0437b87c908161754639860f0a8e1d8a639c7c91b323eb46ca49b38ed20f844e78dc918fe26cc64e83eb1a6645d423d897d11da32b465249b398fe31cc307917508f638f44bf855f0d121a3c478826306e6324c4dc89b29b931e9420587c91b4e1bdc89d860f286a1d8c3d39613092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211218dc24f001a0aa490f831b2f120dd41b98ab308862e84951881b0566587436a963c86eb093c006978906360aa4407837519e634cc50e8ce11a062e8436f85370b0a58746958e1d04a2348a1bac31b049e0aa41ba82a9243e1d2400683e51a0a283c1ef8bdb1742110c120823904a258f42038cff0daa1004454881d064a2aba1f2c80f0552487c1f2836b0396183c29b86c1080e0a9436487172fba4b2ca3e8cb90f2e1e240ba845f22ea25f44bd88fd11da247486283e70ed61b3c2c292f92212598c2a9869911311b3e5128ba12c3a09bc1be88ee8d93203c1f285e5199e564436f8cca8d832f9cac886df17c50f963608cd719c60f9466e87c90b0a0904363c6911f990dd64078cd519d245d44bf893d19ea600c36f8cf08637093c154946b25461d9418d87eb06ea33ca18dc31b0cab1004674458d8bca2fc2200c5e519850c6ec2786db0b721e2490f831b06eb17944ff8ba108865ba218dccd50c1e20345058bd9198233bc5d082a50c8210043698cf108ee1b22127c31b12c2163418d85210636093c62085cf1889093e154824f063625841ba85370b9e33643078d111a26161495197c51a1a107c1a986c686eb100c3e48cd519d6244c67a431b849e0aa41ba831b1ba25f049ae431b86ea0c6c68143758e725f14c3d841e86370c6cb0983750c1e5f0493f92a3295211cc7c2855121150dd618d97c112bd0c6e18d83751b62298cbe28ba1088609bc466841e86eb3104201835124fe258c0ba818d08ae107c3c085b906ea10ac4dd8cf304de23321bad2632ff10c6e6c08a490e722e8422192a3056609bcb0e821324360c6a127c24f06ea25842c6c58d1b6e173c6f0458d8b1a173c68b458d98c237546e18d8508061c7a1bac24f055225841b9cd0919ce584c67c8d3b2b2257d4698424f8552093c1b983750a4333a42e78cfa86eb25841ba85cf0c1e344cac897d512fa247488486c7083e43f4c3943758c1e33ac85c883f13025f5467a43738552093c15eccd90b9e3352127d61312c20af4127841f17f25f7487e847311421f04390837319d20dd46614373901a183c8ba90531c9a25fc4be94a706a22784b4b82898bca2f62127c967049e51f40ba92cb0a6a5f741ff84cb0e320a2446583de85131f04406917512fe25ec49e90c506e60d443d186cf12a5093e0e5828919d2330c1278375ad8233fa144c7c10e320afc39082f3101a183c8ba897f12fa23ac478893d1246600c1b983510caa1edc2c686f9097614848db83750a12604c14480db15fa291a2c6c58d199519564f086550b1a34824b3c8a130224b2c29a8c4f19ea341469683510f5e183c3218bde857b258415e841f2fba33544afc5e5197d0af64af82bc92c31ec47e1495f8e325f7426583e511970b8427842bd99c6335c3e08cd5057a32fc66e85852fc521167ba90b88f6b33ec0bd84bf0c121c846828bdb2faa25fc4bd90c5146d1cae68998031a1e1b7e11595f508b64652363c58d1a1d0f7e50783de8d83280c1f2825117410f9650183dfac3a2e821b9cc4f30061634625424f941e093a15eca03049f2e84127961c85530f7c1548c1b180e1cb41b942a987be0aa467c82bd28d65da48b983ff07ca1cac69d43e58b9e367215eccf919a6172c68b42a987be1b04363946b0f6a49c4bb4917325461dec1ff83e50b9e10bc15e87c90c1e5fe415486df12fe25f46348c63127a2584bef8c6487cb58dc1f2817b114631623dad46b19c25f14bb492a3083e28c416e98450ec21cccb3a84b50d764a2431a46c787be1b0495186c70f6a173c2f28d631ab61c2c3e4860f1036409c0068c568f6b1ed4413c5d319811ed62178d4d1b5e36ec3da97f88d8f33542e785e51a810f9621783e50d8e47946d789832ff50f7ebe083df10891e962f28c0487bf1b041ef87648d97179466943df87be0ffc4b143df8d9610bc93f817507be1f047b343dfa4fe05d41f288cb254634cc38597e509721e943638d5d07be37923d2cd47301e368a365c7b10fd649fc3dc817519c21b1c68146c194961b2c4af86c11836292c1b946c18d821e941ff840324da003462947a5a8d61e9469d46c192ce173ca3587170d820ffc201926d001a3112360c42f054e209c496895d0d821f044c48f9d114625f4bbd81af19f63114bf08d0c92cf51acb1b8ceb12ce0ffc201926d001a31024b3c17b1f3a3634870495f8d96256e42385e51283174c675491998b2487c5fa4847b076330241cd83b18111b2ebe086cb0ecb334c2f28cf88d97292c36597dd28d64b2ca3e83ff0f2e1e2441c8c1713b2301c6058c09174245d4ac8897d1826247413987652cc520e60ba842f1f3a3d9c3e48d048ecb0efc47746cb908e1b2c3b288448d970ffc20186cb21fa00346248c41187a313cb608c3e8ecb1d9490f883902ea16f425c83d90df61be45ea4765885e0a9c3b288a10f82228c84e8c3c914333d42f28cce8ecb30fc66b876519a9211e3d88fc321be49fc90f83ff02ea20e4422cc050bca302241cc3e51196229c41c86c717b65fbc6614839997e5fbc5eb47b987fe101c9988be48f4b339c6848d170e5605ec25f90b9243e245448c8f5b17d50dce6068c0706e6302a395cd091a2e314c38fc7c512251b2e1ff840721fa4cc45ea8bd717ce2f344ad8be08d833634871817b1a250f66153842f27210aa66cb8c2d20de) (ReplayFast.packedGroup 6 0x58dc41243df8bca33aa127c24f1a2d09ee1938c088437086c304860519ad086ebfe8cd88073101c03480390872568a01cc9cf00d200e4203413d877a0edca5d8a72807304f410d870b0e6e600401c875907be0a7413d86b7068909ee39b870b0eb229b4baf935b223e08242b2421b827a1a9425e827b087246940558675043512f620d82af28ea5d7c9ad918921fa11840fe83df0d6a348c9d08e9284f71c5cb3796a52256410a09ec8150c8e1cf409e84bd0e16600494c875907be0a743518f951c8601e4ad6863d02da5a0c267827b0689133e20d84f8897b04f439e86a5102a133c36989df056e086e3438839068e12f435386cb0d9e0c9c10d8cc28d0f0d1c6888bdd198a4d64bc744cf8e7a191c40a841b055e1c6499c935b231243f4378877b0316063ca739239072a133c34344bd9016314c6698beb1a6e507420684bc8da71cf438b9241223a2a5402c46a78ba63332343c02d2a3a1a1c124962a8d4b064cb77413d8e7a51aca3a88870d4a1f3c09e89df068e5c3421c836124521304353981700f11b3e36583272f1d1b2e2e98bd48d83064c93f46b7a5322cac40a86c08ceb0ad48b1874514020d1c1b4867504de1ada25ec0971c16025c25e8a348d931cdc54a924313bd1b0615a8369019219d4137932d18b91ade53d91ae8d3300ac24946618b46067a09ec73d0f9e5c3409e42718cc24b1c7bd426b9d7a07147b84211a65261c209ec369087a032433a826b04e204f410844898822314a09ec18f027a122477946638fba5cbca8e84890d6d16368d291770dca0164a4798448aa7104462141b983723e122a3c70d09e1101e0348ff730e1100619d873930890dceb0e826f05ae43b418c421b8c0a40f2034c069017e086c1b9840718ea1794638437581c623a21b9d21f06ea09cc63c40398072600210dc0bf2bc2086a127c5cf19f1086e4e78069017e086c67c824f139e01a405f821b8b9e086a127c9cf00d202fc12783730802101ebb4841f22e51006413821a87cb174c6614373843633a43e08605104e59e490f82a99812409c620424f939e01a405f821b049e0dcc1548db286e7273c03480bf043651ac41342a982f61f242e98ccf17ce59e42039013182d093e7368cf4807324cc14e92990071086e1278d17049e086c385980112664a6414e83733002487c19d83e519f5086e127821b1a21093e127821b21961e04bc48d3721961e04bc482a91a665bbc0ba87b90f82404cb758c148553432c3c097890f121344a35984f2546100436a871921a6277cb75848b120654cc835424f8436093c6e182a91b7a299c385980112660a741b9c03907be0d1406482b70aca46ba01cc93318fa231452f8e011b7e00e444b42a985520afc6de96373002246419d88a318450aa66de8a670a8d093e86596ef0f0205d4bc48dd11b621f243dc90132dd6309210dc24f0552003438b84c72cde5a94936821b17861452154c373049e60ec90f85530552432c26892a3241e1004b758749068e16349b68521864e302a154d6ef0aa606440ba90cb05525bac2a296130d96487c3e48521085e2ecc809897f07fe101c44990fd17ce32eca108be08aa7487cb0987172cde5a94bee904f08d6086cac145218a42276438886628a43304460b42a9a43e432c268946b2546437c90783ff2dd610043a48347055250749b644018f26565c210863885531f24b77817520261e92127c24f06ea33ea127c37306ea258468b85371a260aa412743e58f920af21efd29b28750dce67483df2ed2487c67596ef02ea58bcb758749068e0dcc1f2941d1ab25e3c5fd43e58f92404c60443df99d60dd686589630f02115a1b9c40717b10af662288a318190aa662287cb0c8620341a887a3109a212c5ef893d12ba1e42127c24f0f8a345c62288a31a1e0adc606424f9bfa31a46fa87c911460adc61740bfa7da02fc034824f19520aa42e78cb6855332a4be085e5192d093e03480bf049e0af413982a9194232acbe083de85530aa4407860f18ea14dc1b9870b06ea5f048b992a328da32cc5188caf0b0a0d4c63f87332d790dd6307837524fe5e240c6800d025217945b18c3a86e7183c4fd8cb11a66584c5d08023186a45d44be88ed123a4be46569663025a11ec1df8c7f0fba518a154cc9919365f0415442bd857a51ac3d897890bca324215ec7eb1949093e05f8c87017e093c139c5cf18e9093e05f8069049e5f0463c424f80d202fc12782bd18ee183c8ba897d11da2474139831b8bca31d2139c9f7191e322c64995912cc64be45d08c7f077e04b43ee82731a85093ea35824f192e1794654424f863651ac127946b06e632841efc5e519190dcea35860f06e6328c1bac5e5191d0dcec2787190db651b4a3587b1101e49fc2dc962f0f123d14a038fb6863751ac15ecc9905531794644424f8ba631c205fd3ed00d2203c4e782a9049e0c6c05f921f2ed2339cb29880d24ae370c6db8bfb1ab222cc25f86df054a1c1c48a96df1b9902fe18d85210552093c18d82bd017e0dcc1ba85cf2ed2487c307880f101a344c6628bdd09761b7c15287071a1e11ecb6f890519590dd6bb4882719d50dce006978919c102fe1b985cf017e34421b9c0bf19e50af618d824f05520dcc90f82bd0f6a203c307917512fe25ec49e918b11661caa1b9d46b243e60ec3908cd519d233ac9c58bd902f6)) (q (ReplayFast.packedGroup 6 0xaa6154949f09c90aa615484e50a3a0b2c00891d70bee18742d393732f821f648e1851f212d0aa627282a905c7176c62042a98a3a139416580110a560d5c2ed949d0b1618742d385f719f233d463a87c9132e177c3d18403055225fc4be8cc1127a247438b84cb0fca1a249e482e319e211ecc0190571cbe5dfc679435789ca527c27285db06ae0b2c3d8852b09ca14742fb8cf918ea1f241a884030552160c93687eb083e33cc8ba98110a4a249c4bd8cf1218a4fbc36881a907cd160e5c984e486af0b2c3d8852b09ca14742fb80110b062e3467c87c90e5a0aa45c9926d0fd6107c77b8ec522ea60444bf8cf111e224f4491847b27de144428586c504c602bc22183568bb3176c660452b89ca172429545658bb633d2295c4e50c8a5ccc5dd451d802213942ed8cd489cb139403482cb088242a441986d50ef6206a272c2cb098712f48b980690d82256a206d2b50fa90d5e414875285972a6420342bd80d21104a344011abc2004201cc5db19d1004601c85c9007219140088737057a0b2c01c861d09a21474364840d0e16169c2c584e52c62130c2fc8cc306ae2f6a272c8131cd61bc4366841f20c2133e9b18bf91871130e5f58cd306af025c76640118072130c33a852b059600e4206861d09ca162c2d38717098e130c15e85f90aca004420f90fd06ae133c5fc82728acb0d1c81d85c90a774d64688452b8072130ca4c44e58986313401c44c3881a0b2c01c861d2f82169c2c590a3098617e46618d030a56426a206c2cb00720af4214841306af18742d3858b20c50af629d8a6d101e0d5c2068737059600e42b284c727fe45b42ec84e5098e29b439b916d101e4ffc3e485c9057a31e22ecd15b14da242a2b2c039189a00e416583570a7659fc30e84d12fce169c2c590a30bf2139229dc0390a761782272cd0509ca310a29dc40d059600e429d926906760d5c80086b70d4514ee2068039249e0d5c2f0881309a24004b77851d02ea4e8454d85d90d050d5e29d840d059600e4629967f190e100c2b28cd306ae51c22b2c5df00710d5e8ad93830c3a285c34a85a706ae0ac473c856503f6408416a8fe4881b1954343866b059600e430e840d0bf2169c2c590a2881b33ec2f9840c8d0f1954be086550cd60b2c01c8fcf0d0e1a8e30e85a70846162c77a90628d0f17e43678e710e8a444a335c03928e21954be0853a8cab00e43438c4c8aa71c6420d882089cb1f0436f44c38bbe334a165c0390caa0b2c2a984c309ca107c4f385e08c8b176c67544e589861c3426380111df61782261c70d22b6131c409869509ca58d406386450f661aacb6c86a909864a9c84445538caa0b2c33580390d46154c2f046a38e6e131c40789e714da0b449344553add6400435b8ce90bce5f0468342cb8596154c01c86758b9233ea206c4c7081a5f9c2ea8d06881b310c60585d51a0e59fc33a8c7685971a9c01c866b0aa619542f08717098e0b2c008841f10410b2e16585c91a210b2e351985712fe248c45387170f62176c5ec840d18122f644fc82cb0f76598467745e18bc2172468a46a7807219ac32a86cb098e5f9c2fc87c92cfe1a9a351c5c91889154e32a84c70da6154c6218bdb19d2103408c87070852494c7b8817526be4a44ad485be8aa71b4c32a84c70cd6154cbee947d0d465f9c50783ff02ea159463b8c0b1ef2404a2a9c6550da6204c3358d071a06310c2a986f71f9e31dc21189cd1ca24ffc60546d38caa1b4c3828707afba51f40c9841e8e0b1b4c01c866b0bf2104c21490648da700e433585f90f92195426386cb0d465f9c35346cf9b8a1f242ed85e118be228c65346cb953200e232ac6550fd600e433586550d961b3a205cfe91872102c62846cf807218746b046cb8e6e204c268851d0d961b4c3d8870b13ce310c3c386f1110e34043e386cf09a2204c35195f70dbf31dc4518c0a8da71b2c268851d10265bbc0ba819315361a0e6838c43198631dc77a87a90e060d44495868318160a94afb8bda8d971fac36546cf883e1b360c98a9e8d97134428e88972dde05d40c98a9b274217662fc84230d96102475c86cd17aa30f46688c710e0a0d442ec46cd881247ec04b8be917a21c0c3d483510d9a2702365c5f90f92134440995f70d9630f4638902718091b2e3658c3918a22ffc2058bac8d9717e43e485e9190a409c60c46558072195462646758806453a32ac66b007219d452886552dd61ada343c4d10cd600e434397e70d461adc2ef8cc28d6f1f242fc86a78bb60aa463a46a3855e064ca2d841b0f2e0fea343c66b0ceb5bbc0c98039084619d461c8c4318a217e420590648ceb108c7f490650bf2330c681852b20bd155e2ab855d1f4119ae01c85db19f116de37a894886570cac88c81a1028225d228ec047009a14722c6c4b70b51159638d88132586447229dd58d007112262448d3c89f314ec2db44bd880e01a44e786c1007259fc127821b254651b425e870b0fd613e43438a310b1a37bc94d863489f3205466c8cfb1a2633ac68686750b0a14dc51883531a1e1ccc2a4875e897b101c01c80690d8259fc12792a30d82086c35184cf09f2159439685cf19e6310467a8cef0cd612f2351d46b12b51a1e2e988468ceb0f7c662456597a22f9c5f28bd906da2f8227ccce1187e338c66a836d19b9133e6228d111a2633ac1b68d0c897b) (ReplayFast.packedGroup 6 0x51c3ef82bb2bf608520dec1bd0022051c3ef8583148a08342bb85790c92011c54a95350f1e1c6c2434215b0aa1a0a103c80b213506f600890fb0faa4e9209cc53f04ed021e68885cf19e500be38b96a4800b001400882bb040e00bc0fe915d0f060caa017c1bd040e089411180110fbe051c09c80050c8a187415d880f010e13dc12583e70d9a0c4c2cc929921664a8ca3683311cb2390c20f8457103200bc13c8783042a58ec9028203130a497c52784848627004400281bd0fbe051c09c8207010e092c52282bb0afa1adc2f08579009a120433e82031c86107c26983850d9d092e27b86450c3a1f7c0a3880f0cd61c6453685970b324a6495183310496206c72182d505c20b743c1963b04f20c4c9028573130a0e247ae86cd27363e24355848511d2137486044858d561212366d30d24391aae25484a12119165e3358719028e1adc40d448587123e242cb4087837a081c112822300221f7c0a38139000a191439482bb010e1aac2cc92a3066239649e784571d8e1e0cb1d915d240a11dc4c2842b0886098c136925f0ec2293c6bb84851ae11aae31a81bc8cfb4cc4355408780221f7c0a381bd0272291410380050c8a1ca415d880f0cfa1664951946d0662107c22b82dd0f06478cb1d915d240a2614221935304da1d843a380868cfb051c35b927114d24d5a103c63b037b00440a38207057600140de97550d6e0cae22b881e840f00440a387df0d9a1cac2458011000a06f436680850022051c3ef872b057600143c3832b0cfa081a3c3d7c12bf6548c9d0467d800a1b340428011028e1f7c39582bb30aa5b4c19586830222150422192f1240a15fc13b867d21b6548c536880f002e2b5c31091568e571f54a4385788d9b00443ef813923511aae26782ca8cd755549ab802524e21c5cb3787b7209d081e0028011040e1a9c73f962f0cd61adc93646a787da107a10ac7830f021deca4082152c760454063872b062519d631290468497092c7b546458fa2166c98d45238fa21ec44f180eb0ff906f63e887b10ffa03ac86f41a7834e5fcc7dd41a7834e06f474a40058cea00120c7c7df12e900163538005031e1912002c0050c8a51e400887910a45191635580110c8a436a355c8390021001600886450009145e7b581c51d6d092e0d78fc8800b00440a382a9000a063e28b818f049614aec25826b84d607240e38e8a849752d4198418f80225e341128223296a1aac19881fd03f6063c0c595932aae522c1fa852b0d9a1e0c3c590d5049615fa198c331036a071c7a646ab855e4b3a28bc2a908161aac135984b0a2d1aae15480110d5607f4aab95f1239a5b4a355c2a9296a102c198cfcb035e3dc2154c0110c8a20d2002c01106621f443c3800501d6108c3dd87fd03f2080435540058f0e0aa40028a7d119d001620580050f0f004419887530f0e108c8d48193119d1e1e00883310ea6436a355c78307ed0cc635380110d561e1c002c0110aaa072c820902b050e148c0fc81fd309607ec7d290511ee23c6c4a2889901b6001417e887b228e407445b9491057e0cc23c3c0110e5200443228011057620a43c381750396102c820902b1fd60a1c0ad80e5107e346468f8c7b1a3a346c6238f9d0dee380c1528890907f3fac31190648f0f004432280110d5600443c38eee90731f549af93a49053004432280110aaa072c41a852303f207f4c2581fb1072104cac9882920a120e641a852303fa004441c93d10bc120e60088dcf136d148e2918010906b0044c3881852952436a414d0411e363e9475e8f7101ae01f44a2887b10f2230c43095692a2a4014a48901c903b1894405c74d21491f8e0a8899c8f731ee481c46df9ed206ec7f042e59d123ee2043c2e5010e1b7c22c802c8fab1e043c787890f265bc23e3cb392062405c1808f128f7703ac92647b9a06e3c4c81a844f1f8d1ed636e8a388f531cdc996875e8f4b0dc4814479183fa17823c3c7df027108f611e974a8ed719eca33469fa4ce04a403695608497028c125869e8ea71f4409c472b855a1b3a38fd16708e1131685a84c51e191c1e026845318411c1640a97628dbf0b5417286f08da74bcc3ff46cf805a2a34c3e46cda53222d428a46838aee01345474487890e031c18982ad0d051b2e27a96751d86490235bc77b0f0215e2355c2bb08151a7e27a8a751b3d121650d91930f8e364a136c04d090a09b4721424b809a4e8c2568453226a44e423884690d3e092a353c64500211a8e44f88d28497092cabc452b8f2e1504295466b810a548c88246558fc65cd2252c66b0caa4264252907e8cd7129c3354687967e2e7a341ca8d15264e0401645e18fbe178233ac147002119ae25084a9210d195625184ab2105191615d84228b07051c2c1820e8bc3051c9b5915c8b07051c221976e8a7f08dc4b4451d94da1472295c08507ea068228fc51f1ae504e6933812926be04e228ec2af0e323a6c79e86f0898741842ad8fa2897b1decc3b43e79ed63f240d58eb685970b2c7e543e582d2547a165c1ad1ee10aa602e967a80731f2c29f401180220aa401c80bf106a0b2c01c84c285530aa416583e719f612f4682946b07c912f60088039017e12f4272c441279512f6154803919d2340c62183e70596004425e8d0921fa086c1b68cfe87cf0aa467485db00223fdc05f4039855200e21abc1ab1fad))) (q (q (ReplayFast.packedGroup 6 0x5f7c4be4a5f8f3a1f04bbe4a5d9476262252ac1fd2d2516361ac931920f248a42c644b5a4e261143db8a312cea1d84399955d096a009435d806f22091526385880f24e245ccc2287b70a9228c2516c00500d20d64b9e4891945a22445e444f9897e13e23b8c771166e1f145ae47c3800a4d1c03441c98392070474644fd8f863eb2158c2b1154111f606e84fd08f92946305860d1b55292669290a69083571457087d5196d19de4208676948b12dc79d8d8a948354e482d4a398cfe145439e9860946f1454ae9927a940f281c2244a2b95d621362e68ae6908321044268d16912328ac4484a2d945628b45da4a3589b23d4a33ed2c50cf928b63098605177928ae30686131bb528068398fef03b23e9a420c60d0c0e3422367c6cf1401141e5dc88411772141c302860d173522a638788a8943b28745cc86031751158653d8561005909c63e98271291128960aa956a943b181c3058d7c9437172c5734a17857633a2507d1832bda599a505d3d303a9155e20d84c3ac0a1c64157935b29ce29740378295165105ee0bc817b16dd024e8c1809287930f242ab84c2940f4a5c00d48418a0e2102500cd090c22339a4ffc60d077b18245d24019877a0062262c3bd09891c161de870487cb0ef41f24769877a1da2402c3bd100927ee1de8e7893f30ef474c49f7877a29524fac3bd142d27ce1de89f293cf0ef46b649e3877a44024f0c3bd2f6503061de80c093bf0ef4a9e49db877a5a0a168c3bd05a10b4e1de82d293b30ef48c849d5877a45fa4e6c3bd21cd0b3e1de82ce93830ef470a49bb877a558a4dbc3bd13e926ce1de93ac934f0ef44ea4421877a10824d0c3bd2e59103e1de840e8a930ef42a44309877a0c22222c3bd088905f61de817c933b0ef462e4997877a5bc24cac3bd236526461de96c4930b0ef45584983877a4ffa4bcc3bd2dad25d61de95f692d30ef4b084859877a21624b3c3bd2b59257e1de8a4092a70ef4a864949877a4ef2493c3bd2a6124661de956e922b0ef4a014913877a433a485c3bd280124161de940692070ef4a0248fd877a4f6a475c3bd1329234e1de940c91970ef4a0548bd877a4362047c3bd011d22d61de913091670ef44bc48a9877a447a378c3bd0de11e661de8798914f022c4f648a3929e1f348ce933308760d8439d95ed1cce597ca3388008d07051434141a1801a0d6c0d048a18e1a231244fc82523ba1f2459848998f2a1e4c56748978dba1b943ac44d5804a00ac26a896e909b184c67d47918f222132448cdf90c0e37a2297c52f05ef0bdc5b647938f262b0c3028ac4910f495496d47578eae2de2426cded0c0e37fa422cbb70c0a2efa420cd870c262e7241cd5ed24dd20d60138036905b1a3c414c7df1b49202e9e9812703a91f560bc8b728f771874203479b9b423b523cac793166e181c5a047938c1a184c59747918c1a60123c3d3d324ce04a4a54806d004215149c480cd03a91dfe268971c8a4314845ed47718f822cca0e8c1d10ee21dfc5a18fb48eff074c0ee8eea8ee320b47f64757970e16145bd4755957610c456e41a5a65a0692395c3bd2a751ca61de97b48e0f18543098b108dcf1e0c8044411971210445b446d7885e2b72367c6130c2a335a289c463134106960d28512831f44640c744f98c0a13e2366c5f9248d0f6639783d88017053c00541cf8f12073a291c6450a451ade1df86cc878f05441e346ab86b62fca33ec7d91b1119ae0ae89a684af01cc12b400b83ae002a323c7810ee1073e2a281ce800307140004575886221021dec3bd0aea117c96f43bd8dae1dfc40d864682cb05941de46499ede2aea323c6e70f26371a075c59b01d517860ac91f08b2f10cc55d457d86fa0baa0dace2b1c5206d4719453fa2523cc41d987dd15490d5e76683571f05121e1ac9129090e0eca10ac735042914be0bc817718f1134e9a786ae898b1d543ab44878fba5c041c84135826a445a242c2d72b360e420edcf0b117907465e781db03a23bc2240ce8f1f1a06ac7a043ab9d360b9c79e915f04bd0e1655483b6865737ac3ca43138766523413b40198046006401082b118b90bde0bd8b7c8553418c125c62b20bd088eb91881a824f034c09380d0842b1d849f8875e841b008c12d41bd8ebe069e3b087330d750696323881309a24d32043c1a7034900463ef83b8800b0044043800505762582002c011010e06f4002859b044a0832002c2150022001404381bd27ca566c4f280ed0576102c21188cf102614f4afd914b030a19a43fa864b0e0e41948158f1b20be3af483390550756298427f874d0a5d08560088005010e06f407893e50b3608360a387d10aee1adc2bc804d14f21dc20d0ca8b07f9021e00281bd02de0efc00880872a5e52eca5e91d507b6051c15d872914e6018414b92910ec206841118457083e1e0c3cd86b710322a5c7cc91990b021b9415591e90856581c97a8a4f1a66083450d821484470014948808704d50686008800525220aec043842304d5021e00881bd000a05bca9791d50ec20f6c14b929101e252ec539806103421314758808683430aec0789607010a4e846f781a100522642106cdf90b9e37420dec005037a0044154863b041908563e0943d0fd1083694a80eb0fea207a0dec0110fbe051c2bc86b705761f540de84571cfd0686af882f7034106f600881bd010a) (ReplayFast.packedGroup 6 0x13ec24e804f1f2e059c30e8619123e248446b847d2aee5544789903501da4a04a8196ae8307088481d9039207a013c7cb80cd0ada40dc27d849d0b3215540b38175030a0d14aba8b9d123e26b446b957703050d160ba804f1f2e088481d80cd0ada40dc2b485990ade155481e90390c3a391c05681e907523c4c3cc80ed001a43ec7b481af10ca40d4a938eb521de5754a819580819b40f481c804f1f2e55047e385b5022e3da40d780fd019a072c0ff8f131f12020427f8341ac9202e2149c1f92899087e26d84e1043d08862c08634830755442369034828701a420395a3000903360278f972a823f1c81e946f0042043c0668f1309fe07a455f938927ba2262066c0ed1fbe03349c48898822f0d04027c04f0c75026e685821c809f013c31a4083804a11647ab404f822e3da40b481431f8e03fc81c861d207a07942da809b1d6a03c40c19037095e25dc110804f0aaa0a4c041953485273f1c2da8f131f1222143e18226810712bc891897701060a4c7ab422181e240e472384f709fe3c4c041953512162a54a628203055638fc89c925b2b0d013e0f280ff2aea247c490887711ca21840988057009e543c2968f1309b654d20c1c1e501fe127427d855d2aea247c490887711ca11f40988f13009e55b4a9a411782863f1c81c903d03ca045c81b84fb0aba55d49b78944822f050c7e380ff207208842a6903b207a07942da809b1d6a03c40b8811726da06bc30e8977274615cc26d92a3052615544a2939910ea0dac44088d9030617b41ee9019084640aa149c453096615c424984c1256908860a681431f8e03fc0d7811d10e2243c81c861d207a4ee42f5855d09b6137481b93a32069050e81c8293206a08841cd8f131f12050caf18f69029a03ec1b383451d6a555c81e89ef206e26e46bf92a30ae5050e0a183bbabc63da20a1c4f720720e6c7c48f1304420a4c81a80410c3a391c018814d01f60d1475a80f12b26555c0a184e709d2136c28c903d0a2a1b940f784ad08a644d448182790aaa23a426985730952095481f900300ca1e921cdc2212072187472380ed03f626ec5fe8eb509ee0c8473d8f69029a03ec1cd9037093a13840e2852d2e7204721cdce4713762ff42878293206a12b427693a284430a4c81a8e472bc63da42a6903b096608840fd89bb147e2ff43a29581098e13b44d64221abc63da481e8293206a40e47898f8913de40dc9d184db052640d4af18f690a9a40ec259845304421554ac1953884430a4c81a85732546114caf18f690a9a40ec81e8f1303de40e427f8f890c3a391c4a2887510f221f442888e511aa55f4b8b86191d6a40fc2d985cf0b9a08849ca8adf159a0aec4a496d28527117caf1936d2bc63da481c861d1c8e0d9c14989bb00023ad2149d03906ce0a4c250861d1e263e2429688f711e6236c8ff8465001202e40f7903c86cf13dc5fe8f1309fe40f21a2c1c5275255f2149c4db09be087eaab8eb4813739ec0d9807f09c24e4c04d40d98b6a06cc03f8a26801740ec316800b0526085c10286391e26036433542098c72273a0e0c40515b906fe0058217207a188c31d8aec8017085c36f81c1035206fc8158fc71d6a546c814800b1e26036410f820906d652a2104d51b20520a4c5b483871f5608221a0d3d31f2d087e10b86df03523f1c0e0902b2a3640a400283871f560dac0df8eb500163c4c06c8209a052056c14983c5117e223c917821e8017391c4859595152a0014102820920060afc1b58f97001640c2149c2931f2e076481e4293839640f40ee81d303be3c4c7e3903127a60a4c085839f01163da4814819907da290c815836f15b10a4e72393d312162ada0a7ce4702ba056c0a78155207640a47cb8f6902060584106c3a707361df42b48798828705bc81481631f2e05c481d81691ed201cc0788f13207a15340f7855909a625141b88875200621a43578e5b06d640ac88582e1041904e607d83bb06e26122032c29f14e1018e279894280c3169c509405f800a2b62025c70b132900de5d385131789007e2cd8634803b007403086a91461007631d87d300c21ac435986a9114251ac11880f1003e0074c22926913d21cd4a6280371506191c03c8e4307aa0fa41f281630dce0edc7489467027200ac9a981432aba24c42df850725563cb466a403780c2017c00f801d308a03c41499674803f03c41188401116500763e980610d621acc35488a128d618740318a810092007c00e804b0c6a166caac955d223200dc8e18d5706c2112c51689a3133e17344cc406380c21fc431a40618e1a1d8479d854709d60194031801f08e201843d9846680cb3cec2a3946b0ec2019483c92fd0fa603cc38687590e721b9483883670f060d041a296952b265db41e983fb0772080422543418ec23cec2a380f306822a0c31a466195262bda1b3c7f90cc21fea030c05f00c2018c1b340658ec23cec2a3870d09d618fc2d285a3118e018400f8e1b06ce0192463c7610c7e16942d188c71e76151c38684eb01e62a0c14a95c908e20094a474a93880a2b62547c6d715c22a162178af894fb15342c84a79a3da16ea488d5c5196d22ae3a097e921950c1618284bf122222aa536c59b047529a692489de8aaf106c8b9855689a7134c4a24a67881e0e3a531d079250a4c6435894108f871f0c2034663ae5e01343314a61a67a)) (q (ReplayFast.packedGroup 6 0x106c8d040c395c6100c3a48719101e001494883390f621edca5d94bd2c02444406181d1055658b44bc82cd033a0b920e8c44b03464592061c005297a444448593a10186112c0e88b74867300142018719101e22fc48580c308962dd419c93a12222074219cc90b01e252f43e981d112923a12061c74513b60ce4a6580c2917f100c00292910e3222fc155874512f2067446389b081871d1406148c782de4444b2c80ed29965fd245fc0050e32112c0d191652222613ca5e45758c024aa2291d7bf2661100e201921f1879100e38c8403083646846608ae30b9e3312201c52315c6100c638452399a61c8445f836b0e322b8c6388ccf000a148c5ba8575198522fe1b587210f822b8c638800506a25ec45ba48b396fa170c5bc45339a2218345c241a3834614cc5c5426984d25fd2455c28d1df922863bd8783027922161ac800d02c2554c4ef4871879a094c79848618fbe279a41ccceb033a05ec7e44805828e5b9a29dd60f0a25086e29d821a8ff7146c2c747b9acba54242a293888f5f106487e43c98e2e2784a3e4047808e0f2200cc04700310ac602382b08ddf011c3774561808e158226ac04709a9068602381a08f4b011c72143d7808e0f5a3c9c04725491df60238abc8e47011c4ec46df808e2702359c0471cc1191e02386468d63011cab246af808e27f2355c0470d551aa60238ba08123011c0484699808e2672234c04708d119ee0238c348cd7011c610462d808e2ec230cc04716ad073e02381ce8bdb011c4c245eb808e2aaa0cfc047033d16fe02388e085e3011c17845af808e2a8a2a3c047230d14b60238a908a27011c546450f808e2a2a279c047151113b60238a8687ab011c1ea44e9808e2a0a273c04714fd1376023893689a7011c53d44c1808e29da258c04714e9125e023896e805b011c0164079808e01e2026c9e527c61af2023c04d008e145424b42658e460992256c3610771125e7968a02817f110405f447d8b5e3f12238cf230b7111963908ac888b3428c5e39092884f1c4cba344058e4660521f4d77520c90f4e30a860b1bfd0d561a3941d0015083e1aa820e879300345568798855b1c6c15686f0878b1ebcb5d43a98736584c45592c52f26125c1dd8d07075208eca228d3487530ea431c43bb8b7a16ec37197e88753550421183c88737102c0e0c1c115ed00663878813003227ea0e0c40b0382102c56c430989a21a5439b83091c1d0dd626f837486cf1ccc2a443459fc63f240e9904a86232be4575876f15b9086e1a3800a837f0c444024183835248920a9d2650015053e86495071682182c58f404f80864a3a005c1bf1fc2002c02740ad82da058408190fb225a15a44f3400b8306002c81e405d800a2b5201dc4b10ed619ec34c400b815a3e5c0a781cb007640ec0b881531f8e03fc0058f13008e03b44bb8079207240dc259855d206a54b4473887d026d002e01d903b015a3e5c005805d0aaa157481b84af22f501760578153007640ec0e5805d096612bc3dc405d815a3e5c0a98fc701fe00ec81d8171029e072c0058e4700ba01e406a903909fe4df442f8877026225140a88f6920524fcc48c94d280bb054c0568f971f8e03fc0e5800b009a017481b834510f2086c9f29028868b2184a89903882a70eec0fd8f13207213fc7c4803b207602b47cb814f0396053407d89ef206e013425795651d6a4de4a9f403b82a63f1caf1803a82a702b47cb81cb001640e42ac862502a500ee0fd8f13015a3e5c0058f69007640e2110c36b09a5053e0df814e843f5bbc53c414f829e3f8210dc0ad1f2e072c52c420d8fa21fea0a7c00b13c9052e1b58004822f1f443fe90b11b2102b600580ad1e26058c027822f009207e481e81cb01e23ad42138a6f207102b60b19544809f002c114404982064fca005c049001640ec0ac81171ed1002e024800b1fc2056c814804f1f2e05547b48e4700af0e9c207400b80163f1c0248057009e3e5c30e9039207a02b40e5822503fe3c4c27f8ffb09b6137427090351d6a02a401296ae815b002c7e3903d0b6a40e402480570296013c7cb861d029e02b41068555030a15b481b84fb0c322e7448f89ad11ae55dcaa896af2069083600580ad1f8e40f42da80490296013c7cb814902c2043c9e58f690b762f040d78792829f01240278f97075208340b0814e841b01240278f971c8e15bc2b48799001a43ec0a7cf6902ae0e7c814400b8092013c7cb821b00163f84af181f91ed205640ab903b205215b42b4839f06ce2ff446e800b1fc201240278f972bc63da40ac903b207240f410d856d206e13ec0fc815720520e7cbb5856906ce15541a285b31aea2e62005c21b0aaa013c7cb810b0092015c723815b02aa053c0059029041a3da210dc04f1f2e55040c1c1bf1fc1033610d8d170c063422024c63b044240ec0278f97207240f4066856d206e13ec02481f903fe08040c2895127a63f1c7b485b5035e2c4a024c221207640e481e804f1f2e03342b6903709f6127402285690b32012430e81830b6a3f1caf183671ed22ff40188f131f12087c29688e911ea09e442895652afa3ad20c1c221207640e481e804f1f2e03342b6903709f6127402285690aaa18740c18fc72bc63da4018834506ce2ff47c488dd073e0eb40ed821f11d10d9e08580490a2a432c07695d110710d1681c903d206e) (q (ReplayFast.packedGroup 6 0x57048ac8299005608e435893c32a311076874834c880733f43098d1e87b32c0c68e43b5a5aa2bca1bac6150c222cda1b9cae70672178c57b436dae9e2bc219cc33915ea0db457290fd06e50db60538ae506da1edc1b9caef2d822b9a1b6c33915e9029e1ff833915ca12eca2c8af5014e0db4962841d15e2200c574436da8b22b9419c83ff014e0db4c208aea86db180c20e8ae8814f203c57c80a70c12183c30a8aeb15d22aec354853d0c95029e57a8af90f8212ec37c8da908ca25fc1b6892330261a2434780a686731ec419c881a86db4b5456a933907b22b7219cc33915da175c573433986722be438887190f622b9426d881f0c6a18ec075975126ae2ba430784e286731c643a493e9129e0cbe96a800a865b2c742888b5486230aec9948d6a814f4f245784099a32a4f241158805056e116caf94025a6c21c5c05384cd004a03cc16e92cf098a1c7c275400780820a141b8865d1336215c436800701310c160498b408607151401642f79ad659e444c42e5a67212f42ab42b1885a12fc305817f0eee1dcc3b3876d0eea5ac2156d1ab0d550a8e572847b15e10a0e19d82ab08865e841ca88cc83a3212c4ae8f90834f00740d39844827b4d7ca5a863c812733e42e78af880cf012c98e806719e5012e0338cf305aa07443f5804b012633b411485a715ce472c2c58ff881271fac6758557049e152425a873904e218ea025cae719d6012c2e48cec80971fac09e82830e72012c99f854901250a0e2ab87eb19d618ec13884b5104d07460e88ceb0c1a18145bc800505762c820e8c1d119f109c6b4d965883a3379c033c55300ce5d6c57381d119de1edc93887110f6e00140338749141e10fc141406799f20ab4675806703a233bc3a48ae7000a1c443db880f06c209c413982b119ea2f645bc8c090fba1f0437d860d02f20a8c219879921a238dc29a82630d120c14a8e8cd4856309cc67a8bd916f2302467887c10df610cc337427186c24cfc21b8c332bda5914039918d29e60ecc95683b480cf074467780670e924cfc14140678e221ec4156880f28d643f450783f107de062c4f182710056019a156c7af19de07460e88cf9129e0a763a48283868e09cc005427b949a18bc53688a284e709ec5ec41d199d609cc0e8828317b20a74156897f30ae285a156c27319d607441418bd9053a1a2c67887cf0d121c8437a864d0c82203c49185c519821c5c1588c090546286466a901b224a0ab416ac00515cd0ac615a8369087a1cfca1684b10de10a763458cf119d617cc37a8b79056225fc456829d0b8a3302158cb79263e30cc604429d8e2e1f3c3448721101e23c4491829d064e1d3460482b50e7e4ae44e586f108ee141466a429d8e2e1c84407840519aa131c4e5901b136e0a841318c0908660c0a141c5f30dea0a744a58947123642bc8e3988b30ae1efc2158282855b203c20c835b02f90a0e141861919d10a7639094310ea26094660871717b2335419384c7136e3022141cbd90f5a31020e8c1d119e909ce37a8ceb04e633d43e0879f0d220a0c4d2894b1236194c14e8c4104862f6214ec41906b63862141ccf50f821bd45028a0917b20cb4193832f05060a74620841906b6588c51d97cc853b1a443cf87c10e42090c3d68a110d8e16dc496815f094e42bcbe8884884e733aca35824f9982174c57341d18be61bd4390848d0d2209144bf89230c561d3a0dfc4a106e906467c281c31d9d063638581bf0ebd04f6385980112660a7495186351d82525a060c1970bd500be017863b0181016616a8058805f5f048b9841b243e04f41ff946b09b60744017818d03220ffc00282730b9e1dbc5bc4191800a31143e0872118f22df41a897b0831b00146278d13049e06340c8424f970e10c46414191b11625ec8628657190506365288ba2827b106c1ff921f28d6136c0e8802f027a10ac0c6988b13122cf43048b1a831b10ac19c8ad508860c4209ec0c109b60744a35841b243e00bc93892a3027a41cc3aa805f15ea2b9c1b68aee827b1e0c3bd8d6b029e051c65a82250279030626d802f0e9203041278fbf2ebe1c6440784cb0a4651f42dc9613055a15141588a0d031a3a149ef418dac2606440c642ad8ef649c20c8c1910cd619ec1b9424fa43e0014060975f049e5f040ce424f89b600bc90f8005045251f40318e3509b600bc90f800528fa018c11480c12ebe43ec95782f71fb1030626d802f05ca0304be0921f000a08a40028063033a001471a824f26be284c5bf418d899651f4b0986a9031a0ac415687472c2a0b849ef42e589b600bc0e8841b055e0d841fd90bf235a2e3c11489cf2fba215445985751e6e2b54166c0b515c90746be081d0849f38bc5058e34838f071c78c41d1849e2be2061c5370c861f2c480402f805e030a060caed2f82526a052c5c315cd00be263880f13061c64a35921f005e0294051917307fe106c060873d03a2100c16682e48807001456a86d7067226248c98b52867325ec8628add129a2b62172c41b07fe0b94188c31115750b96407841b005e067438c84c7014a030439e80a3014e487ca35874925461ad4758812b158d074638c880f005e131c052917301821cf405180a70836487ca35874915f2001416681d1033a42b495186b4859b59bc866912b146d07463ea89108187487c061841b055e454426187190186) (ReplayFast.packedGroup 6 0xa04081404f80663fac186811701ae059c02d87e10b461f4c02795590fe241040ad9085043a40ac44590bd0efa47fc0408ebc809f00cc7f5907921f63dc40aa821d009e223a08bc05b00663fac83281cb03a654247e5404fa0ce41e487d8f710062210c027810281af016c019838b2a124ba40a140cd8066160410440ad8a9a3dc2040c04900663c6c1f4953e80b700cc7f5906500b60196314905e80b7273c2aa804900663fac30e905f0c7a039c2b6905b008a12740328f710062055405688e900b6136c4738080815b00cc7f580651ee2055431e856d20b616640b3905f0c3a15548328279028e0334056977503be3ca4828800b073e0a1c82040cd80ca3dc4019863d0ad215b40248e531cfe242c43083e90a2a2dac08c8b98815b127402480331fd6419421e86311116136c46f8081aaee552c82a844d2d5d0196019863d0ade394c207404980920194019906520be18f427d856d20b5012603280330c724f4c01990db00923fac8329509087e3f2a024d0650092081478d84ff20bd0126019806509ee419482f863d09f613fc82d8f1b0cb254e410592ff09aa0122032c9cf010201949e9803320ca17dc2fe90db27da2cda040c06527a613dc0199065010217fc86d8aba810300cc8328b7f13d64d24bba406589ee00cc7f59065028e0194831862716fe5dd40ef81d30c2a41447e58b8f24ea347a032d0650ada416c27d905e809313dc066403380920194040803303f202b2019d05f20ca00cc78d84ff01ad00ce0198f711ca6254c0a281ad1f95035e03290631ee2056482f84a702c6089cb2c80ed01e2002c78d8ebd01ae414417e803f050e09f4081c2212081035e005839f075a40740ed82fb007d00ce83281411f96394c0198ebd12a63c6c0f480d7157500ce03280810aaa418c82f84a720ca18947b881411f9603f471d977302b200c407181492a9a136c9d1905b008a13ec06b8abb020607ac47b90510a620e7c3a49041022e00cc1678655200a21bc83341498102214c0a3810380ca418c82f84a70102155483286251ee20564905859502823f2c43596f901fa38ecbb9803102c62aec0f581e920a23c6c1cf80ed228e5e440818546828301948318f7102b200c482f84a720ca1894040855502c607e408592ad15760bd475e80e3028a0e2478d814103e6214c828920b0f1a0e7c2c882cf2ee505160fc8a3f217e49f20a0d05f01c6019483181590062129c8328625010215541c48f1b00fa07ccabd954f20a2136c82a839f059e2434a1c979082074104831828d052a0a6480e800b20ce5e4402180e1095644fa06bc147010102b67b88fcb20c641940ba818501590206032906320ca55047e5808128de05840878f710b7602b62a68430810355047e5806520c641940e581ff1e3602040248fcb1ee203f419893750b6a21fa032d06500ca187482f80ad2a823f2c2da80d7039607fc3e18f1b0102037427f861b0172208c42e8881030203f47b88ae51e72108486540d7a0ca02b4aa08fcb0b6a058ca378161005204340878f710b76394c675855120aa12cc70d8db90b5902b6032905f0c3a058c8328e530aaa16642b6905b093a13ec06b84dd001603a40a080ad020603c42df8a73053e4074833874d0cda14c4960847e8283419482f856d20b613ec0fc81ff0402051206bd06520be15b482d84fb01ae05040fc81ff028b25440c293d31f960cc49df4141828a4194032861d20be15542b6905b1ca602b408180d720a20bd47e581850b6a07ac5be40d7a08215b482d80650b32155482f861d02c641947298201015a3dc40ab814502060bd42df80d71f95040e75e826b2a4d035e13c806f1ca602b47b8803120ca13ec0d788652a4e415475e80d701d2037481594d91e35035e24e8045107623a446f84db2aa25aba03fc7f51365019658a80652a82058c0a481ff00fe4fcc7b8407fa7a23f2c07e8f1b0102072c8328ebd035a08b2032d5411f96058c8328e5302063dc40a0807f110a551c75e80291e3607a4032953f09ee140c52040659d7a3c6c06b8389035a009c42f885d00ca214482094d522060afc77c89dc80ff55047e581411d7a01fc0818f71035a03e483281cb03fe3c6c116c0d715da2ba42fb85ef068105060a0822c80cb00c41df815700ca1e3424c85a880cb410413f828705160a14167901d2056419c802806520a90bd607882f4889f12bc2d4438d895e1fdc3f783a31366116cabf42cfa0820a14167900487174f4c79a435f9ee2187413594fa861b039c82f42cfa082394c13f82870516407481590672ace0b3a019cf7100660904820914707160a14a80898d25c506a60d493af1f950c2e14f90670952417a16cc4af22f615b47d2855502e211948328e530b7e25dc75e80ed20be3c6cbb284ff2a7e217c43b8945081e3dc2110c3a32039027e1af838c80cb03e44f8845f052a394c07a86af20c6128c16c8f712ee6027c820816f073a0194828905b074a252448a8fcb1f4a156c0f182210b250b66357906301ea27c414a8e5302d2040c082810912da3e947e5893f20b6417c186830b0ab63c6c560844e813f1abc1df80210052117c14a87932ee6524416c905f1d7a08dc12f864d29220afc135809e891b0a54273447b8f9e1f6c2d64465a37e16a221fc1d3157510f60738a64886316d4675428f851e139a11cc4b30d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3440d86db23d201a4c1f831b0bca33a45bc8a1519f1029ebb48ae302065eec00680a7243e206c385811708324a8c4078aef15ce046c57c811d15ea02ac074411d8e42489cb3e842b07e61d5208dd21f001a206c385894f022d02ae1ac800d10361c2cbb4921f2f764a8c40787d307a241e498c840f0086294c8da903304ba44940118027077202ac33288bb0916045e1a383b50015043e35a8ffe821b18844e740efaed2273c08680ef15c504364e792a3243e5da4310935727c6042623a8ec68207003440d870b15e503ee4e782290c4103be310800d10365da490f86db26ae313430e93e30b72150c2368ec70bb103a63e99319081e41f2071d01f205e0bec78f405b82de016a06ec80d122d0366409830881af61041d440cd82a204e2063c1fd2421030653589e0817f14bc47f40b9882e1aaa04cc359013102b626080c081370af405f4083800a1042040c8150a3901fe1b2802702160e1203ec7cf0da501ae0b58eec80cb29ac4d3405b82e261aa02bd48b217e0c4a02ac6af0c69014e3bd8b46809f114c041404982da5792022c7850f1e15e2021c7d101d61ff201ac8130b761e24482403381da07fca26400980de576a003d69d0fa60f92001c003000e0c347f540078006001c029800120c600cc7d280351ee203ec0a690651fba5d94035887d11f6187c53e40078002418c0198fa5006a3dc407d8e53000e26ec4858fcb03963f74035887510d24dd2003c00120c600cc7d28ebd20ca3f7400381fb009e3f2a003c00300a60004831803500663e947b880fb1fba0d7c11440038002418c125800100663f74001800120c600cc7d280351ee203ec0a680070012011413c80490b2252cc4848869023e0dac0218f1902de164a021c1cb0086015a024c00120c600d405640438066010c7d24045800e000483180331f4a00d47b8814d006201042a6884880874194bb281e503e203b47e5960720a1002600380331f4a00d47b880fb006241043f1800120c600cc7d280351ee2053416797730b2204cc48340078002418c253905e8007000483180351ee2000c2a680331f4a00d44338f70800700040198fdc8003000c02180011fd60c3430e80331f4a00d47b8814d0136000401a90da80070114000c0430c3a00cc7d280351ee2053401880411ca605c482f906500065d940f281f101da3f2c8288a3f13762ff490a83151d7a09ac27b800b203a038c270800104fa23a482a849d0952416c833805512da410480289dd000d000e00180331f4a00d48368f70800700cc7d280351ee203ec0a680090092010c004822520ca417c0b880351ee2154482a84b300f2000c2f3833104d600140fd95932f763a5c78d82530d0e13fc672400382e2010c0048225006a3dc42a89055096601e413c906520be18740198fa5029a00c4020899b000607ec78d80dd09fe29bc4f78ebd20b6555cac9857309b60954474830b228d000e0b88043044a00d47b8855120aa12cc03c827920ca417c0198fa501f605347e585b50006416c10f8aea8013016c55d4003893a220c27d855d0012542c001405b82e200d4883826a80af00d4729890b0695012608e814b023d010e0198fa50092015c0218fea80af2744024c0331f4a00d47b88049096612bc82d94e120aa417c0198fa510f2238ca9690648093417c0198fa5006a3dc407d814d00620104024817122f616c42aa87e1026221ec43c88c300b6410402b83c7203a0a3c00580e9050e474424e905b13ca0b6202dc0331f4a00d47b8814d0062010426e87f70016419c07484a91539015e1b580331f4a00d47b8814d006201048209147091a002c074828723a255cc25490550472419a024cfeb0bba4192022cfeb00663e94021c1d920c900d60248fcb00ae41942da84210b760114021816900663e9472993f3296a103c67580292f7600d442d8ade80af0aa431a89ce809f079406c4049abc6010a022c0431ca64fcc08488612969010e7f5906500ca08240198fa51fd60c34021855529ee060c7e540439fd60c34104906502da00cc7d28feb1ca60494a7b840f00523f2c01a905b035224ea01ac4af08f66182019c033009e08240b3805b008616b408b804f01ae00cc7f58e53093212cc25784b720aa416c82f9067006a011407380812ad6056c0aa904100ae3dc2021c04f0092010c2d18cec8087045c02780d700b600cc7f58e5300fa0e8c3fb83d50fea0f4480e906701aa0e3487d80430502416c7b8849f0062289203ec7d30fc2045c02780d70092016c0198feb2082056c842902b00fa00343d990fb1ee20c3409094ed228e03f46b492e91f9501f602780d702ce00cc7f5906501de1df482f8f1b1d7a01f444e404f806620fa024c0331fd6419431189cf019a418c08b80d702ce016c02480331fd6013c25786590fc21f4c03f9559273e1fc4820905520be056c84284a10c6240ac26f877d1d7901fe066906300663fac186804f0cb2045c06b907921f63dc40aa821d111622348ff886900fe02e4229855120a902e69fc811700b60124a9c98610cc601ec06380b91e3501fe0198feb1ee2055483c87d3095e016c729802901f20434087957f02363dec03f8395228d013e066906320be416c24e804500663fac186811701ae059c02d8e53009e16b4af284b720aa419c01a80812ad6056c0aa90411ee20e9c42c40818516) (ReplayFast.packedGroup 6 0x7cc5b3402b800a08a4c258201023a40b4015842904020fb41f783dd003a1f4c002863501d619a43fa8a391cce3d24a9c823d046e0fac38d815509c63cb46a2411d845251d44f1946b0a8604740a0420192c2108a0ecc005001240b42df852a83933ab40e28f628387133c0014183a6f64e340e1800282b70abc0ad95ee83032874675415b807a57e40fe822901e2038611381710c6902e68a08ec91a6502068248675209500f6173945f1d363cf404082af278602e4070815b0b72584c3c4920f030610840ec853d0b4608dc12484e904d618ec0768ec70a3200f46e5415b855e02049e18d64823f153c6604037823e00dc0878d08823f339c087cd8f023e125438340e1821e0384157945f05ce0ddc1fa81c907f5043e157815a81c30abc05c810f01c2056e31b93c30102284c2cf410f85ce522c96892d707560a64b88410196022c3457d84f9160d0396c1688ae81c318d407040378c1e184401b40e181720abc373962707f502e6aee80b9055e04043c583f507f603840c08439148610ac3df878905da1bcc17382412f3a4f0c0408f3d28be002c07295e3040220541ee8ffd02b6081469d9823232a043a102cffd22d618342dc8d13147634320adcd3707d614ca072c003050e0dac1ee82bf01ca056c69a8ccd066a22c445c85e90829056e0ad836b055e1e2c1fa842b0f7e08148b58d3b145e28cc69486c70fbe53fc2c48d08840b08146938cc90bd22bba102c97f11260dac51d8a231a72287c1e586932c3508065c58b81170a29745c341818172038415781010f125e74a2f8815232a1ad4691904c81c30b9ca2f8395055e04043c583fb07ea5e7474d80e1053261fc35f92fb030207f481640e1857e517c157979d01720404173839503b608043ee80e084030abc040800302021e2c1fd984b290e18e45098b60820302e4173945f020208041ca90fb09590806173810101720abc9e180811e7a5a4c12681d906b620545338d612bc618e20ecc5c12c2617aa080c0b9055e5e7474d945f05ce0afc521839502021ad480880e19a46002c001904d1da23e1c0ec80e10386055c9d896b683b3000c1b78f8683a72d345a88d32830318e466340b9855e517c173837707ea5e7474d80b907420abc1bb83f5073a040205cc06b055e517c173837707f60fd405c81fd217e28fc0c041c983fa06b631a822883030abc9e18f3d1d36517c28c902d159609ac23784911dc502e6a2f82af0ca20b9c1bb83f507f60e7c03583a11cfe46b40c09149102a00344a48abb0036022c05c819a830339fc31b81808353072478c41a79daa3cfc76981d90f35060eb4681950b82515440a96130b7200b43c08789049a265c0c182291cfd060e29e818316422bfc59a4183a8aa2aec576961308e617ec7678f8523b6422a0c0ca1315d905ee0ce933b122505663c888451795055688d8f99250611ba0a9d4f91bdd053607082fd28a2027209cc4f50271052666186111a9104e67638cc31d7604e430386111ace45146a04141812e330403494b5026205c40a44131826205020a5cec709ea2b6c5828ad3048652d4004965904c2403480593771ebd05260a28ec709ea01a4951800500125964130800b187a04647458f5f058a2f520a2d3572aaa1c5c7cd41419f0607140d78ecd2b263f5a09cccc30c2618145c84037975e00dc5cb413389ba2c8cae58322815f44bcb0383fa803b04cc00e8cc1015e47d44df86a1274605142e88ceb029220042d285a30272050492f4149815e04cc00e8cc1028a174467589bf23ea1f3c1188149118a1c3c6018695029601c407a91ed0c7e1fd41cc8798829723143878e632d29052605786a10ec105163f5813319ed02be3f58133015e33da0a0c0f31d8d02be099801d198217446758145092a007c5938ddf161e0504344801d0266330425d85d119d64a7c24a8b2d003e2c8430787270f96190c38188071e761d8444b855f104a098c4bf88f1124a143405782ff15aa1ce419e833f064613a427688012a6657aa0a2c01f0e6e199c31a9613148a124a0a0c133003a125400f8b21253e2cb45938e3d161d04e616d8470826700743f5982c82631534c144121ae8a2d7a08fc2c915750476b5786348237008401387df0d0504260a394570009040e18a94f481d300bc20f40db8cc2000a066cb0b06e62d62055c34702a500962a4921b2b960092025c09719825f0404b8cc10e2e2084034804b083e01a4002804b033a203c05590fb296a466c48581d516f102ae0348005012e3304a358ceb0b92273c025817b033a1c5c41092a3101e46a47a68009205a5a740e288391d2a242c16e82e10b7e3bc40d3800b1f7a058c06d86bf06e23e347ed8c5b189e1a5c066409789b6025c38c80ab0bca03bcaab80f10152022407440ef8c760432074c223128102ae26d80970e324a8c410841b00d2001405596ab08e63b1a055c5e50ba649fc675409789b601a404b82170156025c10b848b012e085c8cd8069295102aeb17869f2351025e26d8289012e02ac074978b235103a6034869f1d4502ae26d9357254601a4002902d0211029e038806f01ea06f2034c069014e003440d870b2ed233342f28cf280d35da4053895b014e03bc30e800d10361b6cbdd84192ed2487cc1f91e900d202ac5ea8c711986334c7068b748157029c90f82892f761064077861d014e)) (q (ReplayFast.packedGroup 6 0x4b82007caf50dae2b543aa842b077e2bbc0c4962d001e032457841898dae2b54155842b06762334b2b82630d5a2bc2074c13301d205ee204818881d32be40998ad1077e02441e8875515ba0a9457a86d715aa10ac407809915e203a40bd8aee81931c9c3e0944b0fce11dc4b2893d0ce2098c8cc869b019105ee39386430f8220243cf87010d1a1ab49498cdb2896098c4b28477124a1a6c2808ae48267024421592d106b205bc0bd81ab2c460ad420c837f260a4fec0d6965901ea10740999329168a35920d6c17b001506ae048842b25a22c8c005417b812210ac9688af9077e0c940bd8ad5076a165c39783d11fee0aec8d2931d15ee089457a8aeb1e7244143ce85d119b62b8c3448b9482f70c9457c8091001a10ac1df962308320df40d58abb222230cc07683d102f637045798af715ca0c641d890bb1a4a2bd430a879d284906ae048842b2c4610641084189884a000a0bdc16f0e8a05ecb2c911101da45820bdc3690ddd0246048817b056a10ac0b781892cb24444b4e8c3301da0074579831f07621b8c3a2837315ca2b8c8ef91391e59062699f816f03f6062411283d50b4618d20c4c3db23aa5afa0bdcad515f202442cb82bb1fee3ce4575822508660d84215816f03122bdc1fb81fb222a07e40bd83d50b4600749f3857b0b9a43ca0c4cad50b2e3fdc575822515b210ac0b7975f16462b440d583db2a5e0a5c148916715de090c0d688a124e206220d6c0331ec23c020d5d46b0313286c571417b87b6475414887c6812302445478ad481232be40b78add01222bcc06d87390e165e243d8952f23aa1d6a064c2a315d1024656e80db15b2024420f9363000502463aa842b055600bc57183730192577cb758091056e14541318f3920ba2bc206dc42301b5055618c87c715a905369e991a88283042c0fc82f52a81001e0b78006825f169c36640bd817a2dd45bc85e5157503a6388978481ab1c5c0748820817b2de405e8b7f0bb62aea05ec0bd025e2e2c5bc80d516ee2e2440392c51706253c3ec93cb2f322d948e1842b16da2e140a08a6d26322da41a89321119217341e28b7d2be22dea0a0cb8916da26bc4d58b870c92099206ac12f27ba2e2a05ec0bd170a03540978b8a81ab1cd42a440bd96f202f45c5984101a902f69518b8128d62e1c5bc80bd16fa3b7c5bb86090d0104be05e8b7901ab2df42e78aba817b57c409780d516ee3b7caf880bc825f2de45b88b8881ab2dec30787c916f214dc38b946b170e1d5c3d080d5170a0914bea8b8112fa1edc476891d2f6e4be4b3187e5051611e455d40d5a8d62e1c93887b717020d4c1b38b82817b1344409871328fa4b2c8e989ad09e2584c042811308d6240c23495830566536a05bd82d01ca33da04ec38f148641ec0888709018100d60029659205a002411385bf0056499c01a809d000a40b49e792a3012e30a47a48ccc813b00d40158005205a0024b2c89e90ec21ed42f892a30d7500d69338005044e40b400485bf000e596401a4083a3d2359201ac5170106002c07680b7006a3cdc143826b0852136415f8267029a13844d4403581da02dc01a84d9013a071476e409d806a10a44d482bf001613fc1338287013902de0058ecb1cfa3b3c27f80b7006b00d400140b7850e10a426c82bf1d7e02760f980bc8107002c07680d521660f9c04180ff013a07a4743409d9dba06ac73e4083800a020c4d58003084610a41ee8361057e0fdc04e83ad0d6e120405b80ff9e9a071474a40b781fe126c0978875110206242da8e86813b02dc42f886310ba22dc428809d027306cc0d78e8a813b0a1c1c48f4d1de23a547e08157013a0bec3c68529066502de05b8ef11d2a3f0417d8a46816f126c09c81ab1dba15ac05b41399cfa5444755411f83d2079477240378fbe4dac1db402b800a40b400485bf00561f348eb9267105e4bfc9ef803709b209aa01bc3bb1ac900d6209803d081500ae002822701da40b400485bf0452001cb2c87d30056203c3d8946b0c8a0f944ea978921be258404b8f53086e51d47be83ed02823aca015d267000a08a4003902d001216fc01580350b3654241358a35040100d600281ac8057001411380ed205a00242df80072cb200ac3e98005045240b474386350b36141cac1813880571f4c002811f030a0d84b468429102613542de85bb0db6135c3c0854513aa00b411e83b8800f00ac002822701da40b400485bf07b6596401b8007224e1d4c01a880f102a1b8437588112d96102c28c85071c9d00de0028229205a3a1c0a0811f06c24ccc1fb839d02aa5a340c296ef28fa13542de85bb043e10a496384d70a8a00b44eb803682ab00141148e870282047c9998e87003a001431a86690b36293c4484141a3ae437c93f984f0c6a4cb40758506823f108c20582ca8057001401581d9045200241ed87d30c6a047607587f502f500ae002800907b608a40ec820107da4bfc1f783f107ba612cb2c8227003a1f4c3f080ed01aa40b42df811d085200ac2f687f50f661fcc12f8e8105d61eac1d88475094a1874002800b0712047c2bd81412182081c194854f0bc1050600283eb18de4aac83984331755047e08f800a80570764002965900120f6c81685bf044e03b4015411f82aa4dec86082070282047a0aac3eb255630920a0c00b26f64e342b18ec92182081c26f854f1e5e) (q (ReplayFast.packedGroup 6 0x3dc3e280250b1604b43d187e912ca248c4ae88f9028a17ec11d853715ba20341a88e6903a105162fd874915ce43d43ec836108765d5ca828ad115ca0a8c51486fb076a1012096c145012e009457487c50b0e03dc06e8093212a052c572812d288e1edc577414b901e1d048658545233a0f22096c025212a2b9c57485fb0f8a161c3ec83bf0f462b94292944725422bbc578873b2f2a092c4648929054218cc09691a311f225743f28689081a5bea096c12d03ae073433c927315b90516012936681ef025c579809301ee024c39a80dd012e1f8401294410b4e1f644a7914515aa2b9405a90a90e6a063479940f78fc251042c540dd812e2aea058c025234d025e01282290fc2176c2e485df004a33ac66095f100c1024e04985db0095024e57c80bd0126025c300836b004a08a4267841f01622b444e38adc816308647f34097817a009411485750f4602f430080930eaa4cf44bd90c515ba0d4438c949b15ce025c1ff8820812f1f043bc83e30a6a05d42eb90d715c5024e05e8025045215d404b80bd0c021f045738aeb01ba25f448e80f723d62ba434487290f6e2bbc348868d15e6024c57880b105822b9207bc0250fc2155409740dda64a477404940978b66019e2e1806681272b546198af080b70094576402f868a0e7c22440258c6a00bc938877b004a18ec8eb92a302e203dc417883301e259d4a5b8573096658ec2d6402f804a00bcba99788805f00949ee92a3005e009431d91d70c6a4b140e986b511a25d440b88069308205449f68abb205a503cb2c82270b5a03b493a976b237a2b5497286d50dca052c17282eb15ba0de40bf847c80b30dcc660402f805e5114012402f804a61040a28d11004a253c95180253082016c017921f000a067402c92c5027a1ad48d496871d6100be02d8069005d016e0129841028a0b944a7821a80b30094c20827b01b900be20f81c2804b09540d191730126025c034805b254614e40e287c1048a2b64577802f08362b44012824315e618d42c086c6805f2b64407841f15ba00bc02c898b15e6259c4be821315ca2b5421797fa848b173c02d41c580b6025c2e78af48347016c12781a30b9e2b8a0d1c05b0b96093a049c09300b505162e7804a812f51ac0a2809715c5051604b8ae70b96016a04bd46b00b616cc04b884681ab035403c4133844a1e9406ac0b3002100964079173096a0094518405b8c76035402d81c5254640b40998cc50e2e0514264413387be2baa098c7d313bd035602d8ceb038a155c0ce921f254604c48b980d515d628c4200854905ba59d43b0955d005204a42258c450a5e068c08c8f468263016c09840d580d2016c68880d502632bac04b8cc480b7016c38597e500ab18ec4f480551e75016e12481c52f820914034805b026204f4245962f24fd04c602d92a32f8209140348abb15ce04c45798ae304c2433426889630c725f9435395090daa149c5778ae908c6184c7d48ff103ae41a2098d6ef04c22bca02dd27f048a4a8cbe0902d00d252d423a813115ce4d5c02d81710295016e55d8009205a596c951805b0d7e04cc08b93c903a5016e03487b1309e437c06e86d50d4e016c9fd916115aa0ed42198f6480b705bc02d413180d2012c01a81710261016e87f805a848b5f04034824515b2025c61e4245af821c6440d87812196208420d83ff309e091405e825d0f82097c130c37315c5091695197c10e32206c3c090cb1042106c1ff984f017a09743e0825f15c62b743aa8af315de0914572425f812e31c42778cbe84bb2bd404b8cce848b190437f8615048a4c8a12ac04b15cd092e40787172c15092657c80972f82334a122c2a704262b520e2d2a3101e092412597c10d82258c03483ff083e115c93f800500be091438c81c502ea2c345a783512fca2c7c19c86ff0c8212e43718b5b2756276c1418ad50e624372125cd17049309243608069000a2baa124c069000a2bac00292a3101e5f044b18ad915ba2b8c1ff8457083e49fc1a88aef0f0220640ba86410dfe432c2dc8ae5067212e4371872d15e652fc9d582a713b60a0c56a4245800a2b72120c749068e0cba11ec163006d08e615d82208223044406b422d8c26183467d4223839e27242dc42218cee001479c4145aaaa3a740a2421f843e0f4c6cd89ff1b59087e5df83bd1795008601380211292125a10ec4cb0e36028c2784211a05a002435e41118f2e0d8c088862c826704cc84385511f0104ce2a68132841703b45fe8ea0841308246f18ffc841307c40ef8f928267152c7bb40dd80d2258206bc7df0889004e099894f017a037460c80131a2a268406b4013885a0a9c67b817f27ba339415896990e96004a06ec133017a03744a782090dee61b467582b127ba3352104cc0d0b9a302206ec6f7129e20dc0c291e913420e6c2158175097243e43fd92b312d61dd41a880dd17fd04ce6428c750b9a31e4af885e318e1038e09980e2840b0d6c72442018dca1b542be82ec83b315a443041c58f02432c18241b9a96a1e1a0a8cb0106e62cea09ac151026906ce2fc85fd183900b626b802c835f5eac90441ad8372000a0d5c1f90a7d06261ad8a2107f504ce7b08f0905f23c42008c01101d30f341e7807881934bdc57640918812000a007c16f01220d6457c81330eaa0f4411280e9243e032457a8af70f3a003a064c9870d66) (ReplayFast.packedGroup 6 0x43144de8ad912fa23b457380b70fa61f7457a82a3195902de40980c1043a011a058c71b10264b2cb7787892caa0304023405b909a0912021c2451456204c122804300b61d142688ae7022223f4c18405b95e6050c57c824515ba2b94130917512f620f4ac78ad900b62b449b88ae680b745d44bf893d30222bc471e98910255010e02180b100b602da058c14315ea2be4572860f22ea25f44768ae72f7a16140584143828651145794143848a4fb455d855515ba08ec37b829515da253c56a93dd02962b941308611056202d457592c513720a8c795412bad6a2bba06dc9a126cd00e637e86f722121614344898716965c6458b90d70c1e00e43c48a611691010e3e98111003a2b7406d8231001a00b498c835907a2010c533405bae921c3439b805b0dbe1b22090c1211659045e10189cf044a050c4e2810704f25c54095811684074ca4a504143a652527c0a141a995ea408c061412f83aa0fb40d4412b8f6a0d2444b4123855a4a2c1fe410782fe0a3c00140a385660584001409f94aa4b42027c62506ad012602480f100e205a487b85ad08421f4caf185bb025e48ac12f404982d20b2ca68861d0092168c27495e304061a7409594cd08424fccade84db25960f5c1bd80a30052041c04f8e1b1dce0b3c7a7804f00121fb46b581230396427c7ec8f0f1e5a3fec79b4203a9a201249f980290b4613a40b49127296a041c10195e3084216ec12f4203884213d491582571196119a0ffcfd91f5e078479b404980920b2c16a968f0842013c16c8ae51e5a07ec2dd813882475a3c0b4820303fe07eca9a94c52b0a048c2dd82f700160dac1bf8fd91f5e412c3749072809f12bc0278493091e1b2c7618f27265a1cf44ed42d99d86145216ac049059613d49b440af86b202ba165c321246a578c16542cf90221f3420742cb8c3a1f0a054c37f000d022607f91a901e202a404485bd04bd0ad636c86ed05d10ab615a92d2814b0294576423384661a8c21a4173896e05cc03c421f86b60ab2023c8130606011a012c025043d05660128158816f009405b4083804a020a087c025021d0b260128d8e812300940484121804a048206dc02501b5039601280e4858b009419640cd804a033215ec02507b10ade0128886856700941cd42a9804a1222152c0250f210a8601287ba853300942034295804a2a62147c02508250a3601292ee851700949304289804a381a091c02502450a0e01292d8850300941fb427f804a136213ec025306d09ee0128ade84f300941fc4267804a3582132c02524c9097e0128d6484bb00949164255804a1092127c02519a1092e0128c188493009459a4245804a2bda121c0251bad08660128d2e842f009467241d7804a341a0e9c0251a7907460128d7a839b009469a41c5804a31420e1c02519ed070601287bc82c30094211413b8e0e0dd458f40a583960292075c39f02c24b32016c3d1038209340e192cd082e07140d189f901d604ec94f802c82771f4c0069249283100b6012844b12ea00b446740eb838207141ac813b2452110c07541c5838a4c62016c45d0a8a00b20e2c1c107a2070c96682d70b4216a20e1c1c1070e298a0e0d31907a20d641c887d302da113c4df81c1024a4f4c41a41c187a20d641c8816d0fa6103c370870f0eba16a2075c3590fa60f441dc800d00263b5c7578733137e1ffc07592cd05ae56fa0d1c0251026233a075c4af2821030e0128d3880270d8cb8140018c6a5104000979324ba49d410b81a3038257f2000c0010b3246f43eb88110f4a110409780f7022203ac74b80c280030094000859b00260ffcafe40018002070607583ed266503ae10b944124ea4974bc980eb034732046888ce1182a1d0c22380bc81d70094075843b088e004a0c6c351100e25f44bd8955107a1b0a0bfc025085105ee0128d7e82a317541f0414ba6aa18fa0a2c361086e0eda09cc02530e104c60128d14825f04f49f9800d116903fe09c80fe825b14542b6801a82332bec1b98b18810b02141f6803c822300940bd405b89a2016a07bc025000a108c0e080028157009405540df82962f4a06ec5c9139d030e1298b3e81830d744fb40b180722bc2052c5ff01bd018603089ce812708a44f6406982ce04c2025c59715f10096025802500d22b641718c4680b716f42dc85450181012e02d804b0126009468d8d3b014a2bd2025d2a3009502961b58005045215d405e404b8fd60dac3d8880f139a012a033c4030bf61804684404b804a0dac033800504521ec4938836b000a02f405282191eb2046402540a5804a507a049c05b004a475c57a85651a35019ea3580252129016e1b580250126001402d80a5139e2b74b82806715d502961b58093000a0094576836b0f46024c02d835105aa203400295e1014a1f5c8e1800515e609842e195f115d50296af0802507022b9457485f701860db202dc093004a0dac0028aed2936016c1b58093000a0294af89090814b016c1b58093000a2be4049836b000a009457487e1025d016e1b58093000a016a04bc1112cb9024e01289cf025a03dc04b8093028a03740588097014a35520a5c327180102c6049812d0162037404b80f7029617fc92e8ae482971d240a58aeb004a57c492e851f1fe9052e0128228816303742fa80b0828b57c492e8260825b025c574809715ce1f84049809701ba)))) (q (q (ReplayFast.packedGroup 6 0x403c029800b05f208ca029c00500a602dc3ee816511dd02de15c809e80a71dec0b28052813f2d3412590a6807b105c01e809f016e57acb2c8169148502de20b815b0079021614a81bc807b00f420b82af2d2644bc90a9151017a006c1cf93d3148500f61578417225e5a4c042803d217e454405b94db017a03ac00d4161a5360582073d2ed03ea2294073849d24450c7e150803885ef0bdc33f873d054d0c762b18224863742ac112431982c600d218ac1e903de3e2a140d07303ce3cda090c171006903de3b2812081bf02f407b831508720a0406f800a862b110c05e4311934200e207bc3dd022102ce3a480b2815f02bc07b406580ca03da101c20301ed02ae3a480aa805b00b407b41198e920462186c7492d0d086e3a4821a84231d2410841bd837a03da02ac05501ed04063a4810081731d2405c409d813a03da00ec01d01ed029e05380f6819b1d24066430b8e92596a184d7a101ed0ade15b80f6860722a407b42ff8e920d5200cc01901ed036606c80f6809b1d240264213842603da10ac21501ed0bf63a496c885ef1ea407b42f58f6a03da178c7491ef90ba678e80f685cf27a407b42e58e9230a2171c9f501ed0b764f980f685b71d24c2e42d98cce03da16ac9bf01ed0b3e34c80f68597233407b42c9968a03da161c7492c010ae63a4964085674a7c07b42b192ce03da132c74904c90ab692780f6854f1d2435e42a38e7203da14fc73701ed0a6e39980f6852b1c3c07b42938e1203da148c7490e8d0a063a4834684fb0d0c07b426f867603da134c7490d7d092e3a486b484871d7c07b423d8eb203da112c76101ed087e25384ab21410176968805c843b50a412541fb9776508a0f6c43b03bb0d8414041d18a4a17fc284401186b200420e6c0e51459031622180c4816f105c05b41b9882e087a010c8130041067e7fb822283130cdc134416b82d608720b0c1cb140d03de0b08cf281670d64006881301ee41e43e989f907a24c6422588d30772151425b840f2d9a02cc98186b882c32bcc2f381cc805f072c017928b00360e7c7f1904b03ba3c5a0a5c1cb0371034606881d4821f0dc477f40f581ea0a4a084c00d01ef1f4ca0c931903b229a2015c59b005618e2062c61d000a0a641ac919f021222548cc800f018a09bc289895681d3121c4559208815f1ed4bce409babae0ffc485832a812b485401e406980d24c62041d0731e6e07b47d7400180024f2a02dc495021e07442f28242801f08f40b88095001e026c057805b01d200242df8f3d2506020c024826b007103a611e809b00b6089407480f680b718742cc805b205902be04d823d0c3a03d40cf95eb0b32016a04dc00f012a08f40ad82af01ea067c2d180af2975003e11e81610b46003c11283d4801f026c11e809503f6105c003800f029605842d184dd055e166c1df960315760d8413e827f031204ecb77889884fb1d841ee87ef07fa41cc2b183eb023907ee0b087f507a2115a0b0c095047a18740b8816101ea067c8ea8599082e00e414c95ea82c3025411e817102c24dfc1ed841703f609f407f8279044e06744d0929a84f3187413c87a484fb1874a0786b104f3166414c41fb807226840b9c27d15cd05861e68291012a001c0b082af001210e48bb81fb02a9052e04a84b70d5e1fdc14f866905e205cc1be8f9904024eac94188310d7e1f7438a82eb0dda4c4204dc171013603d48e4409b813608f40a4d3cb000210ec01c409b847a4f2c0008811012a18740b8803501360034883892704025fa204ac279012903c63098148812b044404a829702e20f6c1be823d0c3a42fc59180f1057610e43d280e50b420a8a078c095052e05c41ed837d044e40b4078881506b200342d689a10fbe14b445e960512920a6a04ac23d02e20a542cd85990fbe052c1cb839d0222205421c82b913220024b01969d0b7e00344d0895f0586143c28983ed012a097a0a5c295022208f43ef85990b3605c440a82bb06c25a74883814b001a26844af89492bda0a6e0cd84f31e96020a14ac279052a0a6c21c811085374a6c8884295852a03d40cf829b069a2c8cb39961d2bd61aa412f4295852a55643b04295847a09e40b8861d052a0a647414295847a09e414a82a380164f2c8168039076a003cbd7831120e50a560b885ac84f30f44083425783e23b2211ec22923e65d541e882bb01ed08c637086ed0639087614b83828413063c6c18492840703d407687a880cb14f434a80d9216e1f7c0458709038201920f0c2c913420092015c007047a00aa0d0c08b0336042c0c6c2091401062679b8fd903c241da0a5c1a10501050e3ef92370a82042c08d895f138504ae30e800513420a62072c2bb0531030612a895f02fd02de157881510c20624126851281630034493839d0a75016e14c803980722ba2021c295139d00e60a18add048a2be40218ad5007224e4568403995ba050c0218ad5150a0a9c57c87c9048a155401c8f390c1e2b9457387a70a6e2ecc4bd818d218a2b642f18ae328fa584c0ba97cf016100e612280e500b62bac0218ad515ba09140a18af90f923c944bd90c5137a2b6441e897d123a23b454280b71256404c8fb86f702ea2bbc57996ef1d4a2b9c01c8af4816f584c0218ad515ba09140a18af90f923c944bd90c5137a2b641ff80b100862b5456e824502862be43e48f2512f6) (ReplayFast.packedGroup 6 0x17c01e8ad90076005c025843700a602f41ee80891016008ca5e839f01a1008e1b082af07f616cc21b80bd102a0f7403f890b2286034c1848023044a28f4394892f089101fe03f8ef081132b642d9969d23ce08a4778813d00ff0afca498edd1e0603f417082d71cfa126c0059619109e061a017c04b086e017c56a803d15b2005c02980bd07da2e3c017969d3096000c57280b51dba0dbc78b402f807a52a40258017086e2e3c1f6805f15aa00f456c8053017a00bc001836f059a3b72036c48b21f604ba02fc361007a0abc03683fb032a01fc01e805f024218d2036c03d00a6012c21b801704fe0224a3e806c8113023c05e405f802e012c21b979900a602f401e822900be024c001403baf32014c05e803d007608a404480950006017e02f85750551025601d803d0112014c1148017009610dc05e809384fe023e40591a8811300ecbcc8017009610dc525842b00a602f456a8aed014a098457c8969211e0a444bf88ad11e22b9405a81d10a4a1b44362850b060e197c23b82630d121a1203fc12921b500ee00b8053017a00f401d947d02960224130403bac26005c025843700a602f41f68b8f032a02b401d807b0c72025c00d407b861a056a01dc781259645540e04017807613448f482af00760b8c00b804b086e014c01e806f061a056c13f96ee80df02f431c87b902c101b601a816900da02249d083ed04d500ee00b82af102a00ec02a82dc8077012c21b842b2f32014c01d8af900de0c340ad81a907fe297c122403b809610dc02980bd06c200f440a806f2d3a00d4186806d02c6056c972807b04220bf43ee873d1d821c541dc808f0076145203dcec9215a07949d9406f8c76005a033cffd1c6a4b940d64017802e014c1148060802f019c1b082af07f6014c114806f002e331a037d0b7055e2054158826680cf014c114804b017a00f41f6800300ba017c0968a1280bf0af4576405d87da2054485809480975e6402980bd06c200f4157881507fa012c02e82f300be01ec1148093031a242c04592972b7643ec085923b033601c403782ad036e019c16082a680f7017c02e82f306c20abc1fe8053017a01ec04f87df1d8201fc06188a70335030e04f90cd00bd027e03d8361055e0ff4029809f2a1218e204fc07b00a6063405e407b80be0174179804b06c2014c01e969d001200d40b183b706261e24865964a80bf00f402997990096017405e805f00f61b3c21990728127024c05e407b817a0d84179812313da1f7cb4e8035027e0eda02fd79903a65e6430b804a80bb012c02e821d00960abc86183ff2f32014c05e803d1866017c28d85d500f6027c3398213136a02de30a8cd8813f146c61980bd056e073c2c78da712e625c44b5893d123a42bc04f87c12faa5e7c367882d19bd027e6968ce30c2a477203dc03d00be146c0298c3306c20abc1fe90c307fe02f440a874500f606540cb82b7139225e42c78dd905a60b447a1897312d65874131893d215e618c69289590ac2340203dc74500a602f4025805f0baa00f428d8c33055e430c1ff836107fa19cc10989b5028608b202fc04b102a017c4c1807b0ba6093a03dc05f0e8a014c61982af218602f440a807b026227244bc8dd905a20ec4144824b20ea429c0ef81f11ffe00cc7d8407b855e0b8c098405faf32014c01e805f042630cc09881cf0186369c05e81c5042e08643d186151b521a3c4bf897d1c7a24f448e882903ad017e02585cf03850176bcc805d03a65e64722804a80bb5e6460d80530445012e15790c307fe0d841fe979900a601740cb805f0096088c56a404b85e6012c06982e315f2091452f8af480bf0174bcc803d055e0d841fe8053017a0d844f6969d00be012c0cf8ad480bf27b4c258ad920e63c847b9904503de0dc47d3900701ea55040aa831d0cb6035a02ec05306c20abc1fe91832f3200f402e969d205a017c0458a3f27f600cc1048171031e226422c8ae880bf014c02e8009007a5a741b082af07fa57b4bcc82bf00be03d4aa08155016e0504085814f033601ec04f40b79d82601c13b409f8016412c8398f371d9e0a1c607405f817a0edc3ef88990105017602980bd13da014c1b082af07fa068405e405389ca0abc8bb817522a20ffc01e800508720aec7e7805305ae017456a965715f22bd45788ae91f9e2bac12282af22a20ffc21c85d109fa2b8c16482ca80bb00f4002877100be0174574405f807a088202ecaf90e5e03ac36282450a361d8a029c03d000a0aec3b882af22ee05d48a883ff08723f3c02f805304c602dc04f805d01c62ba40808725019d040618184b915f203ae397882512f6462c07540e38ee21c74071829f05362ba4182882512fe25ec49e918b107a0b1428d88170d8a03aea3b8aea81c71c743b880cf95f220944bd883d1e0a091204fc053016e098c1579177031605d48a883ff007a001421c82bb1f9e017cb0e8275019e038c04f871d054603ac080889f15f104064bf897b127a20f478282c481d734141248e9f166d027e1578723262654d418482eb0e2a027a071c26f061e0dcc39181011985033e0c591630e8a134c16f8704816f00f47e7823880a700f415d8fcf04424694157917703160d8411f803d0872454440a83dd00a60a5416582cf00ba02dc13e80cf204a41cc1808f36816f0b2c18494c501c5014e0e5902520e6)) (q (ReplayFast.packedGroup 6 0x16421583ff19862c343d3860f105500ce0418b251e4207bc7d34021802218ec00f8025000255040198021001240b401c95e3006d00e6018863a806f0444051835900021144904825904d219f40518359017a112cb6686cf1491008600880250c760004019803700725aac05e902d003e18ecaab93cb2bc611b476380211e8900de051800108a218ecb5592cb0f1215140238e85205a3d2a019c011004a005c01992cb039e02ac14e85e7048100ce00880250c76007c13080170616002c0cf80ab0bd20bc2008c63b134200544d095f1003e00449c24023a596109c4e984f4804303c4661401fa7ba007c01d80370042008c019806f007a0c3400595e3017a06a4225801707da041c17f852104e64b340079786807b0084011801f006e00ec037830d0066550451f80bd001240b417b803c803f1d1401d8037017a008c01984d1003e01c403a80771b163aa453893350efe18dcb2c80c7007b4ecc12b8562803f1d1401b8021004600cc40996132196067c2a280a330be06641a7801f022100ee01089a1002900de01a8032804700cc01a80370c6e080c1138033006a008c0838033053e008401a8023006e18dcaf1807302de00ec032954101b20a4c04e83ed035d00ee0518255013900de0108033006a019416c857102e218ea01ac12b03260c440514033a16e0004012c12b1fee00e2010c63b004a028c4d080390256008400040258d4a0004012819509a2584c86590cd2b3e16bc3c087890ff200c401940258b36584c0124033834a051451f4021aa820004af1800d270a454c26888130fa627e4a0c92850042150c1f6828330be0094b92844b05560692018c00f0c6900be05187d31ea6051413f807a804b05c49fd8a3880470a5406c401f85561cfcc0895f504564f24241818908aa09a200cc19d0001005601780a280230c64130400181de02f4000801503ca07a401180430022006408f86350b3607640184019803200540008043017a007ca3e83bb00b5007e012823b0c690066008801f003203bc004902d017a000400a81e503d2008c02180352cb20b9c01986350b7a00940ec8ee4806b058c7724033a58a085200fc01901de002481680bd000200540f281e90086007c01a80331dca03b402084e90c8d00ce006802300d1006605e8001002a03bc02180a300660acc00f80352d1a05fc00c813b0242001cad485ba806702f4000801503ca07a407780310066012a01ac2b3003e0092018c0a300125a7400b817f051e3b849fa8f1527a60c6412d8ed9021e2b62012c0bd0f2a08b40bc8d16802b00542c086350085005600a80ef001240b40118043017a428c274859b09ce03b401287ed0fe227540ff40259d92089200ad0a301de05c411380ed205a0024273800f0d62000401180bd050207fc01d93d3006a005c0bf82c6800300047ec4011808603bc07680e0800303bc81680090002058c2df965900664f4c021861d017a3bc41c48fd51e9a002c01e8e9503e613fc0188fd1073e0eb47e48fc103b6055c17d8015037e02ec01f8fbd1fa6217407f95b48003014c01b80ef001240b405e800101da3f7c7d98051004a053c0088ec10205014607780ed044e05c47d98fdf0046242c028857700be295cb564051817a01440ac400180a600040778043017a052401289a1027100963ca96ef0275000601180ef008602f402f947d02a2009400096b3030205ec308827a804b0d6400680bd054a00942b3863480bf097c24a83bb2dde078407b4053808602f405181ed0096014c00b813928fa4e1402dd6ef00b604ea029c17f051e0c54774404b81460d8499f81ed006e03bc00480ed2c064d540658227011a05c41fd817f002e1f4c1dc81031d8219dcad48040806f00dc0ee80a2806f03bc05e8ac12c0603b41138171006e0eccaeb93cb00460d64966920901d244a411b933f062e1e2412a8041022a0b4c269850680834e24105403d9faa0c6c0054023809638c4020803d1026204407780bd004640541528051845a3912011c81501461e3c05e9659044e03b40118e1103de3882025c03d102a204c40880ef017a21040bc81771ce6204c40a80bd045a185480a8c9b044e03b4793404181de02f40208e571c62079c0f18e1700663892020c0ef017a01040f581e903ca388c0198e12808303bc05e8e2d03e207cc71080331c2100f640a8813102202f45758af9017e1834718403582ce00d201dc167014600d600681d9075e277a017c017020d008e475800d0e560eb41184017807a014cbcc804b086e005c011802f0452018c7fe825d006a2bb42e38aea806b01040938066805f008c00b804b086e10acbcc8053017a00f4017817507da00d401d80510c1a02da028c03d00a65e640258437002e008c01783ed171e10ac0ba80350082612cad04041817a019c87d801a80770aa40014035817a2b540a78af915b22bd498f897d123a25fc478861d006a2b943e0931f1302222405a81f7008207d40ae931f12f6462c4bf88f115d6263c12284bf0b9a039ca3b8050806b1e8c3e087e915ca2bac4c7899307860f04073402f805e008c0b9402f8046005c02584372f32014c05e803d102a00bc01d803502c607fc0a880248077012c02980bd002e205401e8437005e05340ea402f9216479c09389b08047012c21b805f15aa005c02980bd059a0d84157802f07f6) (q (ReplayFast.packedGroup 6 0x14af6800b001e564c004800d0fa600c41b090bf250a09c4090800706320a3c0e483b904ee004c00a82d4802701f4858801d2ee609ca007c019001a1f4c0058005001e004c0458a952516007c0cd8113020a030473f400f800a00343e980190062002c21b90bf02fe0304a0c81cf27a6003a009c005003200c400580bd0046005c0a98012802f001400c80170061008e002801900624f4c00bc011001d005600582650bce09ca006c005001a0002009c12f14b5003e00280bd001e122c4398a5b034e0fb40e3400f80162a54245400d8c76003400983ed06c2001453586350242003c9668a670fbe0122009c013000a0044af6800d0c76002481680150c6a05c4273800f27f60ba41894015800a29ac18c80250c69004e008800d000a29ac0098015086e005c05e8639004a063200bc005001a00440098c330422002400582db2b2618d4a7b8f488027002c05585d50435002e0028013002e004c0058005006242fc011807b0039008e0028019002600c4157800b2bf2004402e802308c202f40368873038e069a011c0050032002c5358768802f005c0184019800a0002005c00b002e00140188013800a03ea005c00501f6004c0058005000200c41f69541082e001c7a9401380161f4c002800d000200441f686392a1204747a9400d800a00c2005c0050016028c006800107da00aa006d36700165b2c0068005045202f44f6818d121600141148934801b14f405183ed21ae07ea005c005082e268400c4005801618d4009800b0c3a039412a8299000a008c4308541001a051c00883590b32167409980d5041e009c90480b10142122a013c00b0c3a0a64002802310c215040a380e506b21664099801304aa0034170848a80470014009800b0c3a0a640728255001a051c1ac804500460e44145825304f2122a011c00b0c3a0a640a38045000a004c0728255001a003c70f81bb1c71003615f81470fbe15541ac800d06d6072c1c3837f006e5b94b9e8023008a05b42cc81250052009c07c876b08ce39747138e411c9639dc09b82850c9e21ec44d82468047103c4828638801700b415d8439000a16340168033004600b4bcc82bb087200140098417102a2794994811705b607e40059419051a02648b1804d046a3b22016c005021a4f8c01a802d22f64c62016c10d0026095400283590072121400283590026043401c803f04aa008c01687dd009a00d49f193d7139e068c9f6800b00760df4002836b0396020452781f9005d00ee3c4800d24123e649f289b3124e0e9410080ed27664c4c3e385191d92081c2ac81b3185500e6011810d005a1f74026803527c64f5c4e789e5002600141b58387015205a411791370b7e0204764938d01da002c7d5881d040e3cbc850815f043e52ac460402d83460434002800d120a00141ac8013021a00fc9f1825501fe07f40fc912906fa13747cc928303f5008e0868005002600e412a802d03fa0d64011825513ca4f8c01e8169226e16fc01d403d939e09544f293e3007a00febc1828a807b00ec8598e8728f2013a016c02d13ca4f8ca0c8213007e00ec89b959b007900ee14a803a807f5e0c2df803d82d203a2016c29513ca4f8c0a38163005a44dc2df803b85ea4394042403988724ca49b3403385760182011c0db0059004e00990db004600cc002835900260e3c9f184dd00720bd48a84039800a0d64009838f00660f3c1c9829727c616fc26e8023015e0442011c033000a0d640098393071e0a5c1e792850046044412c90db27c613742df82c3030500ce0028359002618d4002838f001e436a009c0130c3a0a64019811b27e618e2019c0130066187414c87df028e00dc207816d29ee1b643708125018a009c01c81cd0ed608f201cc0130c3a0a643ef840f29ee003c0da40338026187414c87df028e00dc072800506b2044443880331e6205f41e786d90dda011415a82ef01e625da019c0130066187414c87df028e00dc002835902d60734b728ed71d8209b431c94f70b06021a01bc577084215fa019c61d0532051c0028359001a072c1e89317041a570c0e696e500661daa01ac0db0009008e00285ab235a59940c980dd0435004e08680130dba454401182950121008e00986dd22a24f8c0b489e500f203b489b8ddd0db200d489b93e313ca16fc00283590ed2000c0488e65250e09a401181fd0355004e0b4803527a6004a01ac16927c627942df9137000a0f4403581112bc616aa009c1cb000a3cc40098033226e4f8c4f285bf00f20d64001803501be07f494382ed00460b943768768806b015c29f9315022100ce126823701be0eca009c0051e624f8c4f2807901da44dc2df8033002609443e980a680670014019843904863a6c088403385d214fa018c00100220672017c225001602e49d982070ab204d2012c1d92a11008e85681b12719008609c8245019200460088035030a0092008c63b205a004402a863523d205c400e85ac802300dc00880230042028c05981108023008c051800d0042004411d80391d4d008e31d803700220004aa0801f17fa02f4bcc802f0046555caf1803307da000c3678190804700dc00081950c7640b4008954100460082017c0370002065431d902d00225504010801f04c2008e9658789004600c4ac981b9005d00de008801f063e0a84bcc932928aa5ccc1b980cd0232) (ReplayFast.packedGroup 2 0x840008003000a001c11490da800300140038229001602f40bf8255102a0004141818d004a331a001c00b000605fc1bf8255000a0e1c1028007045202f400082830319000e0028001000a29ac9e98007045202f4001809b0035001e00c800f2bc6004400c800b000a0034535800702fe0a0c08440078032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33228 : (runProg 6 (evenMask 217) (s33228,get4 s33228 0) p33228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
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
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h91 h96 h104 h106 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33228 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3103 u128 128),Z7501,(R u1 Z4 1)⟩,⟨Z737,(R (R Z4426 u32 32) u96 96),Z737,Z737⟩,⟨Z1505,(R (R Z5222 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2411,Z5851,Z2411,Z2411⟩⟩,⟨⟨(R u1 Z186 1),Z3443,(R (R Z7805 u104 104) u111 111),(R u1 Z186 1)⟩,⟨(R u4 Z980 4),Z4610,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R (R Z5517 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2660,Z6734,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z401 1),Z3718,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1146,(R Z4841 u78 78),Z1146,Z1146⟩,⟨Z1988,(R (R Z5620 u32 32) u96 96),Z1988,Z1988⟩,⟨(R u53 Z2760 53),(R Z6956 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨Z1327,(R (R Z4985 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2242,(R Z5713 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2933 121),Z7165,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3208 u110 110) u128 128),(R (R Z7604 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z784 u32 32),(R (R Z4458 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1548 u96 96),Z5267,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2456 46),Z6172,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z257,Z3505,(R (R (R Z7842 u64 64) u104 104) u128 128),Z257⟩,⟨Z1023,Z4672,Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5542 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,Z6791,Z2697,Z2697⟩⟩,⟨⟨Z466,Z3754,Z466,Z466⟩,⟨Z1180,(R (R Z4859 u78 78) u106 106),Z1180,Z1180⟩,⟨Z2033,(R (R Z5638 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u53 Z2808 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4042 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1374 91),Z5008,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2278,Z5737,Z2278,Z2278⟩,⟨(R u57 Z2949 57),Z7252,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3341,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z864,Z4494,Z864,Z864⟩,⟨Z1595,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z316,Z3585,Z316,Z316⟩,⟨Z1077,(R (R Z4741 u78 78) u106 106),Z1077,Z1077⟩,⟨(R u53 Z1888 53),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),Z6856,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3803,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1221,(R Z4882 u78 78),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z5655,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u46 Z668 46),Z4114,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1409,Z5035,Z1409,Z1409⟩,⟨(R Z2347 u111 111),(R Z5766 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 Z3000 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3386,(R Z7760 u111 111),(R u68 Z162 68)⟩,⟨Z916,(R Z4554 u106 106),Z916,Z916⟩,⟨Z1720,(R Z5381 u106 106),Z1720,Z1720⟩,⟨Z2607,(R (R Z6650 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z346 4),Z3644,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1119,(R Z4825 u78 78),Z1119,Z1119⟩,⟨(R u46 Z1939 46),(R (R Z5604 u32 32) u96 96),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2743 117),Z6907,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3860,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4908 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,Z5680,Z2212,Z2212⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z716,Z4266,Z716,Z716⟩,⟨Z1469,(R (R Z5121 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2364 46),Z5795,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3052,(R (R Z7433 u64 64) u128 128),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3116 53) 57),(R Z7540 u104 104),(R u1 Z14 1)⟩,⟨Z745,(R (R (R Z4431 u32 32) u96 96) u106 106),Z745,Z745⟩,⟨Z1509,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1509,Z1509⟩,⟨Z2415,Z5866,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z208 65),Z3465,(R Z7815 u111 111),(R u65 Z208 65)⟩,⟨(R u4 Z989 4),Z4622,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,Z5521,Z1803,Z1803⟩,⟨Z2666,Z6746,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),Z3726,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1158,(R Z4846 u78 78),Z1158,Z1158⟩,⟨Z2001,(R (R Z5624 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u117 Z2780 117),(R Z6968 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z625,Z3963,Z625,Z625⟩,⟨Z1334,(R (R Z4989 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2250,Z5718,Z2250,Z2250⟩,⟨(R u121 Z2937 121),Z7173,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),(R (R Z7642 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4462 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5283,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2463,Z6236,Z2463,Z2463⟩⟩,⟨⟨(R Z276 u78 78),Z3534,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u53 Z1041 53),Z4690,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1837 4),(R Z5550 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2703,(R (R Z6805 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3760,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1189,(R (R Z4865 u78 78) u106 106),Z1189,Z1189⟩,⟨Z2042,(R (R Z5642 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u53 Z2818 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u46 Z656 46),Z4066,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u91 Z1379 91),(R Z5012 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2290 u106 106),Z5748,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2953 57),(R Z7269 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3355,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z891,(R Z4516 u106 106),Z891,Z891⟩,⟨Z1599,(R (R Z5346 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6509 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z327,Z3593,Z327,Z327⟩,⟨Z1093,(R Z4746 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1903 117),(R (R Z5592 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R (R Z6871 u104 104) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z541,Z3827,Z541,Z541⟩,⟨(R Z1232 u96 96),(R Z4889 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2138,Z5662,Z2138,Z2138⟩,⟨Z2859,(R Z7065 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u46 Z672 46),Z4142,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5053,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2352 46),(R Z5780 u106 106),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 Z3011 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3413,(R Z7773 u111 111),(R u68 Z166 68)⟩,⟨(R u91 Z948 91),(R Z4563 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1744,Z5394,Z1744,Z1744⟩,⟨Z2611,(R Z6677 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z353 4),Z3661,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1124,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z1969,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1969,Z1969⟩,⟨(R u117 Z2748 117),Z6922,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3868,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),(R (R Z4939 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5687,Z2219,Z2219⟩,⟨(R u57 Z2917 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z720,Z4291,Z720,Z720⟩,⟨Z1473,(R (R Z5125 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u46 Z2368 46),Z5813,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R Z3075 u64 64),Z7451,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3142 117) 121),Z7567,(R u65 Z20 65)⟩,⟨(R Z755 u111 111),(R (R Z4438 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1519,(R (R Z5241 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2419,Z6040,Z2419,Z2419⟩⟩,⟨⟨(R u65 Z218 65),Z3472,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z218 65)⟩,⟨(R u68 Z1004 68),Z4638,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1814,Z5528,Z1814,Z1814⟩,⟨Z2677,(R Z6776 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z430 65),Z3735,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1163,(R Z4850 u78 78),Z1163,Z1163⟩,⟨Z2022,(R (R Z5628 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u117 Z2784 117),(R Z6979 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z640,(R (R (R Z3998 u32 32) u78 78) u96 96),Z640,Z640⟩,⟨Z1338,Z4994,Z1338,Z1338⟩,⟨Z2264,Z5724,Z2264,Z2264⟩,⟨(R u121 Z2941 121),(R Z7199 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3259 u128 128),(R (R Z7659 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z811,(R (R Z4466 u32 32) u96 96),Z811,Z811⟩,⟨Z1569,Z5290,Z1569,Z1569⟩,⟨Z2472,(R Z6284 u111 111),Z2472,Z2472⟩⟩,⟨⟨Z289,Z3546,Z289,Z289⟩,⟨(R u117 Z1059 117),Z4718,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z5562,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2709,(R Z6823 u104 104),Z2709,Z2709⟩⟩,⟨⟨Z515,Z3778,Z515,Z515⟩,⟨(R Z1203 u32 32),(R Z4871 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,(R (R Z5646 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u53 Z2822 53),(R Z7028 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z660,Z4074,Z660,Z660⟩,⟨(R u91 Z1387 91),Z5021,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2294 u106 106),(R Z5757 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2973 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3373,(R (R Z7740 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z899,Z4524,Z899,Z899⟩,⟨(R u1 Z1666 1),(R (R Z5350 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,(R (R Z6566 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z332,Z3599,Z332,Z332⟩,⟨Z1104,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R Z4894 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2154 46),(R Z5666 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z708,Z4186,Z708,Z708⟩,⟨(R u91 Z1424 91),(R (R Z5075 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2356 46),(R Z5785 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z3028 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3420,(R Z7788 u111 111),(R u68 Z170 68)⟩,⟨Z956,(R Z4582 u106 106),Z956,Z956⟩,⟨(R Z1762 u106 106),(R (R Z5509 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z371 68),Z3684,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1128,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1128,Z1128⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z5612 u32 32) u96 96) u106 106),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2752 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3876,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1302,Z4977,Z1302,Z1302⟩,⟨Z2230,Z5698,Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z724,(R (R Z4370 u32 32) u96 96),Z724,Z724⟩,⟨Z1481,Z5129,Z1481,Z1481⟩,⟨Z2403,Z5822,Z2403,Z2403⟩,⟨Z3092,(R Z7465 u111 111),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3202,Z7586,(R u65 Z24 65)⟩,⟨Z762,(R (R Z4450 u32 32) u96 96),Z762,Z762⟩,⟨Z1533,(R (R Z5245 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2423,(R (R Z6098 u64 64) u128 128),Z2423,Z2423⟩⟩,⟨⟨Z249,Z3491,(R Z7835 u104 104),Z249⟩,⟨(R u68 Z1012 68),Z4652,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z5532 u106 106),Z1818,Z1818⟩,⟨Z2684,Z6782,Z2684,Z2684⟩⟩,⟨⟨Z459,Z3741,Z459,Z459⟩,⟨Z1176,(R Z4855 u78 78),Z1176,Z1176⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5634 u32 32) u96 96),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2788 117),(R Z6998 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4012 u78 78) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1369 91),(R Z5002 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2273,Z5729,Z2273,Z2273⟩,⟨(R u121 Z2945 121),(R Z7242 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3317,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z843 65),(R Z4474 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1591 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R Z6348 u64 64) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z303,Z3560,Z303,Z303⟩,⟨(R u117 Z1067 117),Z4732,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨Z2715,(R Z6845 u111 111),Z2715,Z2715⟩⟩,⟨⟨Z523,Z3786,Z523,Z523⟩,⟨Z1211,(R Z4876 u78 78),Z1211,Z1211⟩,⟨(R u57 Z2089 57),(R (R Z5650 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2836 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z664,Z4086,Z664,Z664⟩,⟨(R u91 Z1391 91),Z5028,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5761 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 Z2979 121),Z7305,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3380,(R Z7751 u111 111),(R u4 Z157 4)⟩,⟨Z908,Z4538,Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z5374 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,(R (R Z6600 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z339 4),Z3633,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1114,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1919,(R (R Z5600 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u117 Z2739 117),Z6891,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3841,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4899 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,(R Z5671 u106 106),Z2196,Z2196⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7081 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z712,(R (R Z4204 u32 32) u96 96),Z712,Z712⟩,⟨Z1436,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1436,Z1436⟩,⟨(R u46 Z2360 46),Z5789,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3427,(R Z7800 u111 111),(R u68 Z174 68)⟩,⟨Z970,Z4595,Z970,Z970⟩,⟨Z1771,(R (R Z5513 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2647,Z6716,Z2647,Z2647⟩⟩,⟨⟨Z387,Z3692,Z387,Z387⟩,⟨Z1134,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1134,Z1134⟩,⟨Z1978,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1978,Z1978⟩,⟨(R u53 Z2756 53),(R Z6940 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,⟨Z1317,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1317,Z1317⟩,⟨(R Z2238 u111 111),Z5705,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2929 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z732,Z4386,Z732,Z732⟩,⟨Z1497,(R Z5155 u106 106),Z1497,Z1497⟩,⟨Z2407,Z5834,Z2407,Z2407⟩,⟨(R Z3099 u128 128),(R Z7480 u111 111),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3104 u128 128),(R (R Z7511 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z739,(R (R Z4428 u32 32) u96 96),Z739,Z739⟩,⟨Z1506,Z5233,Z1506,Z1506⟩,⟨Z2412,Z5852,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z202 65),Z3445,(R Z7806 u104 104),(R u65 Z202 65)⟩,⟨(R u4 Z982 4),Z4614,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1797,(R (R Z5518 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2661,Z6740,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1151,(R Z4842 u78 78),Z1151,Z1151⟩,⟨Z1995,(R (R Z5621 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u53 Z2761 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,⟨Z1328,(R (R Z4986 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2243,(R Z5715 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2934 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3211,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u65 Z29 65)⟩,⟨Z791,(R (R Z4459 u32 32) u96 96),Z791,Z791⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5269 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2458 46),Z6200,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z264,Z3527,(R (R (R Z7847 u64 64) u111 111) u128 128),Z264⟩,⟨(R u53 Z1027 53),Z4674,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R Z5543 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,(R (R Z6792 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R Z487 u78 78),Z3756,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1181,(R (R Z4860 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2036,(R (R Z5639 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u53 Z2809 53),Z7009,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z653,(R Z4044 u78 78),Z653,Z653⟩,⟨(R u91 Z1375 91),Z5009,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2285,Z5740,Z2285,Z2285⟩,⟨(R u57 Z2950 57),(R Z7254 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3351,(R Z7702 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z882,Z4506,Z882,Z882⟩,⟨(R u91 Z1596 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6425 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z317,Z3586,Z317,Z317⟩,⟨Z1087,(R Z4742 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1891 53),(R (R Z5589 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),(R Z6860 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z532,Z3806,Z532,Z532⟩,⟨Z1224,(R Z4885 u78 78),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z5657,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),Z7053,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z669,Z4118,Z669,Z669⟩,⟨Z1410,Z5041,Z1410,Z1410⟩,⟨(R u46 Z2349 46),(R Z5767 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3001 57),(R Z7340 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3388,(R (R Z7762 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z917,(R Z4556 u106 106),Z917,Z917⟩,⟨Z1729,Z5391,Z1729,Z1729⟩,⟨Z2608,(R (R Z6652 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z347 4),Z3645,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1120,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨(R u46 Z1942 46),(R (R Z5605 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2744 117),(R Z6914 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3861,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4909,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2213,Z5683,Z2213,Z2213⟩,⟨(R (R Z2911 u104 104) u128 128),Z7108,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z717,Z4270,Z717,Z717⟩,⟨Z1470,(R (R Z5122 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u46 Z2365 46),Z5801,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3072,(R (R Z7443 u64 64) u128 128),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3122 53) 57),(R (R Z7545 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z748,(R (R (R Z4432 u32 32) u96 96) u106 106),Z748,Z748⟩,⟨Z1510,(R (R Z5238 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2416,Z5981,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z212 65),Z3469,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z212 65)⟩,⟨(R u4 Z990 4),Z4626,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R Z5522 u106 106),Z1805,Z1805⟩,⟨Z2667,(R (R Z6747 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3727,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1160,(R Z4847 u78 78),Z1160,Z1160⟩,⟨Z2002,(R (R Z5625 u32 32) u96 96),Z2002,Z2002⟩,⟨(R u117 Z2781 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z637,(R Z3974 u78 78),Z637,Z637⟩,⟨Z1335,(R (R Z4990 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2254,Z5721,Z2254,Z2254⟩,⟨(R u121 Z2938 121),Z7178,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3235 u64 64),(R (R Z7651 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4463 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,⟨(R u46 Z2465 46),Z6256,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R Z279 u78 78),Z3538,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1053 117),Z4692,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z5551,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,(R (R Z6817 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3763,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1192,(R (R Z4866 u78 78) u106 106),Z1192,Z1192⟩,⟨Z2044,(R (R Z5643 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R Z7019 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z657,(R (R Z4069 u32 32) u96 96),Z657,Z657⟩,⟨(R u91 Z1381 91),(R Z5017 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2291 u106 106),Z5751,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2954 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3357,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z894,Z4518,Z894,Z894⟩,⟨(R Z1603 u96 96),(R (R Z5347 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z328,Z3594,Z328,Z328⟩,⟨Z1098,(R Z4748 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1905 117),(R (R Z5593 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z546,Z3828,Z546,Z546⟩,⟨(R Z1233 u96 96),(R Z4890 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2147 46),(R Z5663 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2875,Z7066,Z2875,Z2875⟩⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,⟨(R Z1420 u32 32),Z5056,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2353 46),(R Z5781 u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3013 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3415,(R (R Z7775 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z950,(R Z4566 u106 106),Z950,Z950⟩,⟨Z1750,Z5406,Z1750,Z1750⟩,⟨Z2613,(R Z6678 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z361 68),Z3675,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1125,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5609 u32 32) u96 96) u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2749 117),Z6923,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3873,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1288,Z4941,Z1288,Z1288⟩,⟨Z2223,Z5693,Z2223,Z2223⟩,⟨(R u57 Z2918 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z721,Z4303,Z721,Z721⟩,⟨Z1475,(R (R Z5126 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u46 Z2370 46),Z5815,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3076,(R (R Z7452 u64 64) u128 128),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3148 117) 121),(R Z7575 u111 111),(R u65 Z21 65)⟩,⟨(R Z756 u111 111),(R (R Z4444 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1520,(R (R Z5242 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2420,Z6068,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z219 65),Z3475,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u65 Z219 65)⟩,⟨(R u68 Z1006 68),Z4642,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨Z2678,Z6777,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z431 65),Z3737,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1165,(R Z4851 u78 78),Z1165,Z1165⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5629 u32 32) u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2785 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z641,(R (R (R Z3999 u32 32) u78 78) u96 96),Z641,Z641⟩,⟨Z1339,Z4995,Z1339,Z1339⟩,⟨Z2266,Z5725,Z2266,Z2266⟩,⟨(R u121 Z2942 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3260 u111 111) u128 128),(R Z7661 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z4467 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1573,Z5303,Z1573,Z1573⟩,⟨(R Z2479 u64 64),Z6312,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z295,Z3547,Z295,Z295⟩,⟨(R u117 Z1062 117),Z4720,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),Z5563,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,(R Z6826 u111 111),Z2710,Z2710⟩⟩,⟨⟨(R Z517 u27 27),Z3780,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1205,(R Z4873 u78 78),Z1205,Z1205⟩,⟨Z2056,(R (R Z5647 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u117 Z2833 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u46 Z661 46),Z4078,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u91 Z1388 91),Z5022,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2295,(R Z5758 u106 106),Z2295,Z2295⟩,⟨(R u121 Z2974 121),Z7297,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3375,(R Z7745 u111 111),(R u4 Z154 4)⟩,⟨Z901,Z4526,Z901,Z901⟩,⟨(R u65 Z1689 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R (R Z6568 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨Z333,Z3610,Z333,Z333⟩,⟨Z1107,(R Z4756 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6884,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1253 57),(R Z4895 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2160,(R Z5668 u106 106),Z2160,Z2160⟩,⟨(R Z2883 u64 64),Z7072,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z709,(R (R Z4201 u32 32) u96 96),Z709,Z709⟩,⟨(R u91 Z1429 91),(R (R Z5102 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2357 46),(R Z5786 u106 106),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7376 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3422,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z171 68)⟩,⟨(R u91 Z958 91),(R Z4583 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1763 u106 106),(R (R Z5510 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,(R (R (R Z6708 u64 64) u111 111) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z372 68),Z3689,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1129,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2753,Z6934,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z592 68),Z3877,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1305,Z4978,Z1305,Z1305⟩,⟨Z2235,Z5699,Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z725,(R (R Z4372 u32 32) u96 96),Z725,Z725⟩,⟨Z1487,Z5136,Z1487,Z1487⟩,⟨Z2404,Z5828,Z2404,Z2404⟩,⟨Z3093,(R (R Z7467 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3205 u110 110) u128 128),(R (R Z7587 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),(R (R Z4454 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1535,(R (R Z5246 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2425,(R (R Z6100 u64 64) u128 128),Z2425,Z2425⟩⟩,⟨⟨Z250,Z3495,(R (R (R Z7836 u64 64) u104 104) u128 128),Z250⟩,⟨(R u68 Z1013 68),Z4663,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z5534,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,Z6783,Z2693,Z2693⟩⟩,⟨⟨Z461,Z3743,Z461,Z461⟩,⟨Z1177,(R Z4856 u78 78),Z1177,Z1177⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5635 u32 32) u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2789 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4014 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1370 91),Z5003,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2274,Z5730,Z2274,Z2274⟩,⟨Z2946,Z7246,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3325,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z845 65),Z4478,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1592 91),Z5328,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),Z6364,(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z304,Z3581,Z304,Z304⟩,⟨(R u117 Z1069 117),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z5582,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,Z6846,Z2716,Z2716⟩⟩,⟨⟨(R u91 Z525 91),Z3787,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1212,(R Z4879 u78 78),Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R (R Z5651 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z7038,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u46 Z665 46),Z4092,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u91 Z1392 91),Z5029,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5762 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u121 Z2981 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3382,(R (R Z7753 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z911,Z4542,Z911,Z911⟩,⟨(R u65 Z1700 65),(R Z5378 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R (R Z6626 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z340 4),Z3635,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1115,(R Z4787 u78 78),Z1115,Z1115⟩,⟨Z1924,(R (R Z5601 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z6898 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3854,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1268 121),(R Z4900 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z5672,Z2198,Z2198⟩,⟨(R Z2907 u128 128),Z7083,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z713,Z4228,Z713,Z713⟩,⟨(R Z1446 u96 96),(R (R Z5118 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u46 Z2361 46),Z5792,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u121 Z3039 121),(R (R Z7397 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨Z175,Z3428,Z7801,Z175⟩,⟨(R u4 Z973 4),Z4598,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R (R Z5514 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2649,Z6719,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3696,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1135,(R Z4838 u78 78),Z1135,Z1135⟩,⟨Z1982,(R (R Z5617 u32 32) u96 96),Z1982,Z1982⟩,⟨(R u53 Z2757 53),(R Z6943 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,⟨Z1319,(R (R Z4982 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2239,Z5707,Z2239,Z2239⟩,⟨(R u121 Z2930 121),(R Z7152 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z733,Z4408,Z733,Z733⟩,⟨Z1498,(R Z5156 u106 106),Z1498,Z1498⟩,⟨Z2408,Z5835,Z2408,Z2408⟩,⟨(R Z3100 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3105,(R (R Z7530 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z742,(R (R (R Z4429 u32 32) u96 96) u106 106),Z742,Z742⟩,⟨Z1507,(R (R Z5235 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2413,Z5855,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z206 65),Z3446,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z206 65)⟩,⟨(R u4 Z984 4),Z4616,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1799,(R (R Z5519 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2663,(R Z6742 u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z418 65),Z3721,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1153,(R Z4843 u78 78),Z1153,Z1153⟩,⟨Z1998,(R (R Z5622 u32 32) u96 96),Z1998,Z1998⟩,⟨(R u53 Z2762 53),Z6964,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z623,(R Z3935 u106 106),Z623,Z623⟩,⟨Z1330,(R (R Z4987 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2245,(R Z5716 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2935 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3232 u64 64),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u65 Z30 65)⟩,⟨Z793,(R (R Z4460 u32 32) u96 96),Z793,Z793⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5273 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2459,(R Z6224 u111 111),Z2459,Z2459⟩⟩,⟨⟨Z270,Z3530,(R (R Z7848 u64 64) u128 128),Z270⟩,⟨(R u53 Z1032 53),Z4683,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z5547 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,Z6795,Z2700,Z2700⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3757,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1182,(R (R Z4861 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2038,(R (R Z5640 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u53 Z2810 53),(R Z7010 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z654,(R Z4046 u78 78),Z654,Z654⟩,⟨(R u91 Z1376 91),Z5010,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2287,Z5745,Z2287,Z2287⟩,⟨(R u57 Z2951 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3352,(R (R Z7704 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z885,Z4510,Z885,Z885⟩,⟨(R u91 Z1597 91),(R (R Z5344 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z321,Z3589,Z321,Z321⟩,⟨Z1088,(R Z4743 u78 78),Z1088,Z1088⟩,⟨Z1893,(R (R Z5590 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u53 Z2724 53),Z6861,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3823,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1229 u96 96),(R Z4887 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z5659,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2848 117),Z7058,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u46 Z670 46),Z4120,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5046,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u46 Z2350 46),(R Z5770 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3002 57),Z7341,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3390,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u68 Z164 68)⟩,⟨(R Z938 u27 27),(R Z4558 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1734,Z5392,Z1734,Z1734⟩,⟨Z2609,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3647,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1122,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨Z1947,(R (R Z5606 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u117 Z2745 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3862,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4924 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2215,Z5685,Z2215,Z2215⟩,⟨(R u57 Z2914 57),Z7109,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z718,(R Z4275 u106 106),Z718,Z718⟩,⟨Z1471,(R (R Z5123 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u46 Z2366 46),Z5804,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R Z3073 u64 64),Z7448,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u53 Z3123 53) 57),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u1 Z17 1)⟩,⟨(R Z753 u111 111),(R (R Z4434 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1517,(R (R Z5239 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2417,(R (R Z6026 u64 64) u128 128),Z2417,Z2417⟩⟩,⟨⟨(R u65 Z213 65),Z3470,(R (R Z7817 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u68 Z999 68),Z4630,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1808,Z5523,Z1808,Z1808⟩,⟨Z2668,Z6749,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3729,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1161,(R Z4848 u78 78),Z1161,Z1161⟩,⟨Z2003,(R (R Z5626 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2782 117),Z6973,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z638,(R Z3987 u78 78),Z638,Z638⟩,⟨Z1336,Z4991,Z1336,Z1336⟩,⟨Z2256,Z5722,Z2256,Z2256⟩,⟨(R u121 Z2939 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3237,Z7655,(R u65 Z34 65)⟩,⟨(R Z809 u96 96),(R (R Z4464 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1567,Z5288,Z1567,Z1567⟩,⟨(R u46 Z2467 46),Z6260,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z280 u78 78),Z3540,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1056 117),Z4694,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5557,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,Z6819,Z2706,Z2706⟩⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,⟨Z1195,(R (R Z4867 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2052,(R (R Z5644 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u53 Z2820 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z658,(R (R Z4070 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1384 91),(R Z5019 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2292 u106 106),Z5752,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3359,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z895,Z4520,Z895,Z895⟩,⟨Z1659,(R (R Z5348 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2560,(R Z6557 u111 111),Z2560,Z2560⟩⟩,⟨⟨Z329,Z3595,Z329,Z329⟩,⟨Z1100,(R Z4749 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R (R Z5594 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3829,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1234 u96 96),(R Z4891 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2149 46),(R Z5664 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2878,(R (R Z7067 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z706,Z4154,Z706,Z706⟩,⟨(R u91 Z1422 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2354 46),(R Z5782 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3026 121),(R Z7364 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3417,(R (R Z7784 u104 104) u111 111),(R u68 Z168 68)⟩,⟨(R u91 Z952 91),(R Z4579 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1760 u106 106),Z5410,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R (R Z6686 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z365 68),Z3682,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1126,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z5610 u32 32) u96 96) u106 106),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2750 117),(R Z6929 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3874,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1290,(R (R Z4966 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2224,Z5695,Z2224,Z2224⟩,⟨(R u57 Z2920 57),(R Z7134 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z722,Z4306,Z722,Z722⟩,⟨Z1476,Z5127,Z1476,Z1476⟩,⟨(R u46 Z2372 46),Z5816,(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3086,(R Z7458 u111 111),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3149 117) 121),Z7576,(R u65 Z22 65)⟩,⟨(R Z757 u111 111),(R (R Z4446 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1521 u32 32),(R (R Z5243 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2421,(R Z6077 u104 104),Z2421,Z2421⟩⟩,⟨⟨Z225,Z3488,(R (R Z7832 u64 64) u128 128),Z225⟩,⟨(R u68 Z1008 68),Z4644,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,Z5530,Z1816,Z1816⟩,⟨Z2681,(R (R Z6778 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z436,Z3738,Z436,Z436⟩,⟨Z1172,(R Z4852 u78 78),Z1172,Z1172⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5630 u32 32) u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2786 117),Z6982,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z644,(R (R (R Z4000 u32 32) u78 78) u96 96),Z644,Z644⟩,⟨Z1340,Z5000,Z1340,Z1340⟩,⟨Z2267,Z5727,Z2267,Z2267⟩,⟨(R u121 Z2943 121),Z7227,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3261 u111 111) u128 128),(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z819 1),(R (R Z4468 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5305,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),(R Z6338 u111 111),(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z301,Z3548,Z301,Z301⟩,⟨(R u117 Z1064 117),Z4726,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),Z5564,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2713,(R (R Z6828 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R Z518 u27 27),Z3783,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1208 u32 32),(R Z4874 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2083,(R (R Z5648 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u117 Z2834 117),(R Z7034 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u46 Z662 46),Z4080,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u91 Z1389 91),Z5025,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2299 46),(R Z5759 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2976 121),Z7298,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3376,(R (R Z7747 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z903,Z4530,Z903,Z903⟩,⟨(R u65 Z1692 65),(R Z5353 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,(R Z6577 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨Z1110,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z6886,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1254 57),(R Z4896 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z5669 u106 106),Z2189,Z2189⟩,⟨Z2892,(R Z7079 u111 111),Z2892,Z2892⟩⟩,⟨⟨Z710,(R (R Z4202 u32 32) u96 96),Z710,Z710⟩,⟨(R u91 Z1430 91),(R (R Z5115 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2358 46),(R Z5787 u106 106),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 Z3036 121),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3424,(R (R Z7796 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u91 Z961 91),(R Z4586 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1764 u106 106),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2645,(R (R Z6710 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z377 68),Z3690,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1130,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1130,Z1130⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z5614 u32 32) u96 96) u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2754 53),Z6935,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z599,Z3879,Z599,Z599⟩,⟨Z1315,(R (R Z4979 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2236 u111 111),Z5700,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2927 57),(R Z7146 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z729,Z4374,Z729,Z729⟩,⟨Z1495,(R Z5149 u106 106),Z1495,Z1495⟩,⟨Z2405,Z5829,Z2405,Z2405⟩,⟨Z3094,(R (R Z7476 u104 104) u111 111),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3206 u128 128),(R (R Z7596 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z780,(R (R Z4456 u32 32) u96 96),Z780,Z780⟩,⟨Z1544,Z5259,Z1544,Z1544⟩,⟨Z2454,(R Z6145 u104 104),Z2454,Z2454⟩⟩,⟨⟨Z251,Z3501,(R (R Z7840 u104 104) u111 111),Z251⟩,⟨(R u68 Z1015 68),Z4668,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z5538,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,(R Z6787 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z462,Z3749,Z462,Z462⟩,⟨Z1178,(R Z4857 u78 78),Z1178,Z1178⟩,⟨(R Z2029 u111 111),(R (R Z5636 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,(R Z7003 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z648 u78 78),(R Z4018 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u91 Z1372 91),Z5004,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2275,Z5731,Z2275,Z2275⟩,⟨(R u57 Z2947 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3331,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z849 65),Z4482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1593,(R (R Z5340 u32 32) u96 96),Z1593,Z1593⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6377 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z306,Z3582,Z306,Z306⟩,⟨Z1070,(R Z4739 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1879 53),Z5584,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2717,(R (R Z6847 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z526,Z3789,Z526,Z526⟩,⟨Z1215,(R Z4880 u78 78),Z1215,Z1215⟩,⟨(R u121 Z2121 121),(R (R Z5652 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2844 117),Z7042,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z666,Z4098,Z666,Z666⟩,⟨(R u91 Z1393 91),Z5032,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5764 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z2998 u106 106),(R (R Z7319 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3384,(R Z7754 u104 104),(R u68 Z160 68)⟩,⟨Z913,Z4546,Z913,Z913⟩,⟨(R u65 Z1703 65),(R Z5379 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R (R Z6628 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z341 4),Z3641,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1116,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨(R u46 Z1935 46),(R (R Z5602 u32 32) u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2741 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3858,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1270 121),(R Z4902 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨(R Z2908 u104 104),Z7087,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z714,Z4258,Z714,Z714⟩,⟨Z1447,(R (R Z5119 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u46 Z2362 46),Z5793,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7425,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3430,(R (R Z7802 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u4 Z976 4),Z4602,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R (R Z5515 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2658,(R (R Z6730 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z3710,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1137,(R (R Z4839 u78 78) u106 106),Z1137,Z1137⟩,⟨Z1984,(R (R Z5618 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2758 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z614,Z3883,Z614,Z614⟩,⟨Z1325,(R (R Z4983 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2240 u111 111),(R Z5708 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2931 121),Z7156,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z734,(R (R Z4422 u32 32) u96 96),Z734,Z734⟩,⟨Z1499,Z5170,Z1499,Z1499⟩,⟨Z2409,Z5836,Z2409,Z2409⟩,⟨(R Z3101 u128 128),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3110 53) 57),(R (R Z7538 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z743,(R (R (R Z4430 u32 32) u96 96) u106 106),Z743,Z743⟩,⟨Z1508,(R (R Z5236 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2414,Z5860,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z207 65),Z3462,Z7810,(R u65 Z207 65)⟩,⟨(R u4 Z987 4),Z4618,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,(R (R Z5520 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2665,(R Z6745 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3725,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1155,(R Z4845 u78 78),Z1155,Z1155⟩,⟨Z2000,(R (R Z5623 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u53 Z2763 53),(R Z6965 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z624,Z3939,Z624,Z624⟩,⟨Z1331,(R (R Z4988 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2248,Z5717,Z2248,Z2248⟩,⟨(R u121 Z2936 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3233 u64 64),Z7641,(R u65 Z31 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4461 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1551 u78 78),(R Z5275 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2461,(R (R Z6232 u64 64) u128 128),Z2461,Z2461⟩⟩,⟨⟨(R Z275 u78 78),Z3531,(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z275 u78 78)⟩,⟨(R u53 Z1038 53),Z4688,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R Z5549 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,(R Z6800 u104 104),Z2701,Z2701⟩⟩,⟨⟨(R Z490 u106 106),Z3758,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1186,(R (R Z4863 u78 78) u106 106),Z1186,Z1186⟩,⟨Z2040,(R (R Z5641 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u53 Z2817 53),(R Z7013 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z655,Z4058,Z655,Z655⟩,⟨(R u91 Z1377 91),Z5011,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2289 u106 106),Z5746,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2952 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3353,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z890,(R Z4514 u106 106),Z890,Z890⟩,⟨(R u91 Z1598 91),(R (R Z5345 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z322,Z3591,Z322,Z322⟩,⟨Z1090,(R Z4744 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1900 117),(R (R Z5591 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3826,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1230 u96 96),(R Z4888 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2131 u106 106),Z5660,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2857,Z7059,Z2857,Z2857⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4138 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R Z1418 u27 27),Z5049,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2351 46),(R Z5772 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3010 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3412,(R (R Z7768 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u91 Z945 91),(R Z4560 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1738,Z5393,Z1738,Z1738⟩,⟨Z2610,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z352 4),Z3651,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1123,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1123,Z1123⟩,⟨Z1957,(R (R Z5607 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2747 117),Z6917,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3866,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R Z4927 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z5686,Z2217,Z2217⟩,⟨(R u57 Z2916 57),(R Z7115 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z719,Z4278,Z719,Z719⟩,⟨Z1472,(R (R Z5124 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u46 Z2367 46),Z5809,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R Z3074 u64 64),(R Z7450 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3136 117) 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u1 Z18 1)⟩,⟨(R Z754 u111 111),(R (R Z4436 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1518,(R (R Z5240 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2418,(R (R Z6028 u64 64) u128 128),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z214 65),Z3471,(R Z7818 u104 104),(R u65 Z214 65)⟩,⟨(R u68 Z1002 68),Z4634,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,Z5524,Z1813,Z1813⟩,⟨Z2671,(R (R Z6763 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),Z3732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1162,(R (R Z4849 u78 78) u106 106),Z1162,Z1162⟩,⟨Z2016,(R (R Z5627 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u117 Z2783 117),(R Z6976 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z639,(R (R (R Z3997 u32 32) u78 78) u96 96),Z639,Z639⟩,⟨Z1337,(R Z4992 u106 106),Z1337,Z1337⟩,⟨Z2258,Z5723,Z2258,Z2258⟩,⟨(R u121 Z2940 121),Z7191,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3258 u111 111) u128 128),(R Z7657 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4465 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1568,Z5289,Z1568,Z1568⟩,⟨(R u46 Z2469 46),(R Z6282 u111 111),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z281,Z3545,Z281,Z281⟩,⟨(R u117 Z1058 117),Z4706,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z5560,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,Z6821,Z2707,Z2707⟩⟩,⟨⟨(R Z514 u27 27),Z3776,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1198,(R Z4868 u78 78),Z1198,Z1198⟩,⟨Z2053,(R (R Z5645 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u53 Z2821 53),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4071 u32 32) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u91 Z1386 91),(R Z5020 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2293,(R Z5753 u106 106),Z2293,Z2293⟩,⟨(R u57 Z2956 57),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3372,(R Z7738 u111 111),(R u4 Z152 4)⟩,⟨Z897,Z4522,Z897,Z897⟩,⟨(R u1 Z1663 1),(R (R Z5349 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6560 u111 111),Z2576,Z2576⟩⟩,⟨⟨Z330,Z3596,Z330,Z330⟩,⟨Z1103,(R Z4750 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1909 117),(R (R Z5595 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3830,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1235,(R Z4893 u78 78),Z1235,Z1235⟩,⟨Z2151,(R Z5665 u106 106),Z2151,Z2151⟩,⟨(R Z2880 u64 64),Z7070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z707,Z4166,Z707,Z707⟩,⟨(R u91 Z1423 91),Z5061,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2355 46),(R Z5784 u106 106),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u121 Z3027 121),(R Z7367 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3418,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u68 Z169 68)⟩,⟨(R u91 Z954 91),(R Z4581 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1761,Z5414,Z1761,Z1761⟩,⟨Z2634,(R (R Z6688 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z366 68),Z3683,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1127,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2751 117),Z6930,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3875,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1300,(R Z4969 u106 106),Z1300,Z1300⟩,⟨Z2225,Z5696,Z2225,Z2225⟩,⟨(R u57 Z2921 57),Z7135,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z723,Z4310,Z723,Z723⟩,⟨Z1479,(R Z5128 u106 106),Z1479,Z1479⟩,⟨Z2402,Z5821,Z2402,Z2402⟩,⟨Z3088,(R (R Z7460 u64 64) u128 128),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3180 u64 64),(R (R Z7577 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z758,(R (R Z4448 u32 32) u96 96),Z758,Z758⟩,⟨Z1531,(R (R Z5244 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2422,(R Z6092 u111 111),Z2422,Z2422⟩⟩,⟨⟨Z248,Z3489,(R (R Z7834 u104 104) u111 111),Z248⟩,⟨(R u68 Z1010 68),Z4646,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,Z5531,Z1817,Z1817⟩,⟨Z2683,Z6781,Z2683,Z2683⟩⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,⟨Z1174,(R Z4853 u78 78),Z1174,Z1174⟩,⟨(R Z2026 u104 104),(R (R Z5631 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2787 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z645,(R Z4006 u78 78),Z645,Z645⟩,⟨(R u91 Z1368 91),Z5001,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2268,Z5728,Z2268,Z2268⟩,⟨(R u121 Z2944 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3263 u111 111),(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),Z4470,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1590 91),Z5310,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),(R Z6340 u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩⟩,⟨⟨Z302,Z3550,Z302,Z302⟩,⟨(R u117 Z1065 117),Z4730,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),Z5565,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,(R (R Z6838 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R Z519 u27 27),Z3784,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1209,(R Z4875 u78 78),Z1209,Z1209⟩,⟨(R u57 Z2086 57),(R (R Z5649 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2835 117),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z663,(R Z4082 u106 106),Z663,Z663⟩,⟨(R u91 Z1390 91),Z5027,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2321,(R Z5760 u106 106),Z2321,Z2321⟩,⟨(R u121 Z2977 121),(R Z7304 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3378,Z7749,(R u4 Z156 4)⟩,⟨Z905,Z4534,Z905,Z905⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6592 u111 111),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z335 4),Z3620,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1113,(R Z4782 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1917 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z6889,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1256 u27 27),(R Z4898 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2194,(R Z5670 u106 106),Z2194,Z2194⟩,⟨Z2898,Z7080,Z2898,Z2898⟩⟩,⟨⟨Z711,(R (R Z4203 u32 32) u96 96),Z711,Z711⟩,⟨Z1435,(R (R Z5116 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u46 Z2359 46),(R Z5788 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3037 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3425,(R Z7797 u104 104),(R u68 Z173 68)⟩,⟨Z966,Z4590,Z966,Z966⟩,⟨Z1765,(R (R Z5512 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2646,(R (R Z6712 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z384 u104 104),Z3691,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1132,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1132,Z1132⟩,⟨Z1977,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z6937,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z602,Z3880,Z602,Z602⟩,⟨Z1316,(R (R Z4980 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2237 u111 111),Z5704,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2928 57),Z7150,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z731,Z4376,Z731,Z731⟩,⟨Z1496,(R Z5153 u106 106),Z1496,Z1496⟩,⟨Z2406,Z5830,Z2406,Z2406⟩,⟨Z3098,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3207 u110 110) u128 128),(R Z7602 u111 111),(R u65 Z27 65)⟩,⟨(R Z783 u32 32),(R (R Z4457 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5266,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2455 46),(R (R Z6168 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z254,Z3503,(R (R (R (R Z7841 u64 64) u104 104) u111 111) u128 128),Z254⟩,⟨(R u68 Z1016 68),Z4670,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),Z5540,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,(R Z6790 u111 111),Z2696,Z2696⟩⟩,⟨⟨Z464,Z3753,Z464,Z464⟩,⟨Z1179,(R Z4858 u78 78),Z1179,Z1179⟩,⟨Z2032,(R (R Z5637 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R Z7006 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4020 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1373 91),Z5005,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2276,Z5732,Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z7250,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3337,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z859,Z4490,Z859,Z859⟩,⟨Z1594,(R (R Z5341 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z6398 u64 64) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z315,Z3583,Z315,Z315⟩,⟨Z1076,(R Z4740 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R (R Z5587 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,(R (R Z6855 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u91 Z529 91),Z3801,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1218,(R Z4881 u78 78),Z1218,Z1218⟩,⟨(R u121 Z2123 121),(R Z5653 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2845 117),(R Z7050 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 Z667 46),Z4110,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1394,Z5034,Z1394,Z1394⟩,⟨(R Z2346 u110 110),(R Z5765 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3385,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u68 Z161 68)⟩,⟨Z914,Z4550,Z914,Z914⟩,⟨Z1712,(R Z5380 u106 106),Z1712,Z1712⟩,⟨Z2606,Z6634,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z345 4),Z3642,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1117,(R Z4824 u78 78),Z1117,Z1117⟩,⟨Z1937,(R (R Z5603 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z6902,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3859,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1271 121),(R Z4903 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5678,Z2210,Z2210⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z715,(R (R Z4262 u32 32) u96 96),Z715,Z715⟩,⟨Z1448,(R (R Z5120 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u46 Z2363 46),Z5794,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7428 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3441,(R Z7803 u104 104),(R u1 Z180 1)⟩,⟨(R u4 Z978 4),Z4606,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R (R Z5516 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2659,Z6733,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1141,(R Z4840 u78 78),Z1141,Z1141⟩,⟨Z1986,(R (R Z5619 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u53 Z2759 53),Z6949,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z615,Z3884,Z615,Z615⟩,⟨Z1326,(R (R Z4984 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2241 u111 111),(R Z5709 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2932 121),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z736,(R (R Z4424 u32 32) u96 96),Z736,Z736⟩,⟨Z1500,(R (R Z5195 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2410,Z5837,Z2410,Z2410⟩,⟨Z3102,(R (R Z7488 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33228 ok33228)
