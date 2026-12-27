import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s31096 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 7010609525898806263864) (lf 90117)) (node (lf 855771350710796430) (lf 963864884029063212) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 9372081014206750490710) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 1044912086343974924) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 3178857) (lf 1812045835) (lf 1812045835)) (node (lf 15637749925) (lf 9372080992216517935150) (lf 15637749925) (lf 15637749925)) (node (lf 12249124504285601153036) (lf 1044959918052671508) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958563) (lf 5903651739295679725588) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510351) (lf 1026940568519524406) (lf 97318524510351) (lf 97318524510351)) (node (lf 118211661586583) (lf 1022420480646676518) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299961) (lf 7305757412386998288406) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 837756402512576650) (lf 981902372551442460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289616048152) (lf 125358956118106) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 130307766132933) (lf 6789041407241773760524) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 828750298272432160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1153029269363392572) (lf 1335431)) (node (lf 11476983971) (lf 8855364991469339918380) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 124805710831654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 7010438366023221690382) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 16643981364) (lf 12550758539) (lf 12550758539)) (node (lf 16040714439) (lf 140754333909014) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 6936768486617095995412) (lf 2023651) (lf 2023651))) (node (node (lf 83572884127876) (lf 1080983766396960858) (lf 83572884127876) (lf 83572884127876)) (node (lf 8781505959783715618958) (lf 131953878499386) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52233044189211) (lf 124806381666352) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072827) (lf 140747555454998) (lf 2072827) (lf 2072827))) (node (node (lf 18143888187405) (lf 1117024657037197340) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 138554572243056) (lf 103916399648939) (lf 103916399648939)) (node (lf 131407277777063) (lf 5903633720499123699724) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293455) (lf 87967239176224) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3457359) (lf 140750239809598) (lf 1613957)) (node (lf 1026915284316102788) (lf 7600896323561772761134) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 124803965714444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 720654011610693646) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723245044590043142) (lf 3391869) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318390243469) (lf 1117024657037197364) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080977173958426768) (lf 124804905287706) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16980582645) (lf 5903651740395191353366) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910037) (lf 426012) (lf 1677910037) (lf 1677910037)) (node (lf 3691421747) (lf 9371909862027747311674) (lf 3691421747) (lf 3691421747)) (node (lf 68725718605853) (lf 891816086956720188) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 792718203121172506) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636831121431) (lf 119857371365406) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860061) (lf 8043744299713359953998) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751456828358694338600) (lf 6789122472035066576908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277083) (lf 7010591501604692099110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598041) (lf 3539291) (lf 598041) (lf 598041)) (node (lf 2751782949) (lf 8486430111093989425198) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 124804099932174) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 846754801445732366) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 125353386082332) (lf 3288473613) (lf 3288473613)) (node (lf 26941189349415) (lf 17046683702) (lf 26941189349415) (lf 26941189349415)) (node (lf 16376283284) (lf 137999447474208) (lf 16376283284) (lf 16376283284)) (node (lf 7986667575) (lf 720658410059857942) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 14362001436) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 139651667968076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2097312) (lf 1044959921408114758) (lf 2097312) (lf 2097312)) (node (lf 17249067261) (lf 84668570075162) (lf 17249067261) (lf 17249067261))) (node (node (lf 86441664369572064459407374) (lf 9371909846634584522782) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 9371981930616901648462) (lf 34638307647519) (lf 34638307647519)) (node (lf 909421) (lf 1153018271025725452) (lf 909421) (lf 909421)) (node (lf 3309863) (lf 7231970450385677025328) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3408183) (lf 855785090176237624) (lf 90119)) (node (lf 1297054836638056472) (lf 1135001672419295276) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 14161600707) (lf 9371981937213971415130) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 5534689832924518449166) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 12482723892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 1022408384944848918) (lf 15906480325) (lf 15906480325)) (node (lf 974931) (lf 693635712649740308) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 1135032458745249846) (lf 105015240155279) (lf 105015240155279)) (node (lf 135254360342678) (lf 124805710577702) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905641238713) (lf 1153024868766679062) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983751221386) (lf 1117010363385823260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136351858360472) (lf 138553095848026) (lf 136351858360472) (lf 136351858360472)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227913) (lf 1153022670414479392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1153030368875036732) (lf 1597579)) (node (lf 55528894275619) (lf 8855473077860397006892) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1022399588180606988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 1153003977508569102) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835723) (lf 3506547) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350157) (lf 981897974504865844) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071970524325265550) (lf 1022408385213284378) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056371) (lf 828743701202665492) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 10603446300) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 7896125300132025040954) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608357357961290) (lf 1022420481854636088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 6936696432321592819738) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 95668115193886) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394310) (lf 675616916093714444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 1044923081460269088) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3490135) (lf 140750776664134) (lf 581639)) (node (lf 88858040197222780681601030) (lf 112161863598126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 747675609777618958) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198697611) (lf 3506557) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304007577741) (lf 963872580610506806) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 1022407286104293408) (lf 1794259) (lf 1794259)) (node (lf 2072821) (lf 7010456384819777716246) (lf 2072821) (lf 2072821))) (node (node (lf 2214797333) (lf 112155286749212) (lf 2214797333) (lf 2214797333)) (node (lf 3959873587) (lf 9371972912422530613306) (lf 3959873587) (lf 3959873587)) (node (lf 52232909938767) (lf 124807186972732) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529086) (lf 828747000005984282) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52231030448159) (lf 136350046027806) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570745373) (lf 9150548944137946316878) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835915977) (lf 720652912367501324) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211553) (lf 1153024869840420902) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253511) (lf 3514795) (lf 1253511) (lf 1253511)) (node (lf 3288670245) (lf 8043744282121173909550) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 140747018625038) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792662171752) (lf 1153025967741452302) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11879456911) (lf 10604306462) (lf 11879456911) (lf 11879456911)) (node (lf 61026184060967) (lf 963883575726948406) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 1022413883442593828) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 747680007689912342) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738740763) (lf 16107044892) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 126457662455886) (lf 34638441930775) (lf 34638441930775)) (node (lf 811075) (lf 15234482264) (lf 811075) (lf 811075)) (node (lf 141304224751857) (lf 1044919782925385754) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 88521357582479) (lf 8486529181489698734110) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911243935) (lf 9372062995410194464846) (lf 105015911243935) (lf 105015911243935)) (node (lf 892971) (lf 828739303558807564) (lf 892971) (lf 892971)) (node (lf 3440941) (lf 846773493277622320) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 1153025970560024632) (lf 548883)) (node (lf 10805829777) (lf 117659287601196) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 9372081016405773746266) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9224444023323630321834) (lf 6936642382528994508814) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 3457387) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 1026922976333217844) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1130507970141470742) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 17046683655) (lf 14161240211) (lf 14161240211)) (node (lf 105015105904783) (lf 1135043453861691446) (lf 105015105904783) (lf 105015105904783)) (node (lf 1549304248486510664) (lf 140754334040102) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153058410315284664) (lf 882787996511272982) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477275) (lf 1117012562409111580) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 136354743648356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707908163813707907236) (lf 6789068428839538032652) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 8560136014899087638560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 103360401997884) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 11677368366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 1022408384273760268) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484325) (lf 7010456380421731205134) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 3408249) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421238057828838834188) (lf 1080981565829988404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1974479) (lf 1022420479841370138) (lf 1974479) (lf 1974479)) (node (lf 9224480056518695862450) (lf 846758099980615700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118208171548823) (lf 1144001175226662940) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 8855364999165921312826) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825607806998102042) (lf 101161714286648) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675216444) (lf 8560009910810986151962) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51131384569877) (lf 102265185058846) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224218816401005428890) (lf 8043744298613848326220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1908841) (lf 6493947545257412608012) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 1153022670682914852) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3277145) (lf 140753058463832) (lf 1630343)) (node (lf 127005338443943) (lf 125356003328046) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 1130488178395004942) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 1153018271159943182) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130304812884109) (lf 13825065014) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134467) (lf 846764697520144416) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 1153006177068728342) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 136347495350300) (lf 5972959257) (lf 5972959257)) (node (lf 31339638579237) (lf 113263388508236) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232909873183) (lf 140750105632828) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304358953151) (lf 846761398515499034) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696870927) (lf 9371864810638310735902) (lf 34636696870927) (lf 34636696870927)) (node (lf 138551150198956) (lf 8486484171881704013902) (lf 138551150198956) (lf 138551150198956)) (node (lf 136905372803273) (lf 6493992581253686394892) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522851) (lf 140748629196838) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 9298140893534214635566) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1022401787740766228) (lf 13893197963) (lf 13893197963)) (node (lf 16175194289) (lf 140747018567694) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187981) (lf 963865986829303854) (lf 1187981) (lf 1187981)) (node (lf 34637770711055) (lf 1135020364117164086) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775721031) (lf 1022420480512458788) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 792716004097916950) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 1117004865827602460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123407855638) (lf 139651802185806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859779) (lf 16845095004) (lf 1859779) (lf 1859779)) (node (lf 1157564759124410608) (lf 747685505248051232) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 105014032031895) (lf 9371981904228622581790) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015844126878) (lf 9150566962934502342742) (lf 105015844126878) (lf 105015844126878)) (node (lf 811083) (lf 846753701934104588) (lf 811083) (lf 811083)) (node (lf 3457327) (lf 1153025970023153712) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 140749837156408) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 131952938975276) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125907840311491) (lf 9298240003512342544486) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194637) (lf 5903633721598635327502) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 14362001460) (lf 11745452195) (lf 11745452195)) (node (lf 12322920488879339945998) (lf 137998776369174) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007267) (lf 720657310145576980) (lf 2007267) (lf 2007267))) (node (node (lf 10182728842672787832836) (lf 1035940073541779532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010555477762724118670) (lf 117660227125306) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691900403601495359512) (lf 846773495223779376) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 82469681070102) (lf 1024123) (lf 1024123))) (node (node (lf 51129237069845) (lf 1117018059967332380) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124557991190806554) (lf 136354877866086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798918) (lf 666609716570521612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 1153025968949411872) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3440973) (lf 1153049060572987452) (lf 565253)) (node (lf 774711505958748292) (lf 11677384750) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7896134315035445444742) (lf 1022418279878557708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484269) (lf 6493974567954688507918) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863667727) (lf 3539321) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460059301) (lf 1117012562409111604) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679505) (lf 1022425977399590938) (lf 1679505) (lf 1679505)) (node (lf 8121131061) (lf 891794096254402580) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 1035923578652311580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961229026328720) (lf 8043744288718243676218) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1126020317460381850) (lf 140752723574840) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 7010510430214329516058) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022454287) (lf 9297996769550045495326) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 9371927886321861476428) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273498665) (lf 693631314737446924) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326231) (lf 6936768496512700645414) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598021) (lf 3391835) (lf 598021) (lf 598021)) (node (lf 1035920284480454790) (lf 138550143057966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 846754801915494414) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 828740402936217614) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 15435874358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14161584277) (lf 124805307891744) (lf 14161584277) (lf 14161584277)) (node (lf 8523800663) (lf 6936696430122569564182) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 1080966172666970140) (lf 12416393367) (lf 12416393367)) (node (lf 64325524332597) (lf 126457528238156) (lf 64325524332597) (lf 64325524332597)) (node (lf 69825364418591) (lf 138001460740158) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061709118619838) (lf 855768597904474138) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 52228882882575) (lf 8043744273325080887326) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148511) (lf 9371927887421373104206) (lf 34638576148511) (lf 34638576148511)) (node (lf 8855486620552901755048) (lf 6789194529629104635916) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309861) (lf 828759094768107568) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646761) (lf 3424615) (lf 1646761) (lf 1646761)) (node (lf 12416524455) (lf 9150611976940543574062) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 846758100450377748) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 6789077440436839301140) (lf 16175145137) (lf 16175145137))) (node (node (lf 1204243) (lf 119855827861556) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 1080981565829988406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834326425623) (lf 1044959919126413348) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 828744800982728726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120407194820747) (lf 1026933971449659420) (lf 120407194820747) (lf 120407194820747)) (node (lf 31339772813353) (lf 131955757547606) (lf 31339772813353) (lf 31339772813353)) (node (lf 59930162274341) (lf 140753059471464) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293443) (lf 792721501656055840) (lf 3293443) (lf 3293443))) (node (node (lf 720663361889681550) (lf 9372062969021915398174) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139650795946142) (lf 9298194958719975735382) (lf 139650795946142) (lf 139650795946142)) (node (lf 1958125) (lf 855760901188861964) (lf 1958125) (lf 1958125)) (node (lf 3260721) (lf 96763332231216) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 846777891189915704) (lf 155653)) (node (lf 1318945) (lf 981879282806980652) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8855464095949909688410) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 140746884349964) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 3211625) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 442420) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1022401787874983958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 6493947549655459119124) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 963872583899070522) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155303) (lf 1035947767908483126) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804116066455) (lf 1022421580158320678) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 846759199223808022) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981871590588432522) (lf 1026938369496236060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416516248) (lf 126458467762266) (lf 12416516248) (lf 12416516248)) (node (lf 130307766132901) (lf 6936615359831718608908) (lf 130307766132901) (lf 130307766132901)) (node (lf 3383707) (lf 828750298540867616) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3178821) (lf 891816086218522684) (lf 1597575)) (node (lf 12013854883) (lf 8855401020266358947884) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 138001326563388) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 675618015336906766) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 16912449588) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 1022405086678351898) (lf 13893165199) (lf 13893165199)) (node (lf 2023635) (lf 792714904452071444) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1117018059967332357) (lf 1237015) (lf 1237015)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278171) (lf 1044959919931719728) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089211) (lf 1153049058022850582) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477269) (lf 1144046255204073500) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 139654083887216) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805324288199) (lf 6124994649384040972300) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178773) (lf 87967239208992) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3490127) (lf 1153049060707205182) (lf 122887)) (node (lf 1368103) (lf 7896044228741662457902) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 124803965747212) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 720654011879129102) (lf 7584210991) (lf 7584210991))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 1135039055815114804) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 137999044821018) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 6125012669280108625942) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797335) (lf 125351036878876) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 9150566947541339553850) (lf 3959857203) (lf 3959857203)) (node (lf 68725718491165) (lf 1022425979681292348) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054703804) (lf 1153018271965249562) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 52229017165847) (lf 125354929586206) (lf 52229017165847) (lf 52229017165847)) (node (lf 33538661785629) (lf 8412679181188222074958) (lf 33538661785629) (lf 33538661785629)) (node (lf 132506789404901) (lf 6936696424625011425292) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490079) (lf 8560118003799113007142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598057) (lf 3342685) (lf 598057) (lf 598057)) (node (lf 3288670247) (lf 9150512897748741242926) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 124804099964942) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 846754801579950094) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288604689) (lf 126450682527751) (lf 3288604689) (lf 3288604689)) (node (lf 26941189349391) (lf 927853678659469366) (lf 26941189349391) (lf 26941189349391)) (node (lf 134154513055892) (lf 1044959918857977888) (lf 134154513055892) (lf 134154513055892)) (node (lf 17114800375) (lf 8560009908611962896406) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437673631771) (lf 14630469660) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025196665124454420) (lf 117661569302606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1859683) (lf 140752723689542) (lf 1859683) (lf 1859683)) (node (lf 141304358969585) (lf 84668704325658) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88521357615255) (lf 8855419026968287068190) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 9298239990318203011150) (lf 69823216672815) (lf 69823216672815)) (node (lf 893027) (lf 6936804511016068513804) (lf 893027) (lf 893027)) (node (lf 3326247) (lf 7305757426680649449520) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 855785090444673080) (lf 548871)) (node (lf 1297054836638023696) (lf 102266124582956) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14161633475) (lf 9372026973210245202010) (lf 14161633475) (lf 14161633475)) (node (lf 1859755) (lf 5682263785514463297550) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 918836583665713204) (lf 3154485291) (lf 3154485291)) (node (lf 13758931085) (lf 846759199962005526) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 693635712783958036) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 16912539772) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 1135033558256894006) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 1044959919260631078) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956185273) (lf 855766398747000854) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618172539877081226) (lf 1135024762163740700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136351858360472) (lf 139652607492186) (lf 136351858360472) (lf 136351858360472)) (node (lf 130307497435301) (lf 5682263784414951669772) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260681) (lf 7010609512704666730528) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3342661) (lf 103360267747388) (lf 1335443)) (node (lf 55528894341157) (lf 9298239971626505338924) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1022401787203895308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517101) (lf 5903651735997144842254) (lf 16980517101) (lf 16980517101))) (node (node (lf 774698310208405636) (lf 3539315) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124849165) (lf 1080977167783411764) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 1022413882771505178) (lf 1695949) (lf 1695949)) (node (lf 1859795) (lf 828743701471100948) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 927828389891653660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124826914795094032) (lf 9371864826031473524794) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 1130506872911527992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 7010483408616565243930) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384602653) (lf 10603626526) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029098) (lf 8486430127586663841868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394278) (lf 675616916227932172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 140748226543648) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3178841) (lf 140750776680518) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 113261375242286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 140752723214348) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 1153012773601722382) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915460010125) (lf 1080966172666970166) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 1022408385615937568) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 693636812161368086) (lf 2007269) (lf 2007269))) (node (node (lf 3825410069) (lf 117653515976732) (lf 3825410069) (lf 3825410069)) (node (lf 12550824099) (lf 9372026955618059157562) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 103360737558588) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902398014) (lf 828747000140202010) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 17044242358287) (lf 138549069316126) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 9298122896727891165262) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835915945) (lf 720652912501719052) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244321) (lf 855775194974240806) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384583) (lf 3375461) (lf 1384583) (lf 1384583)) (node (lf 3825541157) (lf 8855401021365870575662) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 140752723230734) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1153030365788028942) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187983) (lf 918821194462494750) (lf 1187983) (lf 1187983)) (node (lf 34637904994319) (lf 981897974504865846) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775721043) (lf 828752498033885220) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783959) (lf 1153012774138593302) (lf 17114783959) (lf 17114783959))) (node (node (lf 85231410240267290920763402) (lf 16643981340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 31339772698647) (lf 131955220676686) (lf 31339772698647) (lf 31339772698647)) (node (lf 811043) (lf 127558583386200) (lf 811043) (lf 811043)) (node (lf 17249050873) (lf 140747823890458) (lf 17249050873) (lf 17249050873))) (node (node (lf 105014166282391) (lf 9150611968144450551838) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866543) (lf 9372081009808703979598) (lf 140200551866543) (lf 140200551866543)) (node (lf 909411) (lf 8560117989505461846028) (lf 909411) (lf 909411)) (node (lf 3457325) (lf 8560136023695180660784) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 140749837107256) (lf 548899)) (node (lf 88521290481808) (lf 119858310889516) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 9371981942711529554020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 666610816350584846) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3539307) (lf 11476885643) (lf 11476885643)) (node (lf 11745468587) (lf 1080966172666970164) (lf 11745468587) (lf 11745468587)) (node (lf 43435743043599) (lf 1022425977131155478) (lf 43435743043599) (lf 43435743043599)) (node (lf 111830139851395718072385586) (lf 6936696429023057936404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 17046757502) (lf 1220629) (lf 1220629)) (node (lf 105015105872015) (lf 1144052852273938486) (lf 105015105872015) (lf 105015105872015)) (node (lf 1549287205854838808) (lf 828759095103651888) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1121531563521933496) (lf 891795195900248086) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521691) (lf 1144034160575987740) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 138553766936676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074083391570215076) (lf 6936642381429482881036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 1153024869437767712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3260743) (lf 1044938474623041596) (lf 106501)) (node (lf 95119098552483) (lf 918829986595897390) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393151171) (lf 792710506875322380) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676941) (lf 693632414114856974) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 1026940568519524404) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695889) (lf 1130506870898262042) (lf 1695889) (lf 1695889)) (node (lf 2007157) (lf 846758100114833428) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 11543085084) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 9150512904345811009594) (lf 132503030849705) (lf 132503030849705)) (node (lf 137453652033738) (lf 124806918537272) (lf 137453652033738) (lf 137453652033738)) (node (lf 14020088513050138345532) (lf 1153009475872096282) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 51131384569869) (lf 7600896314765679738910) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 9150548943038434689100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243941) (lf 6789095450437302304780) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227927) (lf 1153024869706203172) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3293529) (lf 127550328914012) (lf 139271)) (node (lf 127005338427555) (lf 126455514972206) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646791) (lf 1022405085873045518) (lf 1646791) (lf 1646791)) (node (lf 17114734831) (lf 6936804512115580141582) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600842271574581174406) (lf 3441023) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 14362001462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 1022420480244023328) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 6125039690877872898070) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 12482723868) (lf 5973155865) (lf 5973155865)) (node (lf 33538661834789) (lf 117661435084876) (lf 33538661834789) (lf 33538661834789)) (node (lf 69825364451359) (lf 140754334220348) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358887615) (lf 846761398649716762) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882915343) (lf 8486430102297896402974) (lf 52228882915343) (lf 52228882915343)) (node (lf 16912982188) (lf 8855419053356566134862) (lf 16912982188) (lf 16912982188)) (node (lf 136905372803241) (lf 738667310877016076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 6936804530807277813808) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646737) (lf 3506533) (lf 1646737) (lf 1646737)) (node (lf 7046897705) (lf 9371927869829187059758) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1022405086275698708) (lf 14698504387) (lf 14698504387)) (node (lf 16175177961) (lf 140747018584078) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879587985) (lf 981880385338818606) (lf 11879587985) (lf 11879587985)) (node (lf 61026049777679) (lf 1144027563506122806) (lf 61026049777679) (lf 61026049777679)) (node (lf 65427317923927) (lf 1022421580024102948) (lf 65427317923927) (lf 65427317923927)) (node (lf 66528305946681) (lf 1153018271696814102) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 102815008776339) (lf 1144026463994478620) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104703966975552176150) (lf 119861129461846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1859747) (lf 127558583386204) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 6789194540624220913696) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031887) (lf 9298239963929923944478) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044462) (lf 9298140915524447191126) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 846753702068322316) (lf 811051) (lf 811051)) (node (lf 3522863) (lf 1153029268558086192) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1153049060304551992) (lf 1597573)) (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 9372026979807314968678) (lf 15369543875) (lf 15369543875)) (node (lf 7584194605) (lf 6493929531958414721038) (lf 7584194605) (lf 7584194605))) (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550791339) (lf 14630469684) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 82470016630806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007251) (lf 720657310414012436) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 963883579015348302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549304248486395928) (lf 1130506872374657072) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1040507) (lf 1044917583902113814) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025421) (lf 1135032458745249820) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (node (lf 108203214782563847118798886) (lf 666609716838957068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 882793494069411872) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3457357) (lf 1153030369009254462) (lf 1155205)) (node (lf 8412490009117514285188) (lf 981880382318624814) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 846753702403866636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 6789122473134578204686) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 1117018059967332404) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174915729) (lf 124804905238554) (lf 16174915729) (lf 16174915729)) (node (lf 8389566565) (lf 81370169442324) (lf 8389566565) (lf 8389566565))) (node (node (lf 963857191877664902) (lf 1080959575597105180) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1080961229026295952) (lf 8412679170193105797178) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1126020317460381850) (lf 855787289937690684) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 747682206713167898) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 34636831121435) (lf 112160789856286) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860085) (lf 9298185946023162839116) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642343) (lf 8559982881516640485388) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162395) (lf 792724800190939174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3440987) (lf 204817) (lf 204817)) (node (lf 1035923583082487942) (lf 139649654702126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1908937) (lf 1022420479036063758) (lf 1908937) (lf 1908937)) (node (lf 16040911055) (lf 828740403070435342) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 1105948) (lf 2214731791) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 16107044918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443285653) (lf 124805307924512) (lf 16443285653) (lf 16443285653)) (node (lf 8523800631) (lf 7010483406417541988374) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 1135009369000722460) (lf 10805780629) (lf 10805780629)) (node (lf 31339638464533) (lf 131955086458956) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364353055) (lf 124807858028614) (lf 69825364353055) (lf 69825364353055)) (node (lf 1153061709118554302) (lf 1153025968546758682) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 52231030431767) (lf 8855401012569777553438) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705591) (lf 9371972923417646891086) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150634525732254580904) (lf 6936768482219049484300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162407) (lf 8560118009296671146032) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7379454317793767374980) (lf 3457383) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 8855473078959908634670) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 1022420479438716948) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952497) (lf 6936651393026784149524) (lf 17248952497) (lf 17248952497))) (node (node (lf 1543675923) (lf 112159246352438) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 1117010363385823286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 1022413883576811558) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466033208) (lf 828744801116946454) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120409073901723) (lf 1035941170838618140) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 136353804124246) (lf 31339772813337) (lf 31339772813337)) (node (lf 107598678076773038304280644) (lf 5460875833932270125068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 1153018272367902752) (lf 3416479) (lf 3416479))) (node (node (lf 855771900802187414) (lf 9372080983420424912926) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4765294659) (lf 9372026971011221946454) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 891789698207891468) (lf 1941731) (lf 1941731)) (node (lf 3309873) (lf 140749300269104) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 846777891324133432) (lf 286725)) (node (lf 10625473221738958618640) (lf 1080958476085526572) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 9150612001129799385178) (lf 14161584323) (lf 14161584323)) (node (lf 1958091) (lf 140746884366348) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 15637815465) (lf 117653515976756) (lf 15637815465) (lf 15637815465)) (node (lf 13758980293) (lf 1130488178931875862) (lf 13758980293) (lf 13758980293)) (node (lf 958515) (lf 6789095454835348815892) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (node (lf 97318524477583) (lf 1080983764853276726) (lf 97318524477583) (lf 97318524477583)) (node (lf 135254360342726) (lf 1022425978204897318) (lf 135254360342726) (lf 135254360342726)) (node (lf 141303956283625) (lf 846759199492243478) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983952621714) (lf 1035945568885194780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16644513960) (lf 131956025983066) (lf 16644513960) (lf 16644513960)) (node (lf 134705812644037) (lf 639588119074684940) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178761) (lf 828750298675085344) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3195205) (lf 891816086486958140) (lf 1204363)) (node (lf 8338730055520019054755) (lf 8486484153190006341676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1022395190134030348) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 675618015605342222) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017453136196747268) (lf 3424627) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124898341) (lf 17046683700) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714383) (lf 1130491477735243802) (lf 16040714383) (lf 16040714383)) (node (lf 2023603) (lf 1153018271562596372) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 1117019159478976517) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 140754334122032) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056411) (lf 6493974574551758274586) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521685) (lf 1135043453861691420) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (node (lf 135805324288167) (lf 6936651388628737638412) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195157) (lf 1044923081460252704) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3424599) (lf 140750642462788) (lf 188423)) (node (lf 56628003266595) (lf 8855274920576303972398) (lf 56628003266595) (lf 56628003266595)) (node (lf 4899528773) (lf 137998105280524) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 720654012013346830) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 1144046255204073524) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1044959918455324698) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 6789095455934860443670) (lf 2040053) (lf 2040053))) (node (node (lf 3825410071) (lf 138546787024924) (lf 3825410071) (lf 3825410071)) (node (lf 3557187619) (lf 9298140900131284402234) (lf 3557187619) (lf 3557187619)) (node (lf 1567303803656044572) (lf 103360737509436) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2089087) (lf 6936804518712649908250) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 126454441230366) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 8486466157483194499150) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835916005) (lf 7010483400919983849484) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522847) (lf 1153022670817132582) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 9298086850338686091310) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 137998239514638) (lf 13893214411) (lf 13893214411)) (node (lf 9372026984762097385646) (lf 1153024868229808142) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731956877) (lf 126452897726492) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994343) (lf 963882476215304246) (lf 34637904994343) (lf 34637904994343)) (node (lf 134154513055892) (lf 140752723378208) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130791) (lf 1153009475603660822) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029859676187) (lf 15301640220) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772796967) (lf 119860592590926) (lf 31339772796967) (lf 31339772796967)) (node (lf 827491) (lf 140754334302278) (lf 827491) (lf 827491)) (node (lf 17249067257) (lf 1044919782925369370) (lf 17249067257) (lf 17249067257))) (node (node (lf 88521357615247) (lf 9298140884738121613342) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 9372026966613175435342) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007725) (lf 7010591487311040937996) (lf 1007725) (lf 1007725)) (node (lf 3375405) (lf 846773492874969136) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 855785090578890808) (lf 155659)) (node (lf 1297054836503805968) (lf 112161729380396) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1613893) (lf 9298276025712291807322) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 5903624714399380570126) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3391851) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 963872580610506804) (lf 3959791659) (lf 3959791659)) (node (lf 15906480269) (lf 1022420479572934678) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 1153006176934510612) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 17046683653) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 1135039055815114806) (lf 131403519221903) (lf 131403519221903)) (node (lf 135254360244374) (lf 140748629237798) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058410315284712) (lf 855766398881218582) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888236565) (lf 1144031961552699420) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858360472) (lf 126459138850916) (lf 136351858360472) (lf 136351858360472)) (node (lf 9003074085041039229124) (lf 5903624713299868942348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 846764697050382368) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3162439) (lf 103360401965116) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 9298276000423524368428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 1022405085738827788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177933) (lf 6789095451536813932558) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238059478307651620) (lf 1117005965339246644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174932173) (lf 1022418280818081818) (lf 16174932173) (lf 16174932173)) (node (lf 1859763) (lf 828743701605318676) (lf 1859763) (lf 1859763))) (node (node (lf 87421443301523) (lf 963857187447488540) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914660876304) (lf 7896134307331279798330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357895706) (lf 1022421581366280248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347548) (lf 720660608948895770) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 33537050976269) (lf 10603642910) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 9150512914241415659596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8781695141208057757862) (lf 1153003977374351372) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 6936768495413189017636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3211609) (lf 6308986968) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 117659421818926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 1022399588314824718) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 6936768483318561112078) (lf 8523735087) (lf 8523735087))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 1135009369000722486) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728659) (lf 1022413883174158368) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 693636812295585814) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 125351036895260) (lf 5972893717) (lf 5972893717)) (node (lf 12550824083) (lf 9298276008120105762874) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938719) (lf 1044938474623098940) (lf 52232909938719) (lf 52232909938719)) (node (lf 14093884496544365527102) (lf 8560117997202043240474) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696870935) (lf 139648580960286) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685099180) (lf 9371909873022863589454) (lf 12685099180) (lf 12685099180)) (node (lf 136905372803301) (lf 8560009903114404757516) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277089) (lf 1153025969352065062) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646727) (lf 3391845) (lf 1646727) (lf 1646727)) (node (lf 7046766629) (lf 9150548926545760272430) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 140747018821646) (lf 13893198019) (lf 13893198019)) (node (lf 1657386792662171696) (lf 78071634526222) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805715085) (lf 927828393717252126) (lf 10805715085) (lf 10805715085)) (node (lf 61026184060943) (lf 1080977167783411766) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106587207) (lf 1022418281489170468) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 6936768487716607623190) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 16912449564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 136353267253326) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876195) (lf 17181925464) (lf 1876195) (lf 1876195)) (node (lf 17249050865) (lf 738678305993293856) (lf 17249050865) (lf 17249050865))) (node (node (lf 105014166282383) (lf 9150620975343705309214) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 8412697199984778100822) (lf 140200551866527) (lf 140200551866527)) (node (lf 909387) (lf 1153022669072302092) (lf 909387) (lf 909387)) (node (lf 3359023) (lf 1153024870511509552) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 101161378742328) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 9372026978707803340900) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584194661) (lf 666610816484802574) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 11611234467) (lf 13690830900) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 124804636803094) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 927853682484691020) (lf 29139004465171) (lf 29139004465171)) (node (lf 131403384938639) (lf 112162668904506) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248486510616) (lf 846773493613166640) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153058410315186360) (lf 82469546819606) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944730714125) (lf 1035953265466703900) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 139653278580836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 855771896305139744) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3342663) (lf 140750105575484) (lf 172037)) (node (lf 125905692565667) (lf 981880382318608430) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 1022413881831981068) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676909) (lf 693632414249074702) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 1035947767908483124) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679561) (lf 1022421579353014298) (lf 1679561) (lf 1679561)) (node (lf 8389599349) (lf 1153024868632461332) (lf 8389599349) (lf 8389599349))) (node (node (lf 711652314142883974) (lf 11677319196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 9298086856935755857978) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 137453652033690) (lf 101161714303032) (lf 137453652033690) (lf 137453652033690)) (node (lf 114852565098911132447113276) (lf 738675007458410522) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 8043618172535514284062) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8855419052257054507084) (lf 1548349) (lf 1548349)) (node (lf 66527500755045) (lf 6936669403027247153164) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277079) (lf 140748494979108) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139269) (lf 3342681) (lf 17180639324) (lf 139269)) (node (lf 783718705347707014) (lf 131953073193006) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 1022407284896333838) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 7010591488410552565774) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842271574514024582) (lf 3473791) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488486564) (lf 14630469686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 1130507970812559392) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 6493974572352735019030) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 918836583665713180) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 119860458373196) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825364418639) (lf 138001460723774) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310388927) (lf 1153024869035114522) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 52231030431771) (lf 8855364983772758523934) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564735) (lf 9150566958536455831630) (lf 1564735) (lf 1564735)) (node (lf 9150666052579048063176) (lf 7010510422517748121612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195173) (lf 7010591507102250238000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384601) (lf 3359079) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 8486529190285791756334) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 17248952557) (lf 1153049057485979662) (lf 17248952557) (lf 17248952557))) (node (node (lf 1319057) (lf 1144009971924451374) (lf 1319057) (lf 1319057)) (node (lf 91276186993368266130636814) (lf 981902372551442486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232775720983) (lf 1022425978070679588) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 6936804516513626652694) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120407194820755) (lf 963883575726948380) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 125358687682646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 17181728860) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 6936768493214165762080) (lf 3195139) (lf 3195139))) (node (node (lf 105014031999119) (lf 9372026940224896368670) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044446) (lf 9371927891819419615318) (lf 139650796044446) (lf 139650796044446)) (node (lf 614443) (lf 8560136003903971360780) (lf 614443) (lf 614443)) (node (lf 3178801) (lf 1153030368069730352) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 855787289602146364) (lf 1138823)) (node (lf 11476967587) (lf 138550008840236) (lf 11476967587) (lf 11476967587)) (node (lf 13758963909) (lf 9298276032309361573990) (lf 13758963909) (lf 13758963909)) (node (lf 8389501029) (lf 6789077437138304417806) (lf 8389501029) (lf 8389501029))) (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 15301640244) (lf 11745452171) (lf 11745452171)) (node (lf 13893198023) (lf 124804636852246) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 720657310548230164) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931263069331460) (lf 1144031962157006934) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1794139) (lf 1022425978875985968) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 140747555438614) (lf 1007707) (lf 1007707))) (node (node (lf 51129237069837) (lf 1080990361923141660) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (node (lf 108203214782563297027211302) (lf 666609716973174796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 891800693324169248) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3490125) (lf 140750239760446) (lf 1220741)) (node (lf 1026913085091496068) (lf 1135002771930923054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 1022421578413490188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 6936696425724523053070) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370651179753903570950) (lf 3219847) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460059277) (lf 1080990361923141684) (lf 103915460059277) (lf 103915460059277)) (node (lf 1974473) (lf 124804905271322) (lf 1974473) (lf 1974473)) (node (lf 8389566517) (lf 140747421220884) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191810515078) (lf 3624304668) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961228892078224) (lf 8855401027962940342330) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68725718605901) (lf 1022421581634715708) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 6936768489915630878746) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52229017165851) (lf 113260301500446) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 9371981929517390020684) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642341) (lf 1153006176397639692) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195163) (lf 8560081975002093977638) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335889) (lf 3473755) (lf 335889) (lf 335889)) (node (lf 1035923583015338118) (lf 8855355985369596788782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1130507969604599822) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1153022669206519822) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 117656804573212) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 16643981366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16376283332) (lf 137999447457824) (lf 16376283332) (lf 16376283332)) (node (lf 7986798679) (lf 720658409657204758) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 13690830876) (lf 12416393365) (lf 12416393365)) (node (lf 33538661720085) (lf 136353133035596) (lf 33538661720085) (lf 33538661720085)) (node (lf 12913288357382309134366) (lf 124807858061382) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 1148555360443678910) (lf 882790195534528538) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52231030431759) (lf 9150548917749667250206) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216705583) (lf 8855473096552094679118) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150666052579047833768) (lf 792710506405560332) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227943) (lf 1153022671488221232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 3506535) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 9150620984139798331438) (lf 11879653541) (lf 11879653541)) (node (lf 12249124504285601153092) (lf 1022421578950361108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9445818464107210014896) (lf 675621314140225556) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812111379) (lf 119855827861558) (lf 1812111379) (lf 1812111379)) (node (lf 97318524510375) (lf 1135024762163740726) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215151126) (lf 1022418281623388198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 1153022669743390742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 120409073868947) (lf 1080977167783411740) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076773038304280612) (lf 5534662810227242549260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3482023) (lf 6936804522011184791584) (lf 3482023) (lf 3482023))) (node (node (lf 855771900802187406) (lf 95669054717996) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5033730115) (lf 9298276023513268551766) (lf 5033730115) (lf 5033730115)) (node (lf 1941707) (lf 76971988680716) (lf 1941707) (lf 1941707)) (node (lf 3375413) (lf 140749300285488) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 1153024871048380472) (lf 548869)) (node (lf 10625473221738958618640) (lf 11543167020) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 9298194960918998990938) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 1153049057351761932) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 3260777) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 138546787041332) (lf 15637881001) (lf 15637881001)) (node (lf 13758980237) (lf 1022405086409916438) (lf 13758980237) (lf 13758980237)) (node (lf 974947) (lf 6936669407425293664276) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 16643981317) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 1144034160575987766) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211594469526) (lf 124805710544934) (lf 118211594469526) (lf 118211594469526)) (node (lf 141303956283577) (lf 846759199626461206) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981886983952621706) (lf 1080981565829988380) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16644513944) (lf 136354072559706) (lf 16644513944) (lf 16644513944)) (node (lf 134705812644005) (lf 639588119208902668) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211529) (lf 8560118000500578123808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3227973) (lf 891816086621175868) (lf 1335435)) (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1022398488668962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 675618015739559950) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098436) (lf 3473779) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 981896874993221684) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 1022407285701640218) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 6936804515414115024916) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 1144040758250029158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 139650460008506) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232909905947) (lf 846777891659677752) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056379) (lf 6789122479731647971354) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477261) (lf 94568603549726) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276699) (lf 139654620758136) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608413863) (lf 7010438364923710062604) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 140748226527264) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3473751) (lf 108857960136774) (lf 319495)) (node (lf 56628540203047) (lf 9371783754641110941742) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 124803965763596) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 1153009475066789902) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955787) (lf 3473789) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812916909) (lf 12482723894) (lf 130304812916909) (lf 130304812916909)) (node (lf 1761491) (lf 140752723329050) (lf 1761491) (lf 1761491)) (node (lf 16980549861) (lf 6936669408524805292054) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 442396) (lf 5972893719) (lf 5972893719)) (node (lf 3557187603) (lf 9371927876426256826426) (lf 3557187603) (lf 3557187603)) (node (lf 1567320846287716380) (lf 103360737542204) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 14093884496544902529118) (lf 828746999737548826) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52229017165839) (lf 131951999451166) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 8855401038958056620110) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803303) (lf 7305631306099873546252) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178785) (lf 846767995585265702) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187975) (lf 3342687) (lf 1187975) (lf 1187975)) (node (lf 7046766631) (lf 9371873826633658515502) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1044959917650018318) (lf 13758980291) (lf 13758980291)) (node (lf 1974385) (lf 855762000834707470) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 131948911755271) (lf 10805715087) (lf 10805715087)) (node (lf 26941189316623) (lf 981896874993221686) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376168596) (lf 1022408385884373028) (lf 16376168596) (lf 16376168596)) (node (lf 16712130775) (lf 738672808435154966) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 15435874332) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930791) (lf 125358150811726) (lf 34638441930791) (lf 34638441930791)) (node (lf 843875) (lf 15234465880) (lf 843875) (lf 843875)) (node (lf 17249067249) (lf 140747823874074) (lf 17249067249) (lf 17249067249))) (node (node (lf 105014166282395) (lf 9371927861033094037534) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 9298276019115222040654) (lf 69823216607263) (lf 69823216607263)) (node (lf 893003) (lf 828739303424589836) (lf 893003) (lf 893003)) (node (lf 3391789) (lf 846773493143404592) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 8560145035292481929272) (lf 548875)) (node (lf 10805829785) (lf 113261241024556) (lf 10805829785) (lf 10805829785)) (node (lf 55530505183301) (lf 9372063002007264231514) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 6789068429939049660430) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3441003) (lf 11476787339) (lf 11476787339)) (node (lf 3154468899) (lf 981886979388424244) (lf 3154468899) (lf 3154468899)) (node (lf 1062962225558880396) (lf 1130506870629826582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 17046741118) (lf 12013756563) (lf 12013756563)) (node (lf 96218744414351) (lf 1144046255204073526) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882073) (lf 140748629434406) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 1153025968278323222) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888236557) (lf 1035947767908483100) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 846764697184600096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3211591) (lf 140750105542716) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 95661135921198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 1022407284762116108) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177901) (lf 6936669404126758780942) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 1026938369496236084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695945) (lf 846761398985261082) (lf 1695945) (lf 1695945)) (node (lf 1728691) (lf 1153022669609173012) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 981871586225405980) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526737) (lf 8043708259921224646714) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584816600607743361050) (lf 124806918504504) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347516) (lf 720660609083113498) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51129237020685) (lf 963857187447685150) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 9371873843126332932172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870067985174806694) (lf 5903651734897633214476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 1153018272636338212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3227993) (lf 17180639320) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 119858445107246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 1022401787338113038) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 792711606051405838) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 13690830902) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1022418281220735008) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 8559982887014198624278) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 131948911968284) (lf 3825475609) (lf 3825475609)) (node (lf 102266595197074) (lf 9372062984415078187066) (lf 102266595197074) (lf 102266595197074)) (node (lf 69825364451407) (lf 1044959920737026108) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 1153022670011826202) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882915351) (lf 8043699237328807100446) (lf 52228882915351) (lf 52228882915351)) (node (lf 16912982202) (lf 8412697195586731589710) (lf 16912982202) (lf 16912982202)) (node (lf 136904835899561) (lf 1153009474932572172) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293473) (lf 1153030367398641702) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 8855419035764380090414) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 140754333843470) (lf 14698537163) (lf 14698537163)) (node (lf 17248952559) (lf 78071634558990) (lf 17248952559) (lf 17248952559))) (node (node (lf 11879456909) (lf 963857190736281630) (lf 11879456909) (lf 11879456909)) (node (lf 25841409253391) (lf 1117005965339246646) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587159) (lf 846766896543399972) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371723990) (lf 792716003963699222) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 85232590957989897477251090) (lf 17046683676) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 93696104730989123407855654) (lf 138552290541646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892579) (lf 15234482268) (lf 1892579) (lf 1892579)) (node (lf 17249018097) (lf 7010510433512864399392) (lf 17249018097) (lf 17249018097))) (node (node (lf 87421577519247) (lf 9298194927933650157598) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551768223) (lf 8855419057754612645974) (lf 140200551768223) (lf 140200551768223)) (node (lf 909355) (lf 7010609501709550452748) (lf 909355) (lf 909355)) (node (lf 3408175) (lf 855780692532379696) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1044936275599786040) (lf 1138821)) (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 9372063007504822370404) (lf 13758931139) (lf 13758931139)) (node (lf 8389533805) (lf 5682272792713718054926) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 13825065012) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879339946054) (lf 124804636835862) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056437) (lf 7305631310497920057364) (lf 2056437) (lf 2056437))) (node (node (lf 29139004497941) (lf 1026932874287022156) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458745999) (lf 113262180548666) (lf 131404458745999) (lf 131404458745999)) (node (lf 12691900403601495359512) (lf 1022420481317765168) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410180968632) (lf 82469681037334) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537051025429) (lf 1080989262411497500) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 131956831289446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731273252903) (lf 7305577262904345001996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260685) (lf 855771896439357472) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3375437) (lf 140750105591868) (lf 303109)) (node (lf 125905692598437) (lf 1026916379263402030) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 828739303894351884) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484301) (lf 1153006176531857422) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390292621) (lf 1080983764853276724) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 1130507970409906202) (lf 1974477) (lf 1974477)) (node (lf 8121131109) (lf 855765299235373076) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 1026916379263352860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 9371873833230728282170) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 137453651968154) (lf 1044959920468590648) (lf 137453651968154) (lf 137453651968154)) (node (lf 141304224719037) (lf 6494001596149522546714) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18144022454295) (lf 8855274911780210950174) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504365) (lf 9150566957436944203852) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273498697) (lf 693631314603229196) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293463) (lf 6789194543922755797030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335877) (lf 3359067) (lf 140753058463838) (lf 335877)) (node (lf 8486285992611741450374) (lf 136351119769646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646789) (lf 1022408384407977998) (lf 1646789) (lf 1646789)) (node (lf 16175194287) (lf 828740402667782158) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 15301640246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1022425977802244128) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 6789122477532624715798) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 1026922976333217820) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286613) (lf 125358016593996) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641437727) (lf 104460249186366) (lf 52232641437727) (lf 52232641437727)) (node (lf 1153061709118619886) (lf 855768597770256410) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 34636696838159) (lf 9371873817837565493278) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 9298140911126400680014) (lf 34638576148527) (lf 34638576148527)) (node (lf 9150666052579048063144) (lf 747674510131773452) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260709) (lf 828759094633889840) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646745) (lf 3408231) (lf 1646745) (lf 1646745)) (node (lf 11879653543) (lf 8855464071760653877294) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 1022418280415428628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 5903633724897170210836) (lf 17248952553) (lf 17248952553))) (node (node (lf 1450129) (lf 1105972) (lf 1450129) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 1035945568885194806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 124805576359972) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 7010591492808599076886) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008776331) (lf 981897974504865820) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 127558583386206) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260675) (lf 792721501521838112) (lf 3260675) (lf 3260675))) (node (node (lf 7010483411371519295630) (lf 9298275992726942973982) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1144019321196232862) (lf 8855473100950141190230) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 109412288176133264657432618) (lf 1153024868095590412) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211569) (lf 140749300236336) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1153025970828460092) (lf 1204359)) (node (lf 12013838499) (lf 139649520484396) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 9372063008604333998182) (lf 15369609413) (lf 15369609413)) (node (lf 7315693645) (lf 6936651389728249266190) (lf 7315693645) (lf 7315693645))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 16107044916) (lf 12550758563) (lf 12550758563)) (node (lf 13893197967) (lf 1044959918186889238) (lf 13893197967) (lf 13893197967)) (node (lf 2056439) (lf 1153009475469443092) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 1035947770123173978) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651726) (lf 126456320278586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52233044189267) (lf 124806381633584) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007675) (lf 1044917583902130198) (lf 1007675) (lf 1007675))) (node (node (lf 51131384569883) (lf 1117019159478976540) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 136355548954736) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777095) (lf 1153002877862707212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260687) (lf 87967104958496) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3440975) (lf 104459913625662) (lf 1351813)) (node (lf 1026915284114751620) (lf 102266258800686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489772093574) (lf 1022425976460066828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523751535) (lf 7010483402019495477262) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511141) (lf 1117019159478976564) (lf 103915728511141) (lf 103915728511141)) (node (lf 1974417) (lf 137999044804634) (lf 1974417) (lf 1974417)) (node (lf 7852564533) (lf 140747421237268) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 102258474123292) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 9150548933142830039098) (lf 1466419) (lf 1466419)) (node (lf 51133398229021) (lf 882808887701962812) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975676) (lf 792718202986954778) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 18144022421519) (lf 117658348077086) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 9372026965513663807564) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642281) (lf 6493974566855176880140) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244315) (lf 1153018272770555942) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598033) (lf 3490139) (lf 598033) (lf 598033)) (node (lf 1384489) (lf 7896134300734210031662) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1022425976594284558) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 7010609502809062080526) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 125351036682247) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 16912449590) (lf 1433647) (lf 1433647)) (node (lf 14094467220) (lf 124805307940896) (lf 14094467220) (lf 14094467220)) (node (lf 7986798647) (lf 720658409925640214) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 13825064988) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 138552156323916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2105505) (lf 124807858077766) (lf 2105505) (lf 2105505)) (node (lf 141304359002361) (lf 891797394789285914) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 86441664369572614550798358) (lf 9298122870339612098590) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216705567) (lf 9150621001731984375886) (lf 69823216705567) (lf 69823216705567)) (node (lf 9150666052578913616040) (lf 792710506539778060) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260711) (lf 7010609521500759752752) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3539303) (lf 1006739467) (lf 1006739467)) (node (lf 12416524453) (lf 9298276001523035996206) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 124804502585364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 675621314274443284) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 139647037456438) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155307) (lf 1144031961552699446) (lf 105015240155307) (lf 105015240155307)) (node (lf 103367511432038389123694614) (lf 846767996055027750) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956300009) (lf 7010609507207108591638) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120409073868939) (lf 1144027563506122780) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289750265880) (lf 139652339056726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076771388835266596) (lf 5903597691702104670220) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 7010591498306157215776) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802154638) (lf 11543150636) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5570617411) (lf 9372062999808240975958) (lf 5570617411) (lf 5570617411)) (node (lf 1941675) (lf 76972122931212) (lf 1941675) (lf 1941675)) (node (lf 3391797) (lf 1153049059767681072) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p31096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465e1ed8adea32b1a7c34b85d10e19464e07a807aa3231a7c34b870ca31f41cc404518d8e4e0f3a8c5c4470f15437603290dd10a11e2e032878b112a214428d485f80960c8a0c3c6d90a961314295885f10d2206c46b83950bde1d3a0c2c187004a06128c4c54f179520761988657063d139e1ca881d0a61102626784090871137e26f869b09cd461e392865f08de1d743518532a30b102420084dc903b20744108860a3071c7c1ed9146a2e31b848b850ed8e4a43b28c0c72121d9211645a8844a21f1324299488b8bee19a4887888a908721a442150a18e3e059c29f90a0a2ff208440e487b913e21ea87bc5f721ee2062879c71f07b643ca8bec71f06920f641c8517b886e16a2466c8cd10261d2638d87490d160e428bcd08f117d45de192831aa2eb446c30850fb8ace43ea8b9c6d70c8a1d1a8b8c12506e945be2128598a23b451488e516d8d3a0d2c26e8417006145ae141838ca0bb116403d505b88d2132429c446b8e4e416c1d8905d06960d3423547bb91761eea8b4c7cd22cf4374032505b8e4e183c14f82a120b54596429881190ca20428b1c4c509f9458639383eb0eb5457e2d385daa2bb18fc3a34891912217da8adc6530ead43d6375875691831c9c29a86af07651dee3bd88c08f07150438e88cd11a21e0c3bd88bf10b243d42f38732a2171c742308623221545663c188bf0e5d455e14d8610a2ab1c9c14d83eb0cc21d7435283b2a27b44f44225153898e14228a8c69d0d5e13828a7c72705360fac33083ab0d4a1d7242bc8cf10ad447638e852d0a5617b488e474d8e361d328a6c64b0e9942063939080a297194c3ad51498caa430a8a3c6db0e95451638c88cd11a21e0c3bd88bf10b214b429585e70d061cb28a1c1090279450636484e08a1b132c266803086731c9c1f6875c866f0ce403883368a0f14343518506a27f193438d86db07c61d2289ec8b511a544ee238846d006144e63f991378e361b5c32287488b3b159c2ce513588ca4432899c27b04ea163a898c56f0ae6095a446c783111617da17bc5f705ee223446187eea25f1cd4896c5f7117e233c445477f8efe217a895c541224d44a6311853d224f153c38d91250e5a22fc3c18857119a41fa892c54f08c6192c38d867f0d061d1c8458528a247230c42c446b88ea11cc018446788d6119c018508ba1162162890c02d0305447e87f88d2a23b1a243a3511b8ae215cc01851198db215543a3483b913e20ea3a0c6370e81445e30d845f222b027424051139182230c44c5111a0c2225a3f6c61b21fa19ac3f6910f919e225a886c63b2185442e468877b10b223343c188bf0a7a1cb43418528a20b15bc88251098c7e441e38d8748a20b17f4365858ea20715b436386310b1d4406065829b07d20c7a40ac56d0c6a430a3f9d0e511991df62b3881510321dec3be87ef10ee224417d859d092617da3c0c7810fe543fe45a8878a1fb0a2c19382f6870f0e1c2fb50fb884a1672871c74f21c60bda87cc5f710ba43de44f8890a10b42143a750f58e3a150429486830e6143ce1a48390a1e317a42fa866d05c61262877c29106920e623a3c71b0e8d43b6364873aa1d714a4874c48110ae233c41b50e790ae439646788be8fe3227c3f850e38fe2227c46a50e184aa197412c50df8076434409050dd912a1e2a86dc4010875436601f8275043608f286bc7a521ab22f43e44171899e14d20b7c171001a05ba869c0df0409434608381050d61433e22984a10981433635286af0a09432e01e815d00f5432610d823aa18f014420384650871431613b827505a9430e39382970c21430632d84650c210b3e01d82cf091a02ba85fc04f04f201ea85ec10302ba048285dc15f042542e6028845500f542de08884c9030542d639383f4a16715bc39186e90d6142c60818120a15f02ac056863b05a91c2e22d870b0cee1772055c03b015542b62fb859b111a230c43b47d5917a1f52855c275009e086c12c4303860642a6027827704b520b645d882ca14f12d403d50a58e32428c296839310ae1a143c188bf0e69428e38c881310361e0c3bf88bf10be14ac29686830bce1cd2850c3970d2214ba84fc7210c621b1c39e509d8e361b6c1f2874ea137116c03d5099a12e1cd445f8783102622841c885f30d25425e2f185e90d260e4484ac8a5116a205a83cc4c910731c9483c44838fd220e415885f50905424e33184a8a12305d40bc8030a11f233c409508d8e360d2436d839920ea1d22845c77b11a1422621980308563189c15850878e360f7432682910e9a421683a83948aff159435f86210afd420e2b6858ca1030eb41d7869d0bfe1d0a83fc71b0c96118c3a386890a5141f60b4839883bf04940ef507b8e4a133c83cc46f0a6514ee392853aa0ef15b420f8592a0e31af431283c50e5d41b638d90710f0622fc83688150ef623443a5874d0cfe1784397506d87261a14836507591a241ce4618814a0e31c6c40988cd07261a2c3a542b1813a0ac2837c343072115fe115857ea0db0e542f4872ea0d711642ee50698e36215c42c87830ef622fc468872d0bc21d1a29dc46f099e14ea1c3c8c311190e161c380750709419e35a86230e5d41961a48396a0c70d2c12c5061919e233282fc6c90e85417629c86af0761416e29c84d509ae00c282cc4070881175e0378075067917562ea80790bad) (ReplayFast.packedGroup 6 0x4a60228128824f0114093411b806a046a05dc043017502fe02180be817b010c05e40c38086030a060c0430181092e023824a849b011c1264249808e092208ec0350239105601c8414849f011c1274119806a0462442c71f20c910a602484288857012421544278092109a216c04908591d2e38d874a8b37159c2cd47e791861f9a436c8c310d91e3e467878e90eb233c43a4015912a0052414c89510511f7e44a87de8faf22543eb4797912a1e5a434c895110d1fe644a87f88f3f22543cf4833912a20ca418c8ad1109209e45688268fbb22b43ee47b3915a1eca3d3c8ad0f4d208645688308433208410c480f9042203a403c821100d1f1641087c4909321a4424483d90d220f23e1c8690f85224644f88909113227c44e486f916a22ca400c8b51001219e45a886e903f207c4334863903e218a415c81f1055215640f8854906b207c41a486590ca22223fdc8650ff51f8643287e08fb321943ec4775917a1dd2412c8bd10491ef645e87bc8ee722ec3b947db91761f6a349c8ab0d25223e45486928fa3229c349478f91421a4a2fbc8930bed1e3644785f684331f4410c40658f1e01923c3c78d00c91e163c380648eef1e1403240158eee00523bcc77900291dd63ba8014a10b0f74326871b02ce0a44842520b8aa60f7c0b483930d221c6c1ca85f50d1617bc3a7920991a2216646188590a61453638d914c87231c7c1c843998e3e0e621c9c71f07250e5e38f83968e5b1c6439647358e321cd2399c7190e65419e38c90668e9f1c6c3a7452d8e3a14b2298c71d0a6114a638e85288a571c74295452f8e3a14ba2bec5650af947e602891f8a3eb012c8fa51b58ade46d2204c05108112076149881ca2971c8c8a5515b8e46456a8b0c66122c143d639190f4a1c3013c870505f8e42417a899c56d2265436e02890daa203198c8805143809a450a3a0c7210e814466325911882e31c940b850c984ea432285ec03d217942c601e90b0859f03c4167470b850e1c2a12ac04f04a9095e027825684b3013c12c425d809e097221ec0510879110602884408877014421d443980a210e221fc051087d416602890588eb31c8c3ac475b8e461d6a3abc7230ead1d76391875c84b7013c12d423b807e08ea831c04f20c514de39285368a6b1c9429a43b38e4e0eca299c7250a6514e63928538a21f1c94887473f8e421cfa058c03b016102b601d80ac844b15cc1124121807a0482068c04b01a1035602580d48b5f15bc2d74137809a04da09cc04d027104f6026813c8277013409d40d38096034a066c04b0199033e02580ce815f00ec05740b3807602ca09ac04d0269163e2b6858e8b5b15bc2d645ab8ade16aa2d4c56f0b5108e601f8238848300fc120423d807e08f211fc03f047d1086020842087571c9c1d543ad8e4e0eb21d7c727075d0ec639383b0a0e31c6483845918ada16422c9c56d0b251d0e39087428e7b1c8439e473b8e421cea8fdc04b23f5416e392905a804300fc010458d8c521632898c04f22611dce3b98014a40f0334047920581221842901c60b05420a7c358920189a2134c01851ff8c16182404b911aa3fb3ee47e9836b1dd947ee075849f23e947e624e8407087547de34c86a10e1947d604880cea3e7012c027831ca3e31b0c2e6870ca3df188411582aca2f71b9c32a856f0b8e45ea8f6c0510a0d47ae73482e71f9947a637391cf0a11479e37391e58d8a1c428d5c02908e246aa8f1c4c709c51c5e36284e28e2b1c5434a87169d6f37e475b81a11f29031e23880c7012d47860c681a11b6d477e36284c90d6147765cd842516f9476e8ed81a5035236728edcebb034237fa010c06b004208f274acdc51d2a06bc7ca51d9803a007c0c151d78d8a1c32409c71910254756830886aa3a7159c32486df048e166a466c7191199474601e804109bd473e34d8710a39b159443587fd0afa0d7c2d883770e1d472e35d861d0e5f1c6439747eb913e1faa8e4cfb31d6a0d6c80351c7807a00fc63d8cf106b634a28e2c7bb02d51cc638c8730a0df0a4483742b5856a18428e1ce9f1b9e065479950e5898a152c29548cd8e5e43944664841913e21028e0c54b0e8d46fe8ac8dc3032a3ca28acc18d034236d2409d159102544e638c91390e5d46f638f829107ae0e42438c35f100721c444f8802914b22d426188a4a12b425434951bb84c2342a8d8d1b100c946e603291b1014d46de19883d2a36b19442d5458d8ada163243cc879116a20fa2c6c6c30b9a16328ccc89f10e10fde391872706120fda8cac9b123230f9456351898c8a16623c4c8ad0f1201926b6c86f116a23126b2c15900f5344642587af91761eba650c87b10b9228e0af91988d2f230c45186928c0746442e991950cf212fc301869f0d2e1c4435390cb09c131be10388f1a3121eca301cd6d1a4a1a9c34f860d0c060134025804f00a232846378d11063a359428582e709ee23c28d9c84d0f4b22f43d251b1a3361e1a427c84f115a46be3e5820ca35b1fec43287a0a1ab03ec09450b58e4642d23c9d0d50f2546ae21e84a8a35312fc03d4a8786860d24543480b916a202a8d3c6bf234b22d4452c8a50d25468e1af87ff91861ffa8d0c8ad109d1e6645d8798a33f213c8c4c8ad0f952f5e5eb918917e52f5e2a5855517ad465e8cb8b24a33b21ec40c519b917a1e4a8ccc0f300f5)) (q (ReplayFast.packedGroup 6 0x4629c1c8350f714e061fd8410a6ff01bc05653698cb21d723e9d3690fa54be603a92f8a6fb115421f537b8d2a1a8c27053798cc20fbc3ad53778c764b4a9bac82b0f594dce2248788a6e317f430782d4891b121c2468610a6df053407d84f702554db625180d0a6d721ec3e853698fb6092a9b3c10f0d614d9607d8118a6c7046498588a6a6c3087c11e535f850200ac868935d8b0e08f29adc27504a94d662c485dea6af03f40ca8118a6970d6c9a55355810e02b29a9c43908764d463768508a69f024c0c1534d8876170c260534b80c2018c118811d26931f643d5534786d6085c126534580fe02f4050879ba3361e6a9a1c0ff02da04a43d987bea683021407280ce8e931c7c99f8891103223543a4533f8d0e1a3c99ed107267741d41c85339811203c4056520188de14e2844d201264a14140999088a66f09f411e505d8082417299ad16700ca1ed441a812b0022109a999c4cf0a114cc62a59084a65f21bc37c52798a9649e2996c5e1220d4cae3c788aea65335b42bd5327810602f240fcd5b1a0e165c6b5438b80ee01e41c5455d8aba207c3dc5325a4021422451c6d7226e447c45153238d4a1abc284532180ee0e2a872c45121c94c7e43788d2845b085c116531d877a250298dd31b076e0ee4499531b94160f0c4a95319861203a419a5317878e24ca93ec3b124fa0eb298ac29726224bc2989c297075d4c4634e83b0a61f03b4059530d82ae04ea985c7a50f614c2632d8610a60f021c0c15305811a060a981c64d0e9d4c061d9834d02794bfe1369166a5fb1ad439852fb8f2e1ea297cc06f06754bde14d83b2a5eb1b3c3a552f382c20ec2978c63907961cf2977c6230e654bb60848136a5d70d041b852e9824a0dc2973c6070765428632690a0a5cb08ac35f857c91270f9444952e386824692970c5f507314b7e1f392daa5bb0eec45452db8c9a1d3296cc6d123494b5e14982d8a5ab0a4c18f52d385261842968c22b06bd4b3e371870ca59b19841f5875ca5970e8c35852c9a27618423c0c0b908be0bec3c085f6a58f0f040b392a2a407480c1d84a2b8eb21d6c3528a2aa58b17c429452c38dc61d62960c6e50b5d4afe3268a7a830f059c0c3524f8d7a493a917c623245d4af635e906922394aee0aa8134a5731bb42d552b78ace1b7c8d252b587b22d2a959c165256345143a552af85420eba956c3c70d7a1cc2955c5e30e594aa63c788bea2d345a410252a78c1e0b628b1c1250dc2458a952c34907254a8e8518392a54309e412d529f8b62163a515c6070755281650283c7078628aa502cac3079228128bac17f02fa0ea48ba529d8bd61d1a94dc4e109be4a663658420a52f13249355295898e1382949d0e70a594a460af838aa51f105c26e528d82c60e4a945c39f03093c5e375875c9cdb3c5c0df8e6ca513055c09a528786860e5a942c28d07294a0e1cf83f4a503132482d817f21a949fe14b83aaa4fb0a6c1fc527b8efe235c3a552798d9e1ad489e527791a21dec39652758c3a1aec3965273811e0352938c29f24df0a84286526d811202aa935c4690a6549a629f852ca42b171490a50eda21e17f487652678dd219643ab513da0d214a42f385ed0e5a1fcc3a344fda27a13f2932c72d0bc21d1a931c5b1084616a2930c4c909b9497e3f9872ea4bb19742d4525b880210e292cc72f22f20e4a92bc40d24ab131c26e525382ba0e0a928d1230a51493e1e38734a49b10444158064a4971adc2bd524990ea22ba923c69711a1491614d8322911f1dfc44752278c62489a921c08d019949063bd88b0a25f117c897523f821248f60ac8134a2db45b4016843aa4770a1c2ec487d8d6e16d437c4849850e1772421c463098a21dc43e912310862124298849b039613fa3c3c7fb0f0d48e60ae8120a46f0a6c1d55235a45e14b286fc22b21bd48ce04680d4a42b18cc90a5231a1a20482875d0eb20ad48be8738734a45b1324915c41f09b948a63d78776a44f1b1c84151478dce01d438a91470e21489620f84c70d961372911c08d019d48862fe873aa43f1b8c3ab521d8cc243d290dc6610eb54866311872ca42f18cc3659215883e420a909c6312301484635a920f8c4614f48e790e70e5948368bc8394a40f03ac06951e18cbe43d28efc6370e75473e262853d08c214a2897c71905220f0489751cd9c8e070471451b9850a17628d5c4630a5146260848134a2df1e1c3fd832ca2db141c28284d3026945662678532a28f1b0c2ec50fd8c3a1cd2878c65f0ead43be07480d2a1d7406437a904ea1cb100421e4387870e21da871c7730eed437e35f91cca1ab0d348b6477d8c9e1df285bc0332371139e38f84e6a15f193c87850a18e36438a84cc71d21d5425e38c9098a11b012c903507f803a46aa83ec4612141061e38f81868fdb0c9c3f6506f82b6437a832c03b215d17962f29096919f1b748b748c38a9e41fa45ec71f20f922ee1ed908c916b1a8c8e748b38e4a477a456c1a523c122ae0d1915891531c7c83748a7808a4352451c5672311228614188a2913f1c6c872489d8c8643f244ac3d721dd224e38d9146910f021c85b43958e3e0e522bdc5650af516662b38598845f00dc1174231806e08c2116c0370459104601c8410882700e420940a38066028a052c0330149027e019809e814300cc05040a78066029a095c0450255) (ReplayFast.packedGroup 6 0x81c8cf8512a5ff00dc0a38045089e4bfaa39c0fd033251c60a6946f823246cc289546d80520342a35c261042e08c2a34c28704fe163aa33c4c70e2d51960a080fb039e06649b15461a6160462003c83322ce001c21350d7840e435c08c545f81ee426aa2dc0390896459aa29c083017522ae4558d8b0322364aa25c2d505b603bc056519589ee327a676cced164e2b841ec89cc99db46541ed83df135931de63a8ced1a520d7463b51bb836a0fd25c6c5bb171933e6a2591bb19f1513e8b387a902315136040809ea66f15b42b9933698f70fbc3ae4c75a89a31ec1aa8c74a89b0d5c1ad8cf0a64315bc2b682872642176aa25c26d04ce339a638d44b03460644638544b98f60634658544381d20c2419d428f8c720a3c34c8742a86f007403380aca84f021406850c5a18a0962685d4271a46098c685542784e2099c67d539ba61201ea6b7c7b5025134e633c923a9a6f037c040945e9a23224440c8396998351046bc4c819ade064c6604c7f8c2a4e6a639c14302923254a0e8c7e851f0a3ca2a876b07090a3e31c8699051e2b062af873a957f055c0f58212957716cc5cf42cb82523444289428f8c72514c1478ccf059634e24d0c5b317310b2e2b6856f0ed634cc2ea8d3705962684a1b89958b7616f44ca42cb835206940c98c3918ee509c656428f8c723204a26828f05961bd455d944318fe0694a254abb8d3224263b6873a85970b2c3b6944e859718e48c0876b12110a3ea268c810ada15bc6728c730ed61db466d9441035e30b4165828f28b62afc55d85b315815136640944d19ca1dac3b6890928b71bd466c545781b2459aa26cc8128aa1dac3b6944128ae2424a2686f51976509e8588069284d515e0c9944b12115106a2189a09abf063ca304c81a8ae35e4a2b856f0ae61dac3b68c81007a357c4a0945b283a0964a20541d82aa5072a31c7990175518606f8081036e517e04f945d8f26081aa2dc03d1abe338c03a90b10242331407c8101193e06dc0a7890904120df43e387af024d32066b98ce3190206944a0890928b30df44a354578ada15bca2a876b0eda1752a2ac6392301514e3b69180a8a315b42b98344a89f1a6431c873aa89b512c0d48c410dea30e2a25cd330dea359aa24c6ab0d321372a23c025015951166568ca706b631c2a21c56f286e16ec4b35441993e342c69b836b128d50fe0a18128a87b01240228c92a2df038c8b7543b815a009409054398d421aac28454378ada15bc4cbc99d0b6a265aa1ac5f50a5d50ce2b68573050208f2a18c4570841509e01e9426934315b42b78999933226842d9899e921315bc2b685d5173225ac4848b91173e16cc6af542f91a250b68398392a85315b42b7806d00d617626afcd7319c6064c0d28d5f198a320403490b09abf35cc0c99428993b1e1c1944347a1b20c6a1a2c27f04790a3e6678cc906b631ca122cd5f1ad213dc64e4229866219f210cc28f048a08a41a28218822b04541a38360a8570a1c1c15429998a35cc0d281a919023124a13c103010e446aa12c56d0ade01dc03a85d8a8471b1c3a154218c7e1b3c883515f88aa457a86ed0dd0a25507e4198850869f088c1a7541d820204828afc27b22bd506e28984130a0720a442845018a02140c35854198f96082aa0bc27904b1505608081550271504e10d8238a8231b248ef4a378d7a1aec51b540f847a436414085aaa81b0d2c14f83aaa503164c14090828037006c94053ad8d6e4eb2a05c7010e0e1ac2a04c0e724850806026804b04014bce9798530a80f1b6c88353a5a74a22baa02c6c125e1500e29894018efe235c88c522fa39e14f491753ffa4be1d1a467c567119d4ff6873852ea7f71cb487391aaa7f3197c19c52418e5a490437b53f786821b843c753d7a7ae19a29fac15902754fce92086faa7e321d445f53ef918e4fb64448668a7d7133c2824437886e1bb428251c18db247029f4c77b0e5d46be3c491aea7cf18d416c53e58b7a1bda860c56f21814f8e206857aa7c345fc46c9106a0ef1b2c83b53df81c20ca404f87f7a3361fda9eed2490b314f6e88385ef07214f6637c93d790de226a9eac65321e94f4e44687e4a7a322443e853cf8af611f4439c83d10e54f361a0878ea797137426f86a3099a48e438853c98d46132c38693c788b210829e2c5c50e254f0e21291190aaa23549e0c841092d4efe1468390a77b107c2c653bb8b62485a9dcc76123014e6e31f86cf0b7a4e6c883526f8d5e4e3493783b0a76f11a4239842083bf0f940ef4a35899205ec29a4a338c2e4edc2a08543146a1cbc35e8a32946b150c2a083c7146728d494b8a32a76f4ab451853b58d4a0ec244cc86d11314cbe99788d2a76716f42be93b1a7561be29d7d199275b16f42bd53ab90da22c29d4d061220d4e9e3518712a74b41843a353a38d7a0eec39753a182f6416a9cfd1110e8d4e7620f84e4a7374444334487f90fe203c1ba5309805600940979324a18f10f421c90c726114e6609c9397821a042c3585395810a039405580ad268203349c9c4650cc64dda9c8c2530cba0c6a9c7c0fb02354b062ec92c10bbd4e361a5829f076120d62cb824a8fc718d42c7400980120282216c597049610b441a87e2a717116424f86110b0316042448420894f167c253843aa713037c019804501f61e143d29387834204629c2c0fd031a))) (q (q (ReplayFast.packedGroup 6 0x20a606b80df01b24d5c7ba8e4d0f4607a4067882d092252ec213467381ae02dc414812f0ce5431e37a851a905300b44148f7501b639347efc453094610e2414c0b701ae055c339c453292d02de0098feb1fca019475080f91dda02dca6281190f5a215422785128a2f04648d98516882b16542cb94b4816f3bb475084151fc6426c7ba80b71fc203d433940b79fca004c7f5844f00ca3a8401a83fb016e4d7c7d6938f06b63f4c3dcc15f070519ce750802521a2168624580ac8b0f06d4109441588a63bb42c384151fd206d47f2806501f2007c00c84f50386073c0ec81db02563dd479e8e4d1fbe039c92183130ce601ea2c3c04500263fac7f2844f00ca3a8401a8389003e00643da87b922ce215406b807b1fd213d484d8f750a32057c37a8fd2882b3bb47f28065061f03e4a62812885bb070c7f44065a18e3a82009cea1218e3f9418782dd0b0e0194750838901f2006408c87a30f521f6c41480f10b4211e42458fe10896516c9c0841508223f8c2ba801308aa42e48af85db1f721654125824d05be19cc7ba80db1c9a128ca13467382ae057c8fe45a185ba03c4a23458588b618d433985de861f0c3c86b42dda1ae0b74187c7051fd90b7675080650b0e376c86b8fe5029a116c07c81190f521a541c4802d061e168416e899b28b6111c7f08fe30b0a10e42ef84ad08410b76a4b8fe5029a017c06f80d91eea39340ab815f269a0b747f145a180ca3a8486b8fe50d2a007c00c939b061f03e40a681190f52161c1c4802d01ae516c7f085850bbe12ec21042dd9dda116c3d688550f461ebc01a80f9004a00ac0168d171a3613dca3b936f05ba145c0da91fd07f61bc406780cd0b420c3c9c58fe0a69b007c00c802d09464c269848438a1af009400f801900561434270440f88f2110c2ba840f08423f821c0c7ab10220e02032cea100ca3dd484dc1a51fcd0196750806508b604b4776909b21a3376c0d78fe685bb111c9af42d385a617fc16e509b82823eb41c480f9004a007c015803b01da02ac0af906505463f4c149835b02361ea43eb822d298504b600f81091e7a06340ca8f751bb6055c01d40659d42019477681091e7a04b42c1c1991fcd04b675080651dda431c2c3812d1eea055c2c1838901f2007c00c899b01ae426a863c14d1fc9161e01590c6825b3a840328eed02123cf40c681490b060e2407c801f003200ac68b8d1b0b0e116c03d812d218e266c06f80db294e376a863c049008e3f8ca638fb88b0f3a840328eed02123cf40c6814901f2035c86b81bd1fd1160ea5c85831fc10196a5c8fe100ca160e2258fe4894f1f241034065a1a23f8ca5c8fe11d4200ac7f294cd0472129c7e980650b0615d422a8141008a00d41c480f9004a00b468b8d1b0b0e1054411882510561ebc42687850f5a4e3c9a682bb015a431c274812b06fa145a9a6cddb05b20364149936d1c99161e0128479015a376c23d8fe680cb05040228035071203e406b877700ca459c4cd87af10aa1ea49c780f51eea06846ed94a9024e0df428d44a7805608e42c385750282011401a838901f2129c032899b1056105423c934d00de03d47ba818d2712043c79e53899a2e346c0c68f3d02225324358534d82820e240128019217202b40af8ddb27123dd2253c455003200b468b8d1b01ae42e40af8f7501be036c6ed8e4d0576128c253848d26995336015823ca97300ac9bf50d19d4200ac8688fe5016e3f849bfc589047902de27b8141008a00d41c480f9004a00ac1fd823d0aea104c4118825105a1ebc05b8784a6bf13dc022838901f200943d187a9105a1ebc8b380b7884e51dc06b8491016e06d4a5c50d1888e3f921c4c3891fa609cc7f5826b1f5a09947dc825f0056345c68d90d1299a4d7a868c01f003200ac012850d07123f4c1398feb04d63eb412f823d26ba162427145a18b42095c32b85dc87130e247f5826d1f5a00ac12f8239047a18d41338fb904aa0a4c16c9217004a4dfc1c1438984be345c68d838929a23a821c4c15d21a21b141c454d18226007c00c802b004a14341c294cf8d8a1382a66c5a504b1532e0f29394a1a3057486894c98e060e22281c5030a2520be215882f0825531e2d38258a98b13d47f454c384aa3ee2478c8f1041553060ca94b2a97f007c00c8457232552f607680aca97713c47f454b9819e3932a5bc0ad1bb552d612c8fb8a967020405054b18dd651ea637c143036e31bc09454af850e01eaa56c14504e6049c1bf88110f6d52ae2518e4ca5db078c97654a99a2e346c0da81bf294f4e5472654a5821204e2a51c08501ca02b2a50d34107d2509aa4fc4c90a69527632f875aa9370a1c1c65499810e41929b9c04926e5525e00c801f00f5005e00b801d00f5525623d80a0a927100c2105491801a0282a47c1210d8a4342a46c6e70dca10f2a45c04907f64932a44c5d705264be2a43c65b0b554e160a49384a90b04442648188811302240458610a2cb146c8b28380a8271624210427584ea504aa41c1cb05ce02eaa27c1cb264d266e01a944e92af255c4a183bb133552060f9924292631b2439f492b925624bc2a78930a8ff0394055403b807603b403d547d893e1294308482f904a20baa3dc65f0eb90c3635a872e86030c041868610a8f3110c0398823270211e4056547789ee04a2a3ac2a701454d6622c9358a33f) (ReplayFast.packedGroup 6 0x1b0c90a48a78d9648b244ac141114d1fd638f88948657037419594630fe9168e3b585a286431db41905309810a51fa954c0e5284d49de3749368a4b718dc82f51f988a2496a86dc45323f1432622890da807f00fc86451fd8cc6032c19151b387b64f848795193851a0f6c1c8518f837e070c72d515fa4ee501a889d25f280d275e37189d6a1af17842f4933c8a2b19742d640af884200a405745118d2e20241b740618a22018428a50d181e202ca863c6370e85136e434885089b3136426d86b0a13713dc07f812aa0ef507c289437f8dea0dfa003c04909ee4cd400380030f6a04aa7f5c045028e1e227f4c6c30b1d3f9632a833a9fc70a7418a92049fc303f40a681990231209e13981530f1110460a990c6801700e44138789001610427dcc0ef05dd3eb6303860f095104761ad811c8ff31fe43e64f3d81d60342776c28528bd024e04a80930c213a862cf84a10875168607885a09c9b44cc12c458b8912162c2104d1b898e4d4268cc21b26b52fd632a84650c5a18425e6c62308c214f423e49e782ae464a4f0c34906ea463c1c845038a0610424ebc76322b520a6074908c8f8b117c23e4673a22619b22d1c6c123bd160e9278341255115e637388b50a0914662b8856f0d561a84282851788a610ea279c4f313c2275c2a489e689e713cc5e6855117e913ce2ab854d17b1110e0ad8212885b036ca0c43218c56460218cc3210c0e0c6220ac6312845103e2ff874287fb234483992a483bf077c3e288d921390e062ac83808713039c91143819126077c3e188d685e703b4177c08701550b7630b93a2859f1ad49ff42898ca216a2096c6a30a65046e0b687bb0f4501960f3853680a705049b2401990a21462009cfe5081e145c868851709d2019400c8eed02023a8401a81091e7a004c03a807100f20e2407c802d08721244029811b1c9a010c041899b0f1206343ce8f750b0e02f208dc0530026019400c8eed02023a841c480f9023604644cd87ad008e21547dc851b04f209ec7e986f51fd5046e00c8eed02023a840848f3d031a110c0f48f7480a700b400980790a2e13a421c85831bb600647768fe909d613cc21e85950cb601940808ea1071203e4012802b1a2e346c24e84a31c9a014c7f5811b04fe10b41678fd30232184437a87a9057621a411f85750b81046e28b80191dda3fa427984eb00a63fac009806502023a841c480f91f5a04b413c8fd30dea0d6c1c0811a825b004c03c802d0a2e13a4144812d05b9014e01680191dda3fa40848f3d03a6020c029801300f2145c274843d0b2a10e4248806502023a8401a838901f2346468a8d171a3609ec14082870b463ee47d68fd3272e085c1ad86b3023610543d187a91fc21e643ed87730fae030c12683fd28d60bcc17783650af24f422c1c0d92955145e2168fe5081e019400c8eed02023a8407c946e881f103c7f5844f1fc9103e01680191dda017c03281011d42042479e801300e20e2407c802504f60a041438fb91f5a3f4c1ad8fe502361ea43cb87d7045a51ac151840f2982112c6ed8fe1091602ba221c0191dda040475081091e7a345c68d8195272a376a216c0191dda040475081090b063cf220ac01300e2009406c85a11bb5019600c8eed02020192187c0cf019a124416f842c803300647f242dd8872521c21e420982224d9a00cd4c5003104b6a468384823f01fc08f4019803204b47ba412f8c6641da096c55f1fd9047e06c80a0821b01d403882128033006479e81031d42050c07c82dd21365184a1f401981f206dca1f87af0f8e00640a1820881af1234056401983263f9a009cfe5023e00647ba810d1c9a004c0808eed02063cf406b8fe31fce036c0a181b701f200b40c9820718de1f1c27487990872124499340d780323dd40868e4d01b6004c0808eed0286040c79e81b7008a0e2407c9477088e1ed48b3945b00663f846ed80f101ad047e00c8f75021a393406d801302023bb40a181031e7a06dc022838901f2114c22b8fe31fca3f84a3b945b0f69043668b8d1b01d6035c7f08fe5021a376c08f87b1104a04b47f183fb2946112c23c8410825b03ac012802d08a6128ca51843b284e121c32e93770155047e0098fe502023bb400c8f750286040c79e81b7061d043600981011dda00647ba814302063cf40db80df031e081c06b8fe10026040477680191eea050c02283890f9a516c7f240d78026115c08f9496816f517405040198026056c0808eed003e006407a94bf1fca01ec7f0844308b6114c7f58fe309ee0fec06b8823016d035e015882d082902de01584130aea15dc11e8fac80270e2407c8025003e0064750803500263fac0328fe5089e02dc0848f3d01ae04340ab80f5297e01ec7f084531fc60124a45899b08f20654a5b410d9d4202dc0848f3d1eea063406b80131fd63f942278065071203e408684571336007c00c802d0092010c7f18e4d094603ac21c812f00f5043606b80b7021a004c7f58fe5089e0194750838901f2007c00c802d133601240218fe31c9a138c22984a301d61a54984807a81af19cc7f180d7016e004c7f58fe5089e019475080f9003e0064414807b025a05647e986f52976145a414c6731fc602dc0848f3d00263fac7f2844f00ca3a84012802b08ae3f841fd88291bb651e441690d7082b105421550d79fca19cc868d4bb1fc5)) (q (ReplayFast.packedGroup 6 0x117c446551588c65452abdc0cb03fd55e630382d8aaef18a484155758c5e0b5a996d32d0e594fb626a93ed0a6555ce31782d8aae32324956520da41a1cc2ab7c291072d518630a8890a8bf08e4a2f94609a23159c688556da1b20c72ab5d1590c0a43d2ab4c09d1bc1559e0bd8170aacb1bac3585563a83e373aab0c22706bd557e325845f0e9104de0aa8136aabb0eccaadc6a50eb955664649218aaaf1dec90c42f78ace192412382f6a67f1c6c99f55558a9649ec44f55538c9a441aaa8c63f0c2e497a9d4d3a9117d553e40b954ea67f4cfc34991a522fe553e46993daa67f17cc99f554d83fe07ec04680d0a2af195c8ab53d98cae4f62268c5090a0e134421d554b879e401aaa4c6eb0eb1551e7d38ebd0342380aaa2d0371cca0764784552baa560ecaa64c3ed02f65322aa1c6eb0671550611386c7253d54fe1f7947a8413024c104553d835a36baa9dc3cb24fd54e621d8506a79b1b549e652d38c720a3c9694015802a04a2a9bc6eb18f554d6375850498f7198463d55338ace191c2318890a5b3159c96c55318cae0fe2a97d08f2a5154b630486b0aa570a5c1e955298be61a3c1c855278b66501aa92c6e72665548e1e983aea74f1a6c9d35521832a3722974c6e125d1547e2d8840d2105547614d83e9075d546e37285a8aa331a743528712aa2f117c448512f8c46193c89755158c9e22423efc7df0f99544e02780510b5d544630782d684930924a87c7df0f69534e31e94d2aa1b1184240550b8c7a16ec368859aa7d71bac9f545918c6a1642a84c5bb0da21be2a7ac56729e9541e2378536aa0b21ec4674015802a1ed220cc02f0832511a41ec6410cd1201641e8804aa07021c0c4550183ce084a104c20903111a2e30d822b0b7a4ecc2be868b10e153fe98a8899913219a2a7ec8570a5d53ee0c68f48a9f3205ca7bc52f0be24692a7ac6dd23491de63ec8778a9e7196437485aaa9e31c7c42d8861234a45fc2f983989087109442188cea9df090c2d554ed805200b40c0418b8412062a971c6d525c553ae0e38f7ea9d31bb48da42af813a189c157433580ea01bc19a4edd9d6237c40d08f8c9c833b740ec8e409c7b38f476c81d91f1d539e0d681af1f1953962018476a9c7390c76f81d91f45398e7318f07038e387a731c1c3037e398a8c7d18f1f0a3b5c0ec8e3aa31f463c77d81c71c3953867938f85039e3b5aa6fce771d3a076470654dd9b9635fc0ec8da0a9b70d041b054d988c614c2a6bc6410cd95356123906aa9a716ec33554d1a17601c494854cd8a6a14dc357860f076153261d986070c1e1d743518538a98f0fac97b54c58ace1b7c1238510a9871b9c28454c19e923e0c0c78de6a97f4be4a4153b38c2a4ecaa5dc4610a5d52a604480ac9d2b4efc0c142dba896021c16d486b8f1e21aa207c40f07613a0ea548e83034a3a52a5cc5c5296f1b942d551218052448275bc07300ee084a74ace8303323c926caceb71d2a06940d48d949d073a0c0c98e8ea96b16c4a55c2270b1d52a67bb8ea3031a3cfaa53ceab1e9206546f354a18c0a14e29eed3dd0df1523643a8896a917175ca41c0f30425304e2dd8c12a8ff013402581fea8f30d0458748c182f623043078536a8ef303c5f4854917fd51d65f28c0b0a922feaa37c6050a65518e1a593ad076551862ee858ea8bf511c03c84590472163a835c6d10c7a16ec2cd92490df1164e899858f20d6164aa2ec0cb03f9511e2c99281047150fe43d859ca84f0cc4880542385360fa41d945f788c217dc448917f10ba41f2928d1c1098a152c92888d0a83f021c058541988aa177aa09c7f1101904de0808136a80f187435d857c89af14d429b84d727db11d401844d589aa11cc299529388c214f49499274a14f12e485353e18c2a16f49f6517d8e5e45e48be511d8aa615040b2911c85ab18bc14b82d4a65f4eb49c651efa65e5082688c2910c921c7c688461f851647ba158c61f0aca08ac14583c3111a1f9415853d9852618bc30853d38aa605a43a6874b0bde17b434484e6a7a3115421c53c38d7e16f49c051498c5e11bc8a453bf899e49aa9d6c0270056060a91ac4610a7a48d29d5c32705164f4c157539ba7b219aa14ac027052a512a9c5c6210d7e16f49c093ab25c94c7e1f19381263e508292fd25f220d46a625e91a8a7131b8c28452dda74645e496e538786860ee494643b786860edc9df538186fa1b5437c47818c9e1e028b2c15322c9480e3939202a2eb1c9c8ba50d58d5e43528afc61722bd444e30b9112800f111c00345038896140a216c1c50859210e2a88842a133118484c51b38db646ca1bfc15306fd209e227882698df03fc63742cf8d9e0b3a9bfc0832905077e2ac81de9a6f063c69b52bb82024aea9b7c64b27854cfe2f5933ea58f1504963514780ee451a3f6c6430fd9464e1a49192a6db18fca03509b828e426a208c44f082104760a5811c93cf01344f3536981c251d29b3c14728ed31ce0a88c729abf050c6af42198aca08629b2c149270d4d1606c9344a6bf051c9c7483584ce20d298ec3b726394c5e1e2931690fb1b4443e52cf8eca4b3a9aec28126fd160622d85809d431154750458b88ae162a9adc28126b94d6607294a0a6af0a049ac534d88b2504a99ac27b298d4c9e37592cc845b098411653158c2a4eb2467c647119d48b61e59314a42b) (q (ReplayFast.packedGroup 6 0x25bc35c83490e3e1b540b388850bd217cc2fa88b7172a1a4c91584c316c214fc26e84e1081a044c23e880506c122de35c86d5278622dc45891990ffe1a5c98a8361098657ce20695f182261392915c693245613145bf554b870a552a001d5e100064372af7c5b1242e2d82917c549245d17961eb83b70d6a0d2436a94e7154a4b7430e85e50c462e5426195e316c1132e26f84cb084157b688182750b551a4e35c86930d2e201c458835f296a1be2a73c3bb1549482e1ef920a8fa709843e951578e4e455aa31c1a129cd10663198418a6ff0a7ca31437f84e60dfa011c0dd26fd006e011801aab571b64ad552e58c424b92967c6c5259d04b63b0812c868b087c1a245838d7a160a187c267061d57ae03885de90e31884972822b10e1579e2e19216a347468c458522b898e48aaaeec5b51829576eaa680e903fd5506400886f06be550437e51dba3b63e8c74e81af1b9556768de919d212953e61a4959d237904b6096873b29f21a543028756825b17e42fe812d0ead43d62fc90f4a1ef0a4487b91bcab930df455255c590b621848d2917f0be60e5a3bec2470ef956e60928f0ea7ab01dc9ea559f87762502a6bc76712d150d63b08767174150be3b38b78a7ab01bc260528d86920f64946532d8106579a913c40d0b62489a4f9c76727a927be4f785bb13e54cae1be8a30a5a70f64a1a51bd869246f28c1c56526564b4a45dcb950b7a2e8a2f0c291072110de30c94d6876f22ec2f08437076e460c1ed913728420c84ae448bb886e0f6c36a83b7220e192ca1095c48bd7443c2fe905e8bc310dc1db83db0daa441c325942120f25712293cd6d0e5910de1ed83b70a4e1b5488385ef285e22ec99683db0daa0edc88385eb0bc217bc8c183490e3e10da45dd49f08de058445d542f87b61b541db91070c962dbcaed895ea65b258caed8b888a4f1ad435c8aa2886f149c1cc881722fe4694465851f0e5a10da293c3db0daa0edc8c183490a4e14849968436876f0edcadc88d120e650bc19084152bd6567c50c95dd142957ae4b495dd12c956e6a1783b7270318e482f43b7876e56e443ec3bb078225021dbc8d120e60edc469886f10160f6c36a8349154625b41be86b927020dc41b7826710f957a62008420a5c341cc89192e0845318bc32b8228abcf072c9a155e58c7e19a23fbc7f706514f8e2d893e2abc71b2c91552c98caa4b22af0c1470595577e023804506e9547e334951f08fd57761ed8c7ea67f068c73e487d91a621bc37d88d120e620041dc9387267a0d7c99f836110fa13bc3db8894a5c34b8429855178c46545aaedc3c12b715766302848e914b159435b88a52ba5575e35c938091770f6c1a4871f073222ec29988170bd62292ae9d31527cb103426e4dc5a7ca06cc0d58dc4a7cb3e540d38df8a5a71adc9f247798e424b4a117c779045d4f4eae9896ca5ab198c96a487d842e21f2905d20b20ea4f4a21bc3db230644dc2a58b7d098e10dc5cd55d58ab22fcaae9c167171150bea17838f079d2366149865706620c6a2f6d17f11b2206c3bf84c50a961d3c2f68530aba31424ae7c6ed2191573632b831cab97131c28385090d2a1bb486484e2ab731b5435a90f2aa9f16ec467542f864250bc35c83db069256e483c954eab730c84a1786b9076a0f6c1a486d52b72234483992a502c2527caa747d3842e1f4c11855c9972e2e142a58b792b8f131c21b55c586422daaa17d42f07b60d2419095c52a9f0ed454f8a9b2a9e5082ae2c3b50daa0f6c1a4933f098620e419095b911a241cc95295c382c2527aaa7c94111a2059ca16487d8fc21f64125887d045d50be1da86d507b60d2499f954f10de202c400933d06fa4e041b0835f0df60dc41b7826701f6050422784ef042e144ca38885310961f843d7824b02521914a1755c1a4261cec3158b8eab7f059ca5dc53f297553de0b394f6ab7b059c52755bb8aaa2dcaadcd421220e56de3258aaaab6b192c2a7874ea44314d429b869b244156ae32585550e9d29963268a64a1e70d241ed90d70e5e43ccad555b385260c72ad8c5fd0c0a19f2161c6ed0cba16aa159c2b305861842532c64b14c94dae32885ac928b159c9b591d2876f0f6cacf83b712894f9e14b93e6ab5f0f0c1458327055d4bae1be92eaab5b1a8c3ab55aba1ae497a879c8bf0bde423c87947ed8b76091c3f652d38cc64b4aad0c16324b153e6ad0873aa86b0d2438e816929e253e4a1a410b821604f2ad4c62f0cf94ea61c891790e694cb699685e30bd64ea439655a78c0a0c72a7fc5bd29fd444e31f9112a9df196437494eeab4b185c396478187c2159c3c055a38506432aad0c69b0a65567e1de9192ab3b091c40b880b06dd566e2dd86d521fe21bca8583670df1498e22f866924c6125aaccc4cf086d4b1646288bf234a215c962543fa72e04f2423d43f108d565e90c95958fe64462ac9c5bb0fea46748e9515f8c7e457a446c29111191e061238780a86b50d41cc559184f6096a84ac2472a1522f62fa85f1212a22f2996c7190d2e469446888c5265953c61ec834902d253c2ac7c5bb0b315636367915cab17227cac4d08b2381561e31f91c0ab0b024c0c45583a0ea5082a5ec0872979560611592e510060d8a99ec3dd0c9a0a4499e542f82c60f7ca17910686a315f41a886f8aaff02d4191557d9e2e18148ac488d8c9e) (ReplayFast.packedGroup 6 0x3c4a907c6bd241d17b60dc8e668733152c26285ed25c20e6446885ef0e9d591645f88572975536626294d8ac871b642ac874ea1f71b7487d552d8e4a54b429c56418dae1d3a8bec62522f953e636f94f8ac3b154429654618aca5182a97c71f0e5e231c45f952f2a2944b62b2861d225a472a409c813072d425e34686810d0e1a3c84b45db8ade15b42ed550d8c4614f4a86533bac3a22fa466c8cd2c821a1499d5641a20e19fc466563f87b64db2b1ec6170e5d4f6e36d93daac770efc312828d103623242a081670e6a1a141cb44078b5e16ac20393d0ac730a0411d563786960a7c1d944038c5250348ab923708061a74a2356359e1206fc73250fb8c8e43ea94fc739253e19aa89ec4c50a961b6489e56338a86188c927527ba4f614b22efc5af0bbe16aa2f0d1790bc152862de85b5172d1d76a50875cac6313140b48530ac13499cb04488d8aca223444b961aab430f04ad0561b8c82586ab17c4550875223638f888cac5b1a6c34a81310a110e260f283888137026c570562b876e2bf2b14c3b7159d589e1db8ad0ac3f0f74b0f562587ca2b52b11caeb076e2cbab10d13f15a9587e1f18ac6ac3b418489f561b8b7a19a2585c3b7161558661db8ade95e32cd41db8af0a1430a2c8504a418c96193452056178d361a54282561582060602b09d03f038a39bab08c6d913113f1e7f38e6105ce3f1ab07c0ef26a954561489514ac1b15041e090a4ac171d9c8ad52df91aa4b7a423c84709fd27b62d989ecac13175482b56078db62b723a6c63f0e9945f614683bf22f958162d988ce90871b74421512f8a8644ba8e7c54d239d5416a82885ca1e71b6c87945df88aa0a042ef51c5a38a1e8a316c62d22ad490636886170b764902b01c6172a164fc439656018c96153c3a353d788c64f5aaffc3ed0eb157f6320864314cd57ee5c385bd170157e634d86950a6618143ae55f780ee01d4afac5d90e2957be37191f0ab931b9c389418b8126062aab0c45d26ed0cf6079833caab34bec029514d8ab64532aa5c4c90a66436c9f552818c46150c39950a78d96107c94090a6a95f116ca5754079ce606fc79050998a7e42629f9c53f24a14f5e3259250a78718fc9285397887a12a284cc627013a42629b8c6d922b949d62a08116a46b1524907522b8a96483a8d1c76f23e1445636787468b1f1b2c2c751058ef61cca805c76123bd3f96013802b031135b6371875c9a63210424d4d2b80fe02ea45dc2bf04e920a607488291fca034a45bc13b026a1b9c9cb480582b642c2349c34d076517ce6e081af1d21120e04e86270905026e04d8ba90bca2c9c378869317160e14ae48aa506820c844b788050d9217cc5ca8631252e527c1e58a1f12de2d8404e817b073e507c4e68de5158237040e48de8900b417c20a862b0be62e52349c69315490e1e1c391d28d2720145ca809b17521b541a0837d0d721a4c92d9217025e0ed42d8822723461be2349c6f1070a0df41a0809b175220145ca86310e3a1b244b785e5164e1b545b0853f082a34c41da83cb0d26287c261809d1bce02c405984e1114b0094438c06f0241201e1238b9c900b25bc04d8ba90bca2c9cae48aa506820c842f9c6b70aea22ec2f98a1f0dfb0f2c9c045f3878621c22b1c53d0d6a231c90c409b813625ba240c54d241d026e04d844d878e2a9204dc09b1746185c35a872f118a21bc22684810b62485c45d444d96c2026c5d186b50a864864463883b0c2e22942269115143d113635a8543243223144378801089a1206aeb8aa4889b026c35a85b1117618d436595c9154a163c1a083c72ac10dce3bf9558822f13142a491aa822b501c6b692748137026c2a184b716c1026e2f28b270e5217cc1e98aa5078e0d04ae486f1070a1ad425b8b610c461cd446388c5107620041b0835f044e20145c58461022e045404d8480822f18bc1a086b50e32179459384c5245e4b8c96c8b710aca158c5ce8655172a170c88290c2822b1b54ae485e5164e1ad43788385154a17cc39483d3096e2d841e386230e6a231c41d88c510de0d04400836106be045c4028b8b089a04544058911121a1bf486e826106de0dccaf0816503b648d237ec6d52b921ad455284b716c20f1c31193f30e69113635a88070dfa11345e6480788962f32402c2970c5e41e45b8880506620b1452d8de7032a3d240bd839f139a0f84805480588be089c16b8099090117ce55283c72b921bc41c285e5164e400c489890f0a82150c5c58b6108d64efc9d08b7f139a450c0928ef48bcb17cc37885e50ee222da2f2c3b712de17cc5d486b5100a287c1e08349071e1b5437883852b922a941e785e51a5234ac52d93d906624dc4113835f1002201c46288b92396419c37c95ef172920161e086250e5e22fc8478804916f0edc5d4896f07820e3cae4954a914b118422f8b8b20f22dc22f9c3b706422e8c364896f06921c7c1c786d50be6287c4028819102e46644528b95079a1052402c28d077a22140b08167293e2e2a2f9c3b706422e8c36483490e3e1b5431c905f2b922a941da86b90be6206440b9199100221bc452835f2bae2e5411385b1220517ce1db8aa50d7218e482f83b52b920c845d186c91226243c4b783490e3e1b5494689cd100a2e2c83c84d5293e2dc484881610c8222142f485f3116e2e5411a91030b624f5c37c4805876e))))) (q (q (q (ReplayFast.packedGroup 6 0x19f62d885d10d421a6404d8c1f0e1e13e63b78ba28927005452d443d80f20ed455285fb0d321cec147856d0d560d045ca809b143e1afc31087691746307cac0811309c10cae2b7857304f6096203cc015282e124c69e8079051e15b42b9823f19e20c0e5529675172901e62e88d2909f21804304860b0d5a17ec03c83b1154a471c8ba8ba9171625bc2a08d4880f32a942e88d290ade15cc1bc837b00f2340412c825d06260c0c855807504f6316c68b8c771a9e10f4646832b216232c2195c0830396307c195443d820219f203cc5d11a520df41bd856d0ae60dac64680790cfa01d40aa823d18e901e62e88d290d4215b42b785730ae21a64080810918ea32c4a19823d1a9e01e42cb8d43087610f4099853b0e2627e46078169169d19f609a81b503e207ac0fa8cb119a6316c06d94530f321f1c102812118e113e6026804f0cf9124e1ff828f154a287c1e1896e87ff2a945d483c712dd0dd631e866a866b026c2e8966e85f7322464f8597192508666548c8306d632b200ac56f0ae60b7c12e801507e623d4681401585be182c35682fb07660fe410c856f0ae609742e886a10d32244c487809b0e2e32a44b78375199603cc0f68c570106005419a83372cae1c4a1bac1931a110bee2b7857305be0974489890f0e2e23fc1fc8d0284330b7c2b788f505f500562b78b9d0dbe192448689110ada2e542b982df04ba32a468183f9036a30842e88cfd051e304c5d48aa5118e231446586bb068208641bd887b10160dd495b859d01fe13e41ff801485f715bc5ce809b0ae60b7c12e8d0307f2207c1cf83b50ba21a8434c886d05f6304c463887b23a616c438942fb8ade2e7436f8649013615b45ca82df0ae6097467d8c210d56287c60b828b0ed22ea48e5912d118e1fc443d82fb0b3a124c5b89201095a2e2c2308b6090db026c2b78b9d0ada2e542e886a10d321c3c2d891d310ee21b43bd8c13143e4b945524c138ada2e5430486ab051e2ea44b78aa50c3a493c2a085391715207e30586ad0ae615c41d8817702e6244c48780308cfb32341b58d008ba317442b685712892207c8fb8c13096e19f403b84209827304c6bc481fa8921aac2b685710d320e143b794e708421384255881eabbb50748a9481fa9ce1a84355856f0ae210ec282856f173a17442b794e70ae210ec69c881f16fe57746b084f7283a327aaeec56d172a16cc5d154e780ee01e41c14c17982e2e8a990c09b0bf6597a8b5d32119ad19f630085fb23ee45ac33e4c13982615b42b78b9f2bba306aa12c449088e35aaa0bc56f17394c86665859719c534e62b78573282d249e3b7809a923b508c47fc17302ee446a04dc09b174d23d638b8a5a8ba30a1c2e894250705201e59394e71751174669c85d08e2f201c57045d1a64217442b78573050e0964355856d0ae212dc25884bf084258bcb4587170ade013447f892711ea50e4123891d1a0e322427b8d04ad1715b42b893210ba2180425b84210d560a1c25f860b23e61c5e86587169a7315b42b7845b1a715a2659383d715c1005e00b80aaa6cb15b42b99364ad0f12dc2105685985a33341538cc8ad07329c65582a718555a0613b91309a5b078c1094ce984d609bc6744cf3905a109a63eccf31a5a0d6c63e561d88c65872b3fc6a10d321c4c33b8710acfb122c210567b82ae084a293c5270af559e631e864117c159de44d88670d561a6435d93e50af559d61158a1eace709ec89856718ada15bc03980710bb158be2b785712c5d304e2b78c12983f15b42b78b950b662e7260bca5b064e287a609cc130b7a16cc60f4c138ada15bc6098c16acdf1a8434c8712a6cb09f411d400d801a4d92b36c34106dd59ae2639140acd311841585667acce3ccc0ce8dceaccf064c0d48dbc9147228c74f81a91b3d228e0d288a2accb11842318b509f6b3ed47fe82a71c09598e7b68f77054e3722451c1af1b9d1fbe2d988a28fcf1f9c3f75661949e0c9c509552baa560eb2b2fc76b23015976371965b8eca1d5a93cc4c524f1596631186b50b764fbc90c56578ba2174c03d5655830a0604264802727d9490635a9240a6df117c9b751158c964452b29c5ad163d594632c86e92a254246231925089af135484884d6aa37171ca8d564d878e58f2b0bc81d016a1262a64cadf07ae2962a49d10f0c12183c2fe949f099e524a14ac635046a0a528a3d14717465324887855b08de2daaa64d4c9138d52e695d850893ab52e42ac855513a952e64ed855b178d524ea5c84e109be1b2ca4954c9946a2c82a5cd3bf0e4a5074858850700de433aa49c171277e133ca49807708a242c4b0b84e0a7131de41f95147a992451c1f68b209fd352e431a85c51a323fa28a3cb2120f2451c0968ba0a28f271ca648b6b15b60fac2ab8b7914aa02e44b48171073e05f49199147173e2a7c1c283c706fa394a8a3c76524ce133c9c4923d228e04d2a64d4c92afa59344e38557285e1d6cb27c605221d593683c8b6aa9932c843aec17b29921a94357875caaff02b4059862f0111504e0a39342a19f114c86784c1093a18423a1c6390e854a168b8941305f549a61de92849943090cabf45ef994243ea17cc46124d10bd617c85ef05e921fe43f859cac970efc14683dd119b19344665649870a4042988c63907960a5c9888742ac8f14f490c52e18a864152789c557024a) (ReplayFast.packedGroup 6 0x15c42b680a519b600f46518cd908b2108423c856f157619dc122870b06ea30b42ec8cd7199e333420e819d04be012422381530a150296025845701d602944fc95a3157630b466d803d1946067466c856f048a029447f916b19c61a8434c8ccf0e261bd44cf40a58d561a642708abb0c1617ec3d082d72d0a338c2b7824508ae336c07580410c121aac01e80a5194614e4667815d217e45ac512852119bd1e8667194510ada15cc3d082a3047d1e860528cce8a17038485b40a58ada15c422b842108f22aec6168cdb0d561a6466c84e1007a328c0ce8081014a1e548d0841080b7005402d8ce4883b15b42b982a32c725a1202dd4490d56016c34c84e1157631ac01e8d751896067466342458946432202dd4490ada15c422b8421189e47dc25b8cc0802b512420e805b002a1e8205fc61529fd00564fc9449157615bc24890c9016a010400a804d020202fc8ff4015a89215bc24890c90d561a84285856d0ae2115c21086010bf61a64122855f158212dc61091f70eae005432589831316261c4c4861d29fd1e862b784912192335c24a8cde80b71074a24805b0f4215b42b88cd708a2108423c86ab0d322aec6168cdf268a07640da8c87257613823d0d4490ada15bc2b884570842085c255855f096e30844bd897923ee08646b042178ada15c422b84210ade12ac864405b883a51244138c4f0d561a64270815b00b615b42b88457084211e49a281b5018703d410940bf923a1a84355850480b72aec21180b50d421aac624805b186a02fc06185051239030e55d8c29084618043048c41287213dc2548974817f037422b8abb008230ac05f8c290396513c3ce87b318ad02fe615808304e2037422480f5008602d402689e702ae47fc07c8101184e266c0a58c39217e09fc6188c2f05ce085c05f88350fc21e8202dcabb1892115c05a80410f4e30ac0418c5b0186016c05e879d0f66315c614804d23fe22840808c390296309a061cabb1856316c62184570ada15c4210856f01860b7cb408c310b2e0bc461e891103d612ac4e949119856316c0418c29188e148427d93428f4f108c48840c3957602d40208c2b18b6020c061879d0f4e1ecc62b8c29009a47fc07c81010232309a62dc1d3188d24462b6857108ae1084255891098af03fc9b38c40989f15b42b8845908423086350856d0ade1a642af84b70baa48ec38843758ada15bc1ba48278ada15bc2b88457157610846168479006601fc06c80a1268a1e543c881b50f3202fc16f88272ce6332c17383751999209e6718cd90892010c3558699104e13846679451199209b47f592bb190d244635086ab0a0a247412289748a3303b4221441da892146420e8abb1221304e30e86bb227124466518c2d033a336a20ec519179e512422b856f122243243558043016a010434c84e1083a01ac12f91ff01f204046098cbb185632e464184470066036460fc147182b13dc86e4c13982606746148c3f1882072c27b84472bc1304e0218d5d1886359c64b803301b2111c0e5814724524d9a20ec56d0ae2108407a841c9223182430080b5095215b42b8845112212f3e55d9448978719149ff441d8d561a6420e84e102b6525c0904abb8ada15c422b967c8a3314644fcc6ab0d321382293c6bb0c3a149a122c24513f213c427a8c9293f3356c27d8c94923b055c97645198a32201466f49118956108228cc51919b6157c6ba45198c121aac29994490ada15bc2b88457084212ac25b90c90a32244466c8cd7092a13c45e08bc3178a2f1c2a086150c7a2f2ca7f85a31791244628c86090d5614cc35086010ada17ec2b786990abe2b043ab801517ae15044888bd317a22f3c30a863d0b6659dc3344911892a358a3cdc79b013d243e35086ab009a0144285490d8202446a01ec04b007923fe13b8305226123d607a967a90db0c24a40485f81da17460af95008b6b039c85d443d82be520a1ffc04704ce1e121bac67923710cd61ed8a3e86072e041158a12843316d455d4015866a00541ea82190606296c9908ae10c02182c356831b139a0f64593837507550c0e10c801507aa296c18186010c1615bc855933706350c0e99083ff15c20054305856d0bf615bc2b985d106ce10f46788d01218a0c0a21ec43d26420f3a2e8d32107fe10f42e883cf1a5110f610c8a5b121e16da10ccae1002a0f5430586ad07ae0f844e68b271226243c47f83b2802b0054570407983da084a00ac01514b6086421e807906eb15b45ca8ba90c3a0c941da91cb118e22241ba91b717450dd62b78b9d183e0dd233ec56f0ae609dc12c45b78b6e013c300860b07d2217c2db433586560cd210cc219154916de356891c892701d4109437b81ce110a10cc43d00f2124c10c85b706f6058435086ab0d5a1a644e6896f02ca54b45c545b78432058421e80790c161ab41d983ce8433182c300849323e610f403c85d10ade08641bd831b063e32d4855803d18f90dee1f483ce8433182c300849323e610f403c85d10ada15bc2b9867d283a086418e8259065601c403a825f216232b46278cab198a0dec02183d30426307c5ce8b950546328c2db890d22dd086601e8cb50626086201ec03d0ae615c40468103006119f6249843d00f21804305856f10da42aca19831b079e0e7c33e8cc490db10f403c85d118fa511440fc39f079d1c5e30b861d1829)) (q (ReplayFast.packedGroup 6 0x1d94aff48e58a924b1a30fc3270c3d238e35e95a491c30f5c96e48df8d72535246ec6e30eca43c2466c4c50a5d17ee2fd873a911b1854446486d8d7e4b4241ac24721f517de38e85f68ff30d0c99e473d8c561b043b4873c8f4f0f743d347f78a864ea23f0c6512a351e9e14888cc8f430d0433e479b8c7e19aa3ccc6e50f27171c38647918c7e185c9ff478b863e438418c478588c214f4928470b86fa0d041af467d8aca469a305c6232209180630b87328bf718e41e645db83a6072c77045b99c8a073c70c44e58d461392271c6af09c516ce74d95211e5915c66c98e93031e3a1a29cc14f1d51142e0658fad23f912ee375933288ab11743bc441d80fe03643cd8d2a87ff013c025860f0c0a0c8a1bac37511de155447643758ab2156c48d423b81d608ea195c27b08aa169c2ec42fb8ff2082a16bc4512bd109b60b9834d284508ee22984a30981085e0758453094651b421d420d8066010ca2b413f85ce0ca208fc1d128a50406390918c81d31b7c4a240b78d361a54a378756814f0b141e940a589ea03fc0e795e0814300542069448801b466c3d2800d014100f606f938525f600f2020c44922cd00fe074886c807b063ca594015807e1aac34c84e1002a010401980df0352063c6b38cbd02a200f485e8c631a66010c0528d73089e1bd4139878a814b005401f81a90d561a64a24845709c2063c65e803d18c601fc85e8d3301be15b42b8842108f20dd419594331a4234246748cf705ce0a9c3fb9368808300fc35586992892115c270856d0ae210845e780151882310c0a88193185600f485e8c250086036c052804100ea42c2052cc3918821a842b6856f0d323124389844f0dea09cc3c584b7124a086449140418ada15bc3d085da807f1aac34c944908ae13842b6857108422f3c2b7813f007e0cac02080a507fe029c2ed85d9219659fa053d44908ae0054618804706ea30d413187a702a20a0420e91af088e085c61f40a5979e512422b803f06ea0cac09f856d0ade02942ec85d504be0a0430585fb05ae1bc401980150f4e05442b685712892115c21084790ade02dc023878b088e12ac86480a6816f33ec67382a71265029e68e8cf5054e08343c980a6814b512422b856d0ae25a1a020c4bb2ce100fe2b685712892115c21084b9002a04fc0a8856d0ae2512422b842108f21aac34c84e1179e1a842b78573014a1e9c05b82591a72097c38988df0f320104a1c90e50fc250f401f803d0f21010600a8bcf0ada15c4a248457084204fc3508699016e34e438988df0ade42ac20e857304b2097c03a825d014a1e9c0a884790d5613840208101121a04d403e80c5014216cc30040b7814a04fc35586992892115c270856d0ae210845e780150ade02dc6248c350a16113c05a8245283a20d205bcd0b002a2f3c3d3813f02a215b42b8944908ae108423c86ab0d321384020856f0ae600cc05b943921ca1f8429c8785216e466c15180a1023e01f4040823b2236040c11f9682847715b42b9806b009608ec38540a5827e2f3c2b6856f0cfa238c0268051121e239447088dd05f6029427b85b904da30fa471c67d0d561a64a24845709c215b42b88421179e1a84471826d11be568c389426d8cfa005409f81510ada15c4a248457084211e4355869909c22f3c2b7803301be02dca1c90e50fc214e43c290b723360a8c050811f26ca0204385803d04d902de00a80df02a25124020810102aa243409a807d036a02da3ccc7991a45180630091b091c715b42b9825f047a33e201fc0330ada42dc3c482a3054e1e5401f94b3194d237e6248799896e51022d9c56d0ae2115c210856f0092010c46f88e318be319c2d990c9095a239a300c44f0c02319a3c8c0330ada1e2485b879505460a9c08f803f18a918062b685712892115c2108479002a15bc3f0844f219212444bc8d768a17182c3008325063a15b42b78c49184a30c41738937127216cc25b893a87ff12dca14413f8ada15c4a248457084211e4355869909c22f3c00a8c4101be23fc3c8879907fe0dd468f813f18c2037c1958d0705ce34ac0da81bf12f504fea24845707fe1aac34c84e10ada15c42108479179e310400a80df11fe466c3e4804b01d600f465d8989133604fc285899f850e41724cdd0d3002926260da81b712f74aec64a47a1acfe17621ffc6ab0d32512422b84e10ada15c42108479179e310400a80df11fe466c4bd80331ad61e843f08d0718e60ffa47fc0a1023e0204630803d19751e865e78c4112f61f846b58d5b0092005406f80330ada15c4a248457084211e4355869909c22624630803d11fe32ec68f808104e250743d0498981be00cc2b78573023e1e5412c825f04f2142c9b9497b8ada15c4a248457084211e400a856f219209142488c611ad225e60e3934484db33142b78cbb194e320c01b826d008a437427484f721ca32e2486c04d1219244635f95808ff31fe41944835984a31046148c3f007a13dc6158827836e016a3d3c0e301be30d23d0c7a70f411f86a128d5b089e35823d3c151028632523d0d1670f0a1f348cd8207014230a40db8c2a8e171074a1e8c6718c231546128c4d18be113c0a8826d01be305229cc049008e3412285c151029e34ba20ec037006630ba052cd6b232a358202dc0ff2bc1005600a855f00b5005602d801528921aac34c8c5309c2) (ReplayFast.packedGroup 6 0x446e9fc865f0d4244d2882c3cb0e8143f62b088ef82be03d447750e7898a153429550e18526437e2b686350c214356847906106920f6c9ed50d38c4a592a862c103260d34c605c864f22e24a1440685f51a6102f606c80bc843b087411c50bf8d3a1abc26e50b9829a05440a98e90a16f26fc4e6854b1381429e24580f108ae056c2d090d1286e01ec0148237286142760a8919ea11316241a284c70d61417656d837d173d176e0dc85daa08f059c1cc4feb8f1e437a789c02d28613bb60c9818d1d753aa603b812109c11f9e12387e69d2b1b6c36b86d915ed367636093ca9af318fcadb4d779aee37fc6ce81991b7135de6bb8f63035e3a2a6bbc195033a3aea6bac291236535ce027827b00f535be1a080e89ad7056445b42b18c9a0ac26b4c21f047d298632186410c7a29826b3d467179f0b5c5e74d659256154c2ad89769ac7152c2a7897490db0f8c49a480390da200c2bf4d618d4a0eaa6aec6e722a517de1de85f6923f059cac5436f8db60dba47ec6e50b8a57b2479cecd037e38d2313c8f311fa31ac48f45f7851a189c2fb4311862247ec308486b868221aa6adc7a110b5353e35e83bb21e51fe61dc87f890b323442a584c508c621626a4c54122790e5614883dd0729350e8649534802b1ac426e840d002934f69e0885c87fb0ff4b1f46f780de0e0a276c6d321fe21bc96c859909da1bda1d6c34d02e60eb269cc103030534ce1be86d50df534be89982549a57191431f92be84ff0a0c13f82d2857703c415d80d78112035a691c0d928993486022909b088e48a261fc3bb187d347e2de86151a3e348452d86cf1a46293cb0088d511125792691cd1f0d92132463b889b10ce574a690c761025a348c5274d1f8aea292c68f8a5b0ec204b46908a4e9a3f292c83c8a4f0d9218fc68f8a4d017f131c26e840d017d34a6830958c9a4715d469194111491348e691853f1269348e52885bd0c2a1adc6918a592c8e231c4448c7714963484af28a5a9a47294436484610b7a185435b8d231a02296c9e78d1f081a49545264d218cce197c93391e10eb628e45298d211499348e351869508c2137420689350a7e4f3a690ca550c7a1314369871d14a216f435b85650de258242a689a907da28fc1a491830d2e13c443b85989a3f18fc8e093e111a90cd6b0f8335147134763b592129a2f00d40a480e30eed28ae1f68a2a9a170f749814d0988c214fc29447938d821e4a683c16724d13416372870c9a071914b204d018ec24ee42fc87569883059c2a08c4099fb1184b23853d27f933ee2d290aa99f30484015823899ef11849284cf58dce468a678c23501521372674c6c50eca1b8c3884ce78a86411a672c0870301338e22b84c095771b1455d856099b70fb48a54cd9806600e422f861908fd335e107821100f5334e467911f2231333630c951e89fb156409284fd1999333e2128f12921b01bc4864c8987c63222666c559213921ce439857e9997150439990e7022d16de8e885b699934744b2a44d7a3a2135a663d1d1214d33168e892c8998347449f64cbda3a246a24f3d1d113cd32ee8e88eec997347449384cb5a3a249ba658d1d1211132b68e892029957474499248a1a3a22282654d1d121a911ae8e8846a994f474489d4467a3a2119a286d1d10a19328e8e890be993f474485c4031a3a200c203dd1d100f5325e39387250309325629e89629913091c6444c938ca654c262ac6bb21f922beaeb8c55115d32363919564991343ec88f95aa990f159435f83410d2d1a9e35586a30d4e1a6ca1f4c83a39a075c0e28ee4824f05140934c7d82ce5832630c64318c1171e2e38d18801b037c00643998db20e6263bc6152c35244638e95148c43188448844078c0a101a63ac6bd2c99210e323884298e715348b14c718d6a580a635c3d729f130560758c14812f11c404b48e78dc6239a3aec3ed0eb9319e31f95fc98c70794a044c618c364eaa2c1c7190b050c3e224830e98bf1c74962468b8d721a2a62dc6b9263d315e38c951698ab1ae49e64c538d724b8a627c6b72765313636791ee800f051c0034c4b8d364f22624c6190f89311e0f192ba817b07640a080fb09f602f46b74c43884e0f241e389fe98830f049064c3f8ef641cc1a193a30bd20e4261ed33b243130e61e0928c986b18d4365841f025e089c11a8363015257c2266c3cb082902a68e8841f099a143423380a9091d30c678e81cb1ce130beac691d526291e1e26394ce827f098c3c3813e985b150c90c4c2b838a07047134c29a4d6114c2044c278bca27222e3d0ab0b8e08a413a48efa3a252ba419c8ef0a8614f44c84427a62e250205ec79f106602f40078426984b071c1034c218b42137a60ac4a3019d227686880ad059202223f3c28b064e22743f382ae979f131c3738504976f1b4c32084250b76166443cc879092d2aee264949f144b201427049f98196198c1f4924493a713142a4854127f5266e2a1892893131504494497b8c822224420926292f321bc40586d506fa575c1b789458b6253ba49dc45f1273190424b4937811a41fa492c0f50885248e37391d6855b186c14583270559246e75a81a11bed243e014802d031124360438e9526a903260a38128812f0a7406480968bcf206c8bf877f119614bc2f3873291ff47440268d6491df25c42a08bb691db46f48bc906691cf))) (q (q (ReplayFast.packedGroup 6 0x3bb60e181c71c4938ceb098fa28e1f071c71942bd9cee0612044c0890579173e0ff947f021200c2194c6c30b9e1c3a112c2810449030617580dd018246b41944e778e4e4b2a6d0cda1035e39da6bfcd7f035e3832771d50723ea14da653d49f20f20e2215ec2bd015522663078225194d15f644c857c9d731b2c9ce4d639f1e3e8c0d88e9c915b3de445649779d72358c4bb855513013ae64c689930a9225fa74dd4771d36153c2a58bc89d372f542aa8bf09b2f0edc580479ba21244443cd4c81990236346cb9394846f08dc78d4d8d9b1a3a6c0c981a91b713a6e797819d1b953a4ea0a81f89d1325bc4b1854b12c1064674481911e5e06ac7b141918322067c7d14e899f1e3d4c0c990309b5f36bc7498eb91d3606447444eb99eea067c7404e939b5e44c40d18ee29b5f36bc7498f751d6136be8988f8d031a3d4266fccdf1b5e3cbc0cc8e9c9b5f3bb40d28e8a99bf3d8c75d818d1f4532066408cde9b2f33846b88193198536366ff8f63031e3e8a120c27d048122b66cb81a91d7116ce2d988ad1b1a36bc0d78e809b1b06740cc8d8ca51b18fc74a9285a73e19b2938c6150c3628526dac1991b694196013822120c945be938916f037a070c76552719e5a3b7c0e78fa2a48703ac921526facce3e9c701818f1ecd37d62fd8930999337d4664526380da019c26052298916338a8ffc1c7038638a28fed1fd23fe3a7a8fec1a523f9470e31c93b89f57228caa34ee59dca3eac0ec8e469b370c4484649e993d2366a8dcd2290eb1246e48d8f929c4f470c71391b91d1949362fd86c9079d491601684208bf717ec1e7523b87da57fc914c75b0d4a4b9a913c1a70346367a906cf671d7a06547015205877a0f0450e5203ac6a3e4a0c5c6cb0c6a062a8ffc1ab1d6947f60d88f92a3ef06846f051ef869600c2698c3e11a6144c60d88f7503323ca26c5d1ef22623af40c98e8c857b18ec15e8610915b22b42d981930352362a8f7d131031a06947b35131a2623cca6dac1af036236d28eec63b05b146e60d08dbca30717e4aec50ef86da0dac8084eeb9e1e3bac1b38efc8b230b042c8473f8d821cfa618cc311ecd3d9618490ee8337363c0cd8f8c9b77460c6dd81a91ec93e9609081051f49460e0c781931c0122ae0dc8e688b6722ac2d9516f9ec606dc78c4f75834a06ac0c98e869d47060408888389bb7376c75181ab22dd3a8e6df81b31eed376e7f38f750352376a747c4d52241363e6c791dd1be2063c7a84e13833e06cc6d74d8f832206ac8dc44a79d1e3a8c0d481a51b1d003600684a69b0b36147094ea39bba068475143ada81a0eb48c1516f834e37727d4c933064e24d2798c6b513a53b8e0cb8f2c9b373b8c7d481cf1e610b1ea068030856b0b1c15a48ab915a3a240c78d9a8ae322ac2b8916f2a7a3a028eec1a9032636d28e6c96b28b225028dcc1a71b6d066e6e4819b1e59467e6d481a11cf9464676f8f95039a3cb2819c3b9078e2c927bcc1a1034a37ea747cf771ef23a3a7d2d0b12a560f3a7c8c2b7059218426fac01d030137366e68f911bea06ac7004f91834e06a48194dcd9b9a3e440d98fa49dbb17f49534b8d8bf255e24cccedd13322e346c681b31d353b7676e81a7034606ac6cd4edd9dba06940d48d92971b06c4a318dc89333370ca318e92932b199c4ca400f801e2e324cac995133136160d081a51b0945aea5281fe9ef306bc6df4d1f9a3e29422d2c3df2321164e2c985a504461ac27b4d1b914353c7e31f96789e371b2c3f14ef187b245aa76ac5fd2a213b3e30b8615172538e61938a07142e56745054e1ba3ba2dba70bc6bd2c7935a63189446971b473473b81451d2103960728b8d1721002623d800893db295c1eb8b2293d726a419389a6869f53cc1a790b293d327a40db81bd1e3d27a676781c31ed1002e0058e38934326844f585bb13d115de7888f1b0aee3b9a4d0c5bd13d903962de89a0810b0394042919f26811e560e38e168f1306dc0e081c31eb115ce77d81bd1d89003e0a48ed48017386c7bc81c71de10026005800900721e243ca847b292a003c92640098f2a002211fcd69047e15cc35851d5809e09dc03d51d18086389270dcf791c35320e6418e691f3206fc7874539a17214e28e6c14b0292050476b5093994e424a2a2c5210a893de60df81c31c9d3b560a781431cf138e671c8ed503b23de28e3c9c90b7a270a8dfd1cb0d764ca28dcc32714ad46de32e9512a3633bf47a781cb1cb946be14e9205063946a6245934ca34f052410251a381f604aa8cfcc7b01a1307e0228c1e9cff071c0df8e7e9b5706fc6d54041809201028cac1d3010605b2841c33514b53f6e31a86c321053f0e44a930b00a53ef60f592ba9f6f3ef47db827104c63f0a7dbcfbd1f6e099c7ed4fbd84ca09cc1378fbca31b0c1413b8254a3074abc01844fd8db213f2455c571034e22aa8bcc37d048e0dba8bac2e129a545be0cb819b1b1915c68df8570a2d70f8451f4e27831e06346cf45db8b72176c0db81bd1c4d458e4a9892902d2258a2dcd1630bb616e28b1ce2b1d82076479740bd888e02f289dd559013d02f624a80bc93470edc4d14d31848e155c2128d30a273091c6385133928e0f5c49a51319f4e066474f512d8dc2131429e92d288fb1864444883b08fa489c33447638ec657ba88fcb250fea2b7a3c9c6e50f25) (ReplayFast.packedGroup 6 0xc8e6bc8771064641b45cf8b850d6a3522836c3c10c2e18fc7a28b65257a2e1a191c3c1293e443c0b081750c1e181483683d5066a158423981e5064541b636c906d0aaa4b045cf83b715d94b0630b863f2212497c4688685285946de1e086e522124f2c46891b720e6135c952825302c24b0429b53a38db215040b3854b256143ce0cc8eb29af31b649948d7906920f6c9d190d787b60d241e090d521e6435c45f86bd0d761ccc5598543242a2a9a6bcd3291af22b52994c6c5293e443c0ba93071d5242f499453cf8a924d0a3fbc6230fed4f3630c955ea7970f0430b91090f4e23443bd8a32a79322fc42b88c50e3213142a094f6951f13140b38549268e4d0a545cc752b4a2a3c2a19297151522a61dc88a8a78718ec054435190de1ae430a85bd06a219f29dbc25322ee10da95ec555059d35e636c854102ce3d142a592bd1af149860378ce29d53132475493b724c14e8e2a592c6861b553c9f8830ca1570cc440e88d927b2528c8558ed4a3571b2cabb4979868225e2276c4c50a924f0c8d54365aa120d9427648138c664e8a295c72f117e215c0b385410a5a14ac2fa869110254f16a468668a7871dfcab853c18d7a0f1c39a8583117e17c4a7e53b38efe232497750f988c643e408b53ab8ace160a9d4d59525dd4e9635c94daa4031b2493044678b6e09b41f4862d281a0ffc2335149a73a441a355c17b22921aac90053a3883e1b2ca23539f87d22302239c47508e60ffc018539d87aa23029c7c5410d7a44f29b9d02f1e1213d481b497b8c3225ea8ced19d21f54d9629f8186a68f0d0c35c93458e3e57129a1c16729b14d0626295bea67b027422f8ccc8d4316ec66945fb8bf61cfa34cc6a10d314cde27688c4a6670f74ac183949e8b059c7a253298dca1b0c9e25325915a3e72990c26d02414c5e84b912e9ddb3ad47c9818d1ea922a61ee8eed115133de29f8cf6a51f0f2c3a142b188c20ac283ad0752b5549768bf88cb0c01483eaa99075a0ea0e528fed1fd262e40d28b5d16b03f93eee94b9355015a022c29b4cb98d5e32e2178c2eb05e23eea7a2c5412b153ca66f18ea7032a3d12770c7250bfa181423494a89db33ca40e78ed88e073b843818f969d833ccc79581db1d8132e665c83b28997132c8a046ad81ca2e3ca508b9e8d331a6435686ab002943864e589bf138226ec90789aa9eb309fc1c64347a1c20a4c1a34ee18e063b8271ac4df08ae4a6a22cc4591ae5054e0a3814d02a639e2384cc1500523f7a2f6c709037617b2384cf59038a38d2381d25d0f123b340e48ec88d631c2438186b09e67073c0ea8eda9c8f3ccc72381d11f3149760dd81b71e19049e1b481269b9739fc70a4dab8a1a4a3c0184d879b9636ac6c341bf9cce3c340df8f969b8740c47c781a91be5172607d95e088631724372843124b90ace6e1819d1e51090615982409f2303dc7c84405880a50c298ec0f1263a434298fc6a7299d3e4644e8f91263b49b42464ee19e5e0734770531b88c6500a8ebc6c523ae414e35184dca09b405482986f5209916a62d885a89ac7358c0d18ebaa62f47f47d381a31d794c2e046961513314ad636c86db12950f7e1ef92b48dff1c1437f86b0a60f1324a67530381e24d52039c0732bd54b063728406a56b2b6c95a89f48647094c1914225844a4b02946d27125194bee129831ca5db1ae436793a50df14b9e230853f27854b9631f95890a613e2e0d48f8a88d705ec23552e39dbe3e7427b8f9ea5b328541e18964a5a74c6c98e89fe87bf2c841ef89c6a5a30f6c4a352cb8d8a498250ecc4312da28741e18aa29993040c664520988c64824ada52c988ba14c28cfc6db15a5337672281d71dc119d63378674929f253c5cf4c45960e17945a34b0f973e2d2c2f28b0e934733740c78c4492b3467c76f494f92b2268c4a752c59642059c5c252bf973e2b6c1be8a9ea56f3dac70281951d7d36166c28e42984f26b461389b0a323026c58d8ad5076e2e1a7abc8d3100223548cc822b0afe57cc1b146758cea1842785d1911e1607040db8f569e173b2c0dd8f0aa55f4abc7bb80e11b914abe07180df1bb9464e59085e515b52c46568837d152d28b65168b4d23262c42953c34d0742331294fc3e9066d491e1ed8adaa3ff0fb4aa4460b8c1623420ffc1ff073e07e28fbc71b0dae491c8b948c3a24a1cc445f885720c2230a87acb2107ba2952776d0751a150c2e87a873a8413197410442ff85fe0c2c3084e6fa9c63bb478c81bf1cdd47d630b86730c012ae635a8ab893e318fc31e89f0a3d7074c71f51bfa3d60b941758e4aa35b076c0ee8e28a347468c8d681cd03a238a28d6ce3703ae3b428d1ce691e1e072c7ad5083866a5a2484148f387f611142154795a3ee3a922edc82d085516e62ed85b911e6070c3ca446588ca47d2772cc651986071c6284c65837206f463249f79dca23a24f7c9ef13ed35663e387c90f5e466ca48812899ab35646708ca503aa3352772d1a31dc916a62d48994a34747fca034e6382124c1a612c0db184938f67318e3c8a73052429c45db82c2176a898c71d2a65444630e91be9f471dac2b0426184c24d1a7c6c141271d3de60a091a29eeb18c4aa0456d8d8e4a7a001c147000504fe023813e880715b42014f1b8c7a59626accd59037a072465b4d599ab206ec6614e339c66538c0e481c31e15)) (q (ReplayFast.packedGroup 6 0x189e3b78aba86470f7483a430d8d6a088e1e08543262d01961868223164a019431383ef24ee0c8c5be462796fa4af49e98a5907a321848bf911e86472e245cd83d116dd01965928b7d1742019419183ef18f649dc351926b17362dbc5d28b5f0c7a16ecaa7861927890c8e3138a61252e0c8a313c06524ee0f545d28a5915be527c0b08aa30fea101e4bc881680cb1d94961965d0c0a0192191c71f17362dbc52c8adf16be159c14882470c32117c3c690ff21f5088e186840704462c64191862717de2e7c36b8a6b285e4de236bc6b505222be41eb8c408c4f0f0436b83c10c4e185c1e0927716c60f545b98b7b149a1ad4a9743238eca4de49338b790782185c5b98b7716c62934569816708c60d24688422396320c8c111926716f20f043134223a85e0c8c1e082230daf0fbc93b862796ee18f4313422386460f041118a610c4f2ddc36b8b7a8447185c1118ad2880f0c3420386270f8a2c8430b8b1b16463cc458b47c58eca4de493385ef963e2b1c58b8a3f20da091c2f7462796420c8c31383ef18f649dc3518b1f24d62c8c5858b148c4f2c8c5638a3f0c4e2c7c1238c71252e150c58a46278d6a147431388c51515189e93b83d512f22a22203c30d080e189c3e28b9f16d622145c248e588a610fa442c3c10a8222149e747c58782185c3e286b52c7a231c43d88e507de49dc57b8b690c7a24ea57bcccb156b553c5c1493b87821ad4b1e88c710f61b4c30b8b6516d2150429585bb248213c42cc48e587821ad4b1e88bf211e1b4c4728349237a4f2452748e58c2e0f045688ccb15a91f1630b83c116da332c5c34407861a189c20387c518f61a8c93583c111ca2e5c5b58b5b084a443c2a19059079e40923e2c3c10f8923963748c7b0f8b2e7c52a8adb252e23b45ad44078c4e101c4728407156a31ec34a86a324d61f141e086b52c7a22fc84788c710762314935949f02c21374952840d2b362da449d8b588f8b185c1e08b6d16ba150c97788c710764f943e24ab58dc20f041a486170e321df435a963d118a22fca4f908f02c246f41c9959b14a51df65b68a5717320a441eb877d237924ee2a18c4891cb0f045688ad915ba1ad4aa793f12c79101e30b83c111ca088e1a4927707aa5944374949f221e13240b084d7080e496411186b32165239693b83d50dd231ec30b8a3925ba2a0a313c76526f24b0c1ea83230c4e2dac56d834911ca2e12313c76525860f5493383c1259e33a41bb893b156a0f4431390fc956b0f0455a834911ca2e0a55ac61719962c0a49dc3c116d22b446358a4a86471d9455a406580ca1582186c30d06462dfa36bc61712750c8e1868b7d061a0c8c36b8af7167a2cb459c861722552bde36b83c116c62b245b946d78dae2c62305c5430c151b5e57b8b790dae0f04a4f816125820f6c5694af787822fdca4f81611d2a2bdc1ed92c087a31094323854908c634f49e7430d87a20c345d44b018a822bfe93a88858efe232497e430d86460f445d18b270782221457f8b01166a185c665830d181d2cd630b8ccb18112c061e0888515fe2c04212910f20b21dc41e790289617150c78d4b0187822bfca4f910f252e41645de85430ee239c257fc6171e3e2f845f4893b8d6a16ec9f7872e910b24ec1e0861727b60f045ec84c50a82059c30085e7117e215c29785f5110a2bca55ad2970ac224e4965493b96e20f045ce8425221e41649839415079e240a49cc21119c5240e813902309ea3c021e8c90307a22e82350d589279d0f46481832307a224e459a8b1f0d422d3249cc32312060f4449c8bd715e224ec88c8cd311a216ec89193cf181924ee6038c1d279e422cac649398646240c1e88af10aaa24e42128771209641648874939961630721e8cb251e3e0f445eb86d927950f465b7855522322354420887b173610946699605127616c41e883b987722a8a1e8c3d112720f3c81343d187a2409c6148b5e927343946148fdb1775240e4818b2112062c5c88c88d10ef631d4544490386460f044818939170a1504923818692730f0436c8f1f0c2e3d1457f855522324ffc46886bd0d761dec300854322322354420855515ce46cc2fa8ab5084a24e2573cb0316022b9c5ffd3bb19a52bfe7a28b649207240c887929720b22dac2aa8b9716b61094673490387821b64a4f929702c24b041ed8ad1159e4dbc56c43238646240a521cbff0bca2bfa481c90316fe290c5be4ae5ac562ff2521ca4317de2cf45e385410782230a521c61714862ce48958b2c94872b941e08a4315922fc45e0c3b715e92b961e08a4315922bd436d90d6959315044614a4387822ba45e083db0db6059c960490396fe2df44818b3d15f20edc9948b9e920741245728b2d167e1ad45648903221e4a5c26b860f0c0a2ca42a18c2d187a457c4638a4307aa22249db4ae5a0920f0494b8ae50a864bbc8dbc8bf21aa2b4a572cbb3076e2b92824cb1915a60f6c36d91b686470c8c5d4904901354f866228c0ea093201c9f04e71a092415427d84951e3a07bc73853e197462dc430b932927b7332c5c5432386462c949ed93e095e32bc45f353e1ac322e929edcb2517424ca45eb86d90c7e4f2e3a392e191a2448c95ecb6f279e2e22191c32327961dc495e9297162e2c542aa92e0a7974ca495ecb210c7e35e66bc88d1224641b658b9275163535e68e09119165d) (q (ReplayFast.packedGroup 6 0x5e41e880648b3337dc7aa819d206910c632f907f015a10c448794850312040c71a43d1a0f212ac9e98b7d14b22e245af83d126810a6614c92fa861b198c3729513061910c674985b2861b198c218830d19ad13967019035035a3af21dcd2f91975061e0328179030d0e66a0a84e52731061e0c38ba9232e059c543839916f90c3612885cb296d061e83c8b8882f301940bc84b1030d088e35a90670e6215045aa41878956061c46e830d07de31ec93b86cd163e2c845918b1504461ad42a183b8861b061c83c88dd16422c645638b23162a2c6c51f86b50a86486426288c719fa20ec43d9095163e49dc18681ed03ea128ca86818f25c50c3646e8b230a861ad490c926720f22c6c58c84c519fa0584463883b0abe54340fc8099282a16ca0c3c3c111ba41e4255818707de31ec93b86cd0b322dec35a8b79061a2dda2cccc7b0d9a0fbc93b88dd0b321672186c30d2c7916661e085990a864bbc46388bf10f6215c9a08b8504462e0a2cec3c1173e20cc30088bf10ae2d749a08b86830f0f040c38b7b15a629344768b52830f061c35a83c10b32188c2a18735117e215c8479341149e46f456a45998da61ad41e08b5b159e2d54b1e83492791061e5cf88330c2e0f0438c8b5d14ae2b745c393410522190c1eb846110ba425c448417980ca12c40bc8b2702f2201c0328b7f20f212ac5b08187171505e60328179164241e456d834907b62e148238b788b1b04240c4417980ca05e458c90790c7e2c6c3c2850b89562c520bcd0790c7e05e41e091b70c2e0f0439985410a8612ac5d841798db23d14255868d02f1139e36786d9167d0c36463887b044718f42dd950b0b32090c211850a830f150426293b32b7d05e61e0817917162d842a084c502ce33f42f38685072505e61e093a3170a2d54305910880cb01940bc87672c164de493386cd030e2c945be8a5916de2b7c70d8b9b0c9e091c2ce8877224641cc95e95c30fe9061e3b3914b07aa582c366926726f2275c0c38b19096e0f045b18a4d0b1a0c345a941878ece452c1ea926726f2275c11185cd0bde13141e08167030e118c2a48c7d0bd2139a0c3c4b7030d173658d83c116ca293c56a86871705088e3b3960b0d46499c9bc89d724d6088c58b8b1f147e2b1c5918b15048e1ad42a190fb0773555c43b4223ac161a8c935876722960f54366926726f2275c1dc83c10b1a1ad411185670b9a2b3c5248687848e46748de45cd8782188c2a1912f0e6a28e445f8349211e570c1c9422394a6088c5ac458d8e322b745ae86230ef90ee693581878782292c5688b6d16a20a441a486b50fed05e603281790772061c5d48b2517122df45eb8b6f28024d0a0c3c179030e17345a38b41166e150493a885d0efe20ec464880718aa2c045a48b4f0b1a12dc2068bcd1655173658d8b190a824f5c58b4187830e1a1c5bf8927013615041e08b7124ea1dfc464963b18aa287c2e68b948d0f061c0bc8b8a830f0f04343854102ce061c5b187c515a5061e1e0854102ce152c0c3889f07aa0f6c42e877f108258ec5688a070c96118cb0b45cd8b9a08a2343c17916ca1a1c5b946d79b2e3012343c55507820f3c34390368d1b0f6c56a46878ede4642313cbff17050ee61dc8b25077201940bc8627150230045f58c11279e059c430917f0fea2c4a313c62717ae2df436c8b6f279e1dfc46b8d0b14b1189e5eb8bf314e21b649708d0a877301940bc83b90c4e1a1c5a38b41166e2d3c4038b008d0f2c6c2a08687165a2cfc2a786d7078e2a32343c541148249e48488b328c4f189c3d3881916fd14be34686870d1e4d14297481987822dc45d387f38da62a3c55247a78c4e05e49f046278782189c56487a71792297c35a829107ba31023d3c54107821b642a59279210a298a313c3c102f22d943138a6917e21e9c86986cf0c4618743fc87f317d9189e52783c10db2155431347f3954e23e450187e1825e578c11a93c2877301940bc83b90fe6291c5a38b41166e193c2a0854908c649d442e877f108223244038c55169216348fc87e1163e109424b47f387722c641dc8a4102f235e21dcc17907722dfc1e087f3103215040b385492146296c0b3956f06862a9240cc3c10ede2c1c53991bd0d8a20643cc887b106a30223f9cbd914ce13140b387f30fea2bca3f9c5410782206c8bf877f119656fc62a8baf277a2f6a1dcc3c102f20ee45b1864b0fe6153c8cf83c1210a29323f9ca691aea2bd21dcc3b9110a1dbc36287990fe6293a442c3c10a820cd40c347f38aaa192c36c83c105220f748428d0b11aa234483991bd2a522c0c62b8c1315cd1f162a7834907b64a8a313c8a9210a2a6a1dcc3c10db22d949988a4a82f31f1459287c517521f143138ae50f8a0ee43138af1232e56ac4689073232e12dca4f910f02c249a40bc8a09240a0edc51641798c12183c2fe81790cae1c9419891f309ae1fcc0f9831d04360f3ca2543b98f8a2c943e28ba90c4e2b94313888516de0ee4a4f493b95be32245cd43b982c20ee41914885947a0edc53f47c5896e1f144428b2716322c542a193a9162d22161e38a888f8b1f143138a43102f2b4c1db8b7a8f8b1f14313809a8fe7236412990aa8f8b189c1e092970f8a15543f98543079e40c23f9d62916b91f161e087c50a864bbc45f90d515a11f165d683b715c51b5e88a87f325f9) (ReplayFast.packedGroup 6 0x2a648928d488bcf019429785410bce2dc455284ed16fd179e5648a97271e2d8a297c52f146a2e2451a8a9b16e62e2c5b28a132b2a41c2297c52f0b1a172e1da83c711ee11ac54d452f8a5e163651a8b888a5f172c9d085e717164e842c687710a5e23443bd91cb0bd32e045b995e70c4d16369d0876f0b1a472c2f78c752c7a23e455986b30bd117be4908c030bd71b0c2f4c12f083e08d49e184dc8bcf172c9d08b648b9728d45c5859d88fa28d45b991190b2723443bd928116a9163645f90610a5f44645b944e789ce4a045da44e78c0231d42a18aa688fb28d45b244378db2497a1b1c6b906c20d8c1be8227025e2c22218c65d063d0ef6a0e90b100de553217bc5bb18b50abe037916a80cb01940ba82af077a470c19087610cbe1d5c34a900b24ce1d6c1ea937911ba04b49dc89310c260ed458f8b2316422c6c5638a0b162a28fc71c871d08c20a2c17b43bd855e2c9c15783bd16310f462a58ffc877b0f440328175055e0ef42e58b151416027483c8b1b0a9614fc23e43d1855e2c641578b2700ca1db4157817520f212ac5908b1b25ce2c521decb1928aa16741de876d164e13142a584e70c721c745908b232b1a235446988d12332448c2978436877b41e458d4323aaf61634a2e42af82ea0194191812d0cbe1d843ab93790d2a402c1e891c306422dcc5088a4d16a62de41de8327055d0f463b0865f0eae1a54805875b07aa499c9bc88dd23860c841e8816708620ef450c8a1b13fa281cac98a168863059c2188593268221848bf8d07254a281a2c9cb5b159e2924ace8b588863286c5ae8431173d0f463b0926726f22374096859315aa293c5c18b87064256745c2432382ea12c41e8832316fd0abe14682af0fca215c847907c86470f4403281750bce0c8ca2a85cb1746287c2188b608bcf01941e883348863186c9a0853f08c2027487443d180ca0c84032817508620f422e5c3cd0e8111f68688dfe88630c8c218847d0956059c5bc8b53142218fc29f84610bee0ef40bc447d886212ac191854b0bca059c23e8b5b143214fc04e8f63283e37fa23ec63f123e14fc5674431864610c43788816886312ac218445588fa2952218c54b098a1b3c0b39381076a421422a8a9f08622d6a22ac54b098a059c31f958d123e234429f91231492115429843d180ca05d419185cb07a201922e6c4ab16b9172e5cf863f09562dec48f853f16b90c8e83c832306420f445cf85e51609167631c965e8b270ef450944b3864e293223ecd1f14ad0c8e83c832324260f445c38c450dae1a3463f43238ed641e48c8417580ca0c8c0ba876126f2499c58f847d09660c845988b3d148a2b2c323842508c61524123887921f512ce0968b1a88fb199c3b086c9096505d6191806506422c840328323162e05d41e8847d164e0c8c58c832309ce153c320874711a623548cc806524b61c742628b23079a18dc297c90115120d4458e80a9825e578c11a80a888fb118c320852f169e2cac5a0853f022e2174444847d18ee2d22297c6410a9e139c3a388d50a5e2224231864116522cfc29f8c7708fa2cea297c4e70a9e19043a388d12246131421bcd09162905d658d8b170a5e443c302860f08ba527c0ba929709922c9c58c86412232155446a884111122c549b7843709322c7c19280b523e60a64660452f962e2c6451f8b27252e443c22e86410e3644642aa88d5108222241f9961f1aae2c5430c90af11210c8e03283230ec21b2419084b39a02504435184dd12721582239c62b12110f762b391f68647019419183dc88634d1c9a043dd86420f448c98b9e8647019419186c9066a37d21cbd2492a110cd63b5809a864701943648df500ca1dac1918397079a496c969833516c62dcc2a790310a7e2d4a19ac3dd0c7e2d940b38334872f1b249c083b5072e2d8c5bd86cf1782059c231854f2c02235446988d1153224148cc880122460d0c35c85310a5a130c29f95d316a630d45ba4397a7020ed41cb83dd8aaa44644689123268646421cbc63f16da588c0b384c50a964704468912320e614c454b85f5250d0cd65b2958b0a7e2d42191c323066a43b43b58aa1076e2a0a19ad0ed0ed6443c30486050c1e17ac39c83b5293e05d40b084c90c7e0c84364872106860f347548335102e446446a88d1111241cc1c9839707aa17a42398235220615b42c99176872b1b3c36d8afa866b589c5b6432386420cd41ca929717462954364843106450e563648321066a10c41ca83dd174510c61da83bd0e8628621eed0f5064629ac52e936514dd0c8e5b58b79258a0c8a1cac321293e17ac8768161076a1dac5cf8b0f21ea1b3c9078a54866b0cd42d19297072a496c1da85a309650e566338395149e292c3508a4c872b496c1da83950d9e4ccc3fc816715350cd636483d1066a10c41ee84b3974e2dc45bf87f3171510c61da83bd082a1d0c5068a0f143627f44468a1487bb319c1ee8a491496117c52793f314990f761ee8291072a1b3c99987f902ce2aa49e68aa6872b3a6c8438167170d0cd61e8809b0bd60ed4a4f816118ce443c22e8335149a4ccc1f7861917650cd636c8335220e234483992a5072a0e4c1a18a2e87df0a441ee874887a31b243b585fa830f14fc79f41798d0214ba032c179164a01940c383d126f231ec351883907de49dc25580cb096612bc2af843087a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c5aa86ab1419139e83c8b8286670fa4a13910113f20f4c1999063246d0d8e04d82b580ca1dbc1b183e911820ad427c83c917090ad63b7806506c60fa4054866322021c9c18689f904ee418c91b85b707a60ad422e942302c20ed419288c10bf618fc273854123e9139e31f8617095619cc27345fb9716150430088bf10ae23345bf43638ede02a41b184f90bef17d41e4c3c916f117d683c8b848bdf2314a3c94f486c70d8c5bf8ad30b07160c468877b18ea2a621b1c0a900ca0d8c36c84ed0b96179c56a8a8311821af41ea955089db12ac27645e78b96179c51988bf20c24db49ce8a4e8bcf0f8c88985938d7a41e454d4363861a019451a8ae106c62e2a24dcae106c7150426286170dc22e749d58aa4861b0c34054806506c611de2588770886b10d489f8a4e8447164c1118435ac4228ea111ca4f170e4cec11143638cb61b94a8982530ede2de43b7865b0ade13e41b183c98a8244f435e8a9e86c7172c1b188d108ee1dec89a93a10bce2ada1b1cadb227e2952186c0a90cb6019433387710dca544c1e4825384da0fa406589f9061a094c1b181fc8793019405486670ee2185c21a8b7f09360f2451a8b730a821ccc2e7c8bf20c22b4c2c1d13f1499126e5bf865b0ade44d47f4849b149a150430b85830e5a22fc830913f15a5160e35e86bb155d126e2e58b7f0b06126c1f18a4c8937444c24d8a368b0741e457a449ba27e11de83c8592886b019405486670ee2185c23b83d3066e310c51a84350a821ccc45f90612b0e305c7f34435895610d223bc65b0ade44d423b8fe909da126a23ecae10dc211f2276c5410c7e1e1489e86bd1529126e2a0844d098a2b8437086170e321ccc462847d954a1e845ca44778cb615bc89a85cb20f210d62c98a4f080758845c5436382ee173c21a90928453461422040a9845202a403283ed24ee1d74473840318f64de4330829b22aa1b343b38161171211dc5be871d0536198493b84c506c62f8c5618c19161a118c2a486470d72159c1a0849b0fa111de5fe8b9f17ce307426284630a92190424d885d0a61100e11480a900ca0fb493b875d11ce100c8a58b8916fa2e9438e84c5154629645d08b9b15be1ae42dd8d6e880708a405480650eba2e245be876711ce2e945d083ed06c749dc262871d15462e6c2b385bb115e2b7a114c065015208a48a783b526f20fb493b875d11ce0f4c1b18403285e150430088c510de2dec35a846796ee2a64569837d2a11100e2a0915502c2453c1da93790ece31ec36685b70cc20fb493b88e70e4e13142018b9f15fe11da201c4c50a82185c30084ed1996231445f86b5162221bc42b8cfd2a122334ab08baa86c72dcc1da876724ee2e141b1871915522f545e88aeb0d7a31d431e85bb06824cda114c065015208a41f6927711ce100c51591b92bfe452c1da81610d9a119c23e8b7888cf15042338b9f15fe2daa233c5410c2e13b4665846689db185c2628ccb0a822ab49e08aee88070194054822907da49dc4738403285e11f62a08b7b16c61ad4ad288c71112185c5268b7718e245d489844038ece1504262840308ee49d43bf88c9255a2a7a23bc76711ce2e7c38c83ed24ee2f745558567255a23146298aec880715041f692770c2e100c35a89d308cf185c35a872d118e21ec5258b69212a2b42201c617098a1504473840313a6102e35e8aa08807185c1f6927711ce2ab45ef85670dba160c57742298eba2dcc1f692770eba239c5b282291456452c1da8b8506c72e1c35a963d118e21ec55a422987da49dc3ae88e70ece172c5c286170452231c3978c75157108a643d8ab5170d02a62768ba909da11f428e8bd700ca17d4054836316fa0fa42db851d0e4e100c29f822907a6119c5af4229896e08a4198881d27b20314a51847729ca3b54017840b26b61372201c6d9098a0fa414d85b70e3a14745b784630c96045c42e885b1082585c1e99523246e119c0bb833f08062e4c33e8aa2880718a4201847722ad0d8e2768b7d09da11f428e8bd700ca17d41f4829b098a17dc1b1952302c24c6c5b743638a7e1b64262851d17ae1c745b7846316be0d8c23186d9098a446446988d1224614c40b09423067e2a8c31d871d0cfa242c2f78b928bef11f427693d716dd17d62768ba909da2df4276847d0bea17dc29f84b716bd17d623e84ed0bee14fc36c84c50a3a2f5c38e8b6f08c617d41b1d11911aa234c4689199224614c40cc819f174220045518b5f174a2b7c1a8834106c517d629f84c50e3a44644688a590db224ec5518b5f15be48542fa45f788fa13b4532909116dd17a652c83e315bd167635a95a487930f1c1e48a0089db11f42ce8b7f154a15042768b708b3b11f42ce8b6315920f1c54c459d8a824f5c6a486bd152d11f6032847d0b19126e212884110f6126c65090fa88fb11f40328a35171511f60328a3516e6167423e8a350b962a6c88c88d10ef6472c70b85e9170916762e5859c8bcf41c470b8a268a5f28d45b940a980ca14bc05485e717522a8c28e8bd707a61c745be8b6f098a446436c84630c9623449f9912316be14c40b0938d15be204c2facc87172502a603285e7015214ba2f7c6c50bdd02a638e8ba916fa2dbc4858aa3098a446436c84630c9623449f98b5f0c762b7c64380a9172517be097841f19e1179e032852f0a82179c1e38a97154a) (ReplayFast.packedGroup 6 0x4e442ee92170d5a37ac7c381a9202d0cf63b5838505ee476c163c2c71d3508fe11f8434866b0c9c03280a9004228d43b5876d0dfa0e1419a941d07a20cf41ff8436889b0cdc2eb9320886f50740fd43ffa57e0fa494f83ff0807100c21b81a9032636c221bcf3f031e3772201cf251eee06746df43ff9ed20b1c6c643d1a83a1bf416d833da61207e211fc64d047d0b6ea6082db0352064c6d942db85b63c9a19ac5b3261207f4054876b070a0ccc3b692bf00ca0fa494f8e831ed20b1c66f433386660cd40d281931d090cd6a7d8eaa86673c9c7c181991d210c9e19a80a885ef0bdc7558f830342379a17bc5f3034a06a46c842db833a3702163cb110a9e0f22158c7430d3a54ea129d5bb16c908fe11f9661064e100a11fcb7908ce2e12010c0a900420192119c5b3073e3652010c321004208cc11f84ab04a60ccc8688337086a0ac416d871d173a2a945b08a1f1746159c1e1833c85632a6c5c58b8514262b545c18b5507860f8c3f3423f879624c2119c02104a61db43b586fd09560ccc04d8d2b086a08fc119853f08062b3c5ac8b5b086e1fb45ae423f81361c6c6958435047e0ac426291c119ee49444698acf152a2d742f88c5285632dec54c8ad316f20bdc5bb423f87922a6c5c28ad5170e237c5c1402186420ac411f8253004212ac16342db8c9a11c43268403089a0c9c1e88b52858f0ccc21a833707fe08ce163809a8043196c2b7872707960a5c31c92f1245a441484f86110d2a05cc0bb82db00424364236823285631db411f825301360ac41998337095610d416383ff81361934868840307fe11c65bc846799ee2d6a1ffc38508fa0c9c5678a9516a62d741be854b1fb10b1e19b83950e360e141e48a9b170a284c5b98ad5170e588462d83410d720f0cb3088d311a257ec7ba8d131fb213ac34b42b1847e1db432d856f04a60f2c14b8639226a430c236847128960ac421a826d07d20ffc16342b18eda0b7c68c865b0ade18e4861847108da0f2c9888743082a05cc34a8021046700c4a4385af04665062129c17b2a0d08fe32d87270ed61b042d194050f2623f4372825321a20ad411f8a5b13fa28c452a8a4d149e28e4528871b0db6186c24d423f866e08fc38e846717462a7c50c8b5b05622e3a233c64308ce139c503847d159d139e938871d0db611dc23e8a9516a62d5c24dc341078613142b286bf1fd511f6193871d013a30cc6ef833d0a960f0c54c44778db61c744ff8a11141a28541a0854b098a159435f888f1a11119e38e8aa516c2287cb348b94847f0cdc54d8b8b170a284c56a8b5517020d0418195af0e361b6cb30809d0aca1afc6e887e9234a130c11f444d8c86100c1939568886f2d841f18ace886b296c52a8a4d149e4b9c5244403943e284467b8a0c856b05ec91040a9844602a403283ed293a49dc3ae88dd056a0d8e5be943515462b7c5c48b9b174a13142dd871d0ace22ba15ac223015201949fc86a507da54ac0b0949d0ece49dc3ae840318860ccc25583630569100e1f6949d0ece4fe435292770eba237488d927f076a0d8c15a89f9048610d42a0840316ba2d6c6388b58886b164c1e48b85170e41ac5c142b5946229345278a49098a0ad21b1c76711ba0d8c2a08403159e2d745ad913916b1100e2a0846125de231445f886f10ae52ec4668683285e119c5bd43638b260f245c28ad5170e53545c1433d813a1184630433387d2032c88089f90bae09dc19e916a8447088c054833306c611dc1c28b7d15462e9456f837d20f22e242a5901886c7088c5d44333844602a419984b117410cce03280a904460d8c5d4863f16fa10d419983e9095623045af8b8908c2100a199cb9b0bd241e45c484c50a960ccc681443595462b7c36c871b04a617a483c8b89098a152c3a788d30f422e4c36185c51a090d8e3b782231742088c1b18b7c88072e249f98b5e86c70194054822317521634ac384c50a960cce46891231a120c362558b5e8447088c0548333096202a4032836308060c3454c44038a8213b493c8b9e861b019405483630a824ab446388890d7a352427c8b792202185c31f830c86c712c41b143c995362b541be8b8686c7172c1b18a9f07920e5636c83948793164c54d939d2aa10d8e29785f50db21af42e586170c7e31d4aa888c7117e0f54444906106c50cce04d8223815212c41118333079210d42a080a900ca18fc20183e9220227e4192827720c648dc1da91f4886b02a4032825308060f22129c65b0dca544c1294403815213b4273858315090cce11180a90bee0194199840300ca02a42f38a82866701942978c75117e418446388890d7a18fc30b80650b9602a421b833300ca0f54460843488070fa44608a9a86c72304b108a4f06674404186c3250cd90ad6b22963284470194054822309620ad42a08719061a2b145fd8c1b0d7a4ab426285ee861b126c5bf42b5889a2e8c15a83e9220212ac4608325177230242a1863d23e9088e05480650cb61b94a898253015212c4054844d04460ad41998aa5061a2dfa199c3d3066e305c7f6430d898a150495688c50cb61c647f4847c856b2a9452d8ba318ea22fc83090790805088e18680a900ca0ad43b8833306c6088c27cc54109ce2a8493c8a9889cf150435e92ad1a92173a111c5cb0666164c29784ad09ce0f54460822289cf139c32284370c4a)) (q (ReplayFast.packedGroup 6 0x20142c6c59300410bde7538de3035e400a042c5cb096a022404280210a5e476c3b783850b1a0bda297d41d0a0e0fcc8c284b10a5d172e25a80870112171661090b100de12dc9aa45b79d7606b46ff459387e64a522c7c1a9034a35ea25ac55f01121dbc1c284b5010a163ca0e8cdf0b1a0cca2c7c0890ede0e1404281f903f6160c6c682db0b1b12c40594583a94612ac9ac40d781e2035a2b7c1eb0a774544a9544d38a120fcc3578cac896b0f3c2af8089033636bca0e81f9096e528a17dc0e305f512761b486f5295906860d08eac886b10d40598f2889070574a4d43ff8c123b82044c021292602221d6cf69173d02262af8088840308041d683af08663eb2159c1e703c60acc28443f38d2a1a6c28443239be20ffc7a8420994724cac52b4189a94e06240ce81991b2106266d981af1d09022e367960680070114001408983120084044819b1b5e50748a9943903f607e4283869f0dda4c24a5190db042e0c5c9bb408980420624042808b283a454ca1c81fb03f2141c34f86e70dda03ac22984a30ee2091486d821709821ce424783170111022e0c480850b66337c07882090ed6022ca5184ab070a0ccc059c53b0791022e66f85b303fa0e1419983c90136153c27384ab015a02cc04593112711082601080850f0e1dc20c4c08500420624104941d2162141c2638d5d2c5a1dc426e8415218e0b5a104c1891332021c6104189804202140808189283a42c408191532872141c2638d5d00ee58b437691850ee21374122843b0e7207fc2509584831300840428189103e07c41cf8507079a082424e9388841300840c4839f03e2141c229890f103e1ce439b8101010a10ec376820907e50626010808528fe134c1e683cf0ed60e140c48d9523b60bdc84183c90136153c2738323012a1de20c4c90f2606540c0c484ab096a120a269c0850746134ca9d856f0ee1134e010966b07a5120e37681332a710ace35784d30905066e0cd8d8f1c260aca2becf95031e37e22b7c787004114ee273854f013514e629c81ab034a39ea29cd33f1e09053e29c90b9029d097612e825b004e01c4068452fa2a61bb4ae5843b00ee42c20c4c0870311053e7c0814b029e3a620c4cfe5195604cc0c442098ade08220cace7b1d8e06546d2446d84364192147c28f08d914b68018f7d034a3a9a24dd4b10a7607c423e40858ec2008404286eb27f20f3ca58849b22a650740f88dae89f3358c81844ed8b7616f453a41a19f0a06846f44483810e0eac0c4447196460df456340858ec20084241808503e249dc23844eb96ba0df456740858906507424d808507da0f3c6d744e796222db2042c49b00421bac0fe80850b65129e0f5847c8937008424d84a72961126e24d84a783d6120a24dc02124ee1bac8a98471a83a11c2241c02108fb1bac8a944778eca0e1209fc0dd027d11c62638d4309bd11b614b8639171a3b7430844678992138221bd02d09ee3c1a21acf531d6606546f943ff832a3ac21e8ceaf1e9e06546f643bd82b648c21cac0710ded0646374897a81531afc7ab402181520e540c88020872b0194054876107da1d6c2fc93b8804300844984335844e16c42c743038d7234ca177c06501520fb43b0949c856b40cc54483c115450abe27884fb1e0508fe30a857c84571314972402181520c8405481912426008403282b50dfa08fc12986c928224604309822b055e0c0c90982ef066a14fc5ad8a9516ba2d5c9c58ace866b0e54909871b07a20cd454f8b792b820ef456d4335a132445c26288371a522dea181cb6b16c64b9c5a842af96ca2a6c5c28b872bf62e04181864b0d7215f2115c0a900ca4604309941124260ad412983b5036a367420691f91896533ca0e80b1055e08ac17783ff0a7e0cd493090b087ff1c6c54a8b5316ae2b3c36c84c50aca1afc435857e866b0cd41e8c71b152a2d4c5ab8acf0db20ef62628d5b022d0cd604e90991b6e37f46fd8da9098a111c02d42ef88ee281a115c71b16c62a5c5a88a0f16ce2b4436c84c50a7e08ac3d08482855f2d945098a9b16aa2e0404e845f10e611fa11fcb7116fe287c5c58549098a504484c8b60832301940548021055e064451a876b0eda026c2af841502c20bbc31f82530dfa0e543a388d311a221bc891823f07d248dc34e90c707fe2a6c5c38ad52bf6575a11fc337047e376c92d941e847f496c11f4191946a1dac3b681912a3a1bf404d825324b64c3c11f8334832328d43b5809b04a60642157c55f055d0cf67568de9035e405219acd77089a3d046ef819d1ff10c9e7568f4b03324052163c2c70a9e152c5e342c797a615545f740b1816222940594253858e094a177cb79170a2dac42c9118858f153c2a58b62855f019419a839f01521bf41639309055e0bba163c32701521dac1ca838500ca0cd41d2839f02ee05cc0b08021146a1cdc3b686fd07a20ef419e90b1089a01dc03a8069086a4afc1e482c70c7e1d1c468912307fe36ac9c885dd242e4a321dec0a90eda0cdc1de84a6886b37647b981a91fad0f4619380a90ed60e540328335074a0e8c1cf817702e605840108a350e721cdc3b68727064a0cf4858869900ee01d4034806f077a0f4495f83c9058e18fc3a388d122460ffc6d593910dde39dc26c84c32592123a1ffd6650a5a14c429f84c516a50f4639b83250ed60e143b684c11b56) (ReplayFast.packedGroup 6 0x28605080d6877b02841de439981420e62454c0a124611ac605086b0914b02847c846ff81421bfa44fc0a1263919d60508674913b0284a05424181420902448c0a1254d0bfe05082fe857b028415e488f8142366a0c5c0a1031522360509398910b02848d7431181420c4243cc0a121110aee05082ba90e7028444e48718142532a316c0a10c5921b60508c8c90d70284abf48698142433a430c0a1116d20a6050882890b702846624859814244d2424c0a122ad024e0508092908f02849c9483581424f62419c0a11fc5136605084d8903702845fa4819814251f2180c0a10601205e050948e8a030284280481581424e52246c0a10919204e050908c900f028445947f9814241ba3fbc0a122191fd605090c28c23028430847f38c2e57923f6c1652c391fa61e08b228fcf028439386c523ce35ac6ae47e59dca32923e8c86d128d1d060b285530e8245144498adc8f8b0fec215452b878214aa39acc5f0e691e9e4a483b712e11e8636786db12a11ce60ed8ed6803321a400c44f3836a13cc5c5854d16fd1a5e34b87388d23302c2a68bfa8c131a443044793aa0a045a3c4c163094312844d8477d92d61de64a985e5128d1a6634c892d0a9624ba3a4c65b0e951d062a986cf0d6a41a488e473998021534608473193be152c4f244f38d1a42da129c25309e51be61c588488def490427886dc8ddf30e456d4397872e1b721b2c6b52b4a231443787190c7a16ec1b28c708dbb1b4434446d782c6330a360ccf713751afe050815d24611aae11188e700c91a866e594de8d3f1a644c6854d13251a662a9855913011a5e2a995d48d1b154c2ac8b728d1318f4ac746878d0e39040e381c31c451a1e7368fa08cff09c464e467392c215544af466da23226fa259c4b31421199676c81bd03863b1a294c7030a523b043c48ec88cc71b3cb08465d8d9e1be22f6c1c91d81074632e81d103aa07240ee8e2a83a319742f68f2f03a2391232ec65d0cc647ac7954663837a071c718465d8bda3e5a32dc92907ca251a323c55b0ab225d2319c9cb078e26aa0ddc3d5037508ae2a5822a87df19341f746278682189a1dcc679077114a60de8f328533197414c43738a7a442c8ae867f08c21a241b985288c4f0f8c8bc460b828e3482304c6dd108d17ee2238c1e8be718cc66345db8bb61dda2f7c6dd178517a64b1896712522584421895e8bcf021410945c5821233922ccce331b8a3e2c6f7416382ca058c58d458f8a1226b22c6c46124f502ce7758369016515e60c78dd68377391c0e281bb1c6d1426284836906ce368c761818f1da51426284836b1baa3dbc0c78f388adf2e341698edd102a08f2286c9ab13920df44d645099db6369c0c78ec889a7134c6ca81c503ae368471944d39b0a163c6bf44a182ce2702236cfcd21de3c3a226c0d5114a034a21ac4d31f3d0f466da8d93033a3a1a1d7d325115a3a5c0d78dc68743009c015887101590d1e038807528750cae03b8cf88567143475c4201868e09d2063c46d04a9030603a945e81132e7c56d89f5076e26da042c021010a02240608d5d124604c4a15404184ce0102060c3850111022e045809a8113022404280210bde083ca0886c92cd6484c0908f1324a902ce1b68fc4814f13ac54a4089810a008404480c1009a04c40538cbb0e29029e0108085056647fc060941d009a022419581e303d62304a9596370d4a080405383a1018e0f4405992b6818f031c65842018566030419581eb118207a40f1808901e6008404291ff283a08042f483af0c4e10d2195c08906560f4c1628085018250747d5432b81820214a0e91fc8567021406082b303c60f3c194d41d033d0ace010808501120304099941d079e0ad4776891b2a064efcb0740c181821632080d1c91f19030604485ef0be60214010810102b6201401080c1056a17ec2cc40c1889a0a5ca8e83b125f20d340904089810a00842f7820f0422022437391e90bce15e438a871103c607a40f583290ba60cac34e9549063254ac1e782b52106407a044c5ef01120f3c0608089004202142f782b30b1a04061e791ff07a6040410784c722a63e9434a86a50dda0fa428384dd08ea436c25084ab102a0b5a159c0890042040425884c722a6142434a8474818350740f1856e811317bc0428089283a078c0cf40898bde021406082b301122014272c4e50c1606cc0d88d9e8113008404282b3033e166450e829701110ace01082110565067e30485c5033e06c474642b38a0e014423586270112079c6b082b28c4f0a5c93640c18bde021415a80c10b321394305cdf7035e3ad22ccc085100a1662060c2b50bde008404281b50c16079c0f282f3297a552415193bf206e401c7f6901f1cca09bc060809b0a9e4642305c021010a17bc10785fb056a18267aa8eb5033240d22fdc4c722a6048434a80250b4213722fbc3c90a8217d65d28aa306fa2b7a044c50700a202222f9c02122a61a5434f86a5096211d22f7c0850ac117a615a93131439142635285088bcf15e464f87148b9f246c9138dcf035a3a7a2e2cebd1ece065c81a44a189421992297c09d1b6d134e0c78dfc896b50440584089a76a134a042c0890eda021223ac4c7002a1374ae78506810b0224010808520f645640b89567079e11d425a880503c6572a25ac52f133111d623a85c4810b12d404285cb83c6))) (q (q (ReplayFast.packedGroup 6 0xe4e4b5837d12810e460428968870f1d849334365810a251a177c0e90ece4de2074c2ef2b8e03a42c9896885df03a4177839316422e8452a8b970c922b6c1eb834911ba0d945bc86eb098e454ca9a8123084621fa1b2cb9f0d6a41e45c28a55172e2b6c1eb83490e3e131495f94c485df03a4a9b82ef12d103a646e80e8851b0a341df925d072103a63ae88f701d21ba463d83870c2e0d9449a88e113f10d961b280e8870f25b41b2d5c70b2503a647b875d01d22e944b68b9b20f2164c9e995372b262962074c75d11ee0d940748b9912d6295c36f859307820a441eb82470dd62784091915281d323dc1b2875d069203a4529896707ae110a074c6b511ee0d9430b875d06920e1ca58849b07aa03a41e084432b7a4962074c5bb0d6a0d2438f8935086e258cac9852301d10e1e2dd863d11ee1d741b286170e3e0bbc49a84372b260e1c83c852512c50d96a9f953709561a8c177883912c225ac4b3844106c923de3ae8adf15ba1ad447b95372962126c51c83d515aa0a44620894691ef0bbc4a3487f8dbe091c43f475d91ba1d741c98b2311ee2c7cae382ef12a523de1c98ac720f2254c58d85930a8254dc6388247147d1d761c98b24880f02144a943938726101c042875d09561102203c4ab07260fb432f8d6d24ee101c04288f712d522ae54c8ad306fa2dea220cc9512b90e4e1c9896c880f0fb43b3949c8727197caa18592855f215426a83931302499cab58441072e2df41578560872f14dc29a86052b590abe48e83cf055d0e4ea4f816120f21d9442a8aa3164a50d45d286b915be17d41c98b9b072e108c9f58e1a87270d0c93b83d5080e0e4a42ac2b50f771eec4b647d78c9a590a37fd3610dfd1eee15a8a090f291ea62ad864b017225c23cac2b512810fce28383f3098e574492a466b97222a741be8ad68bc309bc139866a8b9325bc4b1920b12a515d67cc88ab1eb5151e0468e3c8a073c1c0db8f8e88f716e495d892683473cbc7a981a3034e3a2c6dc92bb102a16e2221c6170d6a0f042f0872e8327064c63742ab8d2a414a122cd651256264c2a8897e815f054422791688023004477980af1fee053412240af9fee004477980af048b5074752422d88b635ca057c561015e3fec0088ef3009a3ff487e8fff089e08b427494731e8604240f1923c845b3fec0088ef3123a3d0c0cc8fe101fa14843d187bb27ea06d40f4816d01063942057cffb015e3f847a185610022024c77940af8ac23f741228de10f5a21542088fff0f521f5c0088ef302ae03b4155845b13ce35cc12f82811f7e3ebc023835b28d6516c11685751fe60a8c24580ae85573f741228de100223bcc7fd87ad10aa218c3d187bb00be144c274891d1e86066407e8ffb1ffa14842a284792946465472842458f5a215420887a50f92218c3d487d70f2e0044779824500be037c06c85131ef6394427481e90e123ff42788ff4848b3ffc22d8ffb035e004477982451ef6055c07a89e7012635cc7fe82811e863efc2908faf0a8a51342a3835b28d611ec1559110848b1e5410340938212078c94440118ac203d47fe8ff71ff6051c27a80931fe6112c2e480a51d4a3d0c22195e10022140c23c847b297a3782049cffd1fee13d47fd8d25142e10041228ea528ca17247a1844f143e3ffc6f085811d4206bc049891f036a076460a8e50848b285c20081231456091468d8fde945703d47fe815b1fee13d40a38ffb1ca220147a185210bce4cb250fc48b2979285e7fe8ff709ea051c7fd80f51fea111c2e48ea50886285c50a8e512bc2144c24a801119e6212a50bc0f51ffa3fdc7fd8ff5088e1724752844309ea016c7a14a15820607940468ca70305110e0da84428b9313d469280fb28e61724a388f4303b206bc72888711bc1283e2008fde941b14840ce80812825282e27a891e94130eec4a947958f2a3bcc0e18ffc8f2b06d47fe81c7037a07247288f431fe24aec3ca8109247a02347528fdd03020e7c7f68a0386ae25023cacd25257620543ca4a01840615824fed129154a27e44f989ab1532154491a92110d762a843b18a9c93f302144a049d196a615344e849e599ea1b9c25b876f0c0647945e786c50dce1afc8f149dbab3e25b24ebc67b067526de09289009303197cad6883892eb01348f6486d898e1b2443649718932210496f49518e3e43da49dc76126f123f60d591ca81ab49cc47e80d492731b9c36284c70029222e2b285bd11151c0ea4f80b71992119a2f6c7030bda27d22b6c2270ad924be0d981ab29b9164e177822289db056c0ab8592843313b410c8a7b0b7a29f2496c085126913b653c84ed14ed249e4938e9d1c1a074c7404927924e38540dc8e8a924f071c0de8e0a924312242428610923f051c07d9362921f2c6c58c9211162913ce27990b68d23202c48045ed8bda1a42381c5ed13b615642a589e28bdb154c2ac8bee8a531c0c2f685288feb18bc3fa490987762b1a482c83523f62072481cb2316422c7c78d8b1492031b5497548fd812218423d3c7a712a923e68b0893491ef25744b38f1b12d110de4b6894712ce25a489c896a855f240c157843691db131ca9a48e7938a26b412389a891bf15347b548cd993646923f2c7e518ca3382465c95f12c232244b348b7a40e0c5c18848b381d6488a1c3c56705220e1a456c1692149035e0b281671371) (ReplayFast.packedGroup 6 0x579405a842312ca16c42dd85bf0c62440c666896700fe145414c93df04a20a8c11c43bd9f5224d494783ef12a50eb633384790ed63e8c07a84c119c6116c8eb435fa5a2254a193c77b1c2d0be63b0896e80a706bc029423d82ae34b20efc65f10b106464af842512cd061e26383f3283a0f02062c331052655d2039d32f047901ae2a69630809f031437e86c903be0be4027925b0b46402c1da806b22a2061c2558253032224a4286832680d71bf406281df05f2013c92d86c9076a402c2d184730e420ef40ad85190d4a084c03584ab030e01cc129904d032224a42868f4b033a37a2027c35f0dfa4c3c0628eb703be45048a884cb009e18c468e83b52772061c0c889290a1a06221afc0c512490be627680c283bf0e5485d41918d9211cc04d82f90322196c4b489331282251ca1086b906fa0d049c588d3189a077c4b242f9970a58941e48a9b14262b54a10868b0d720d044698b81189a077e40086310b6252ac1af41918136022c1c281650aa6064498781df07ca0be454a84eb1e950be629f858c83bf2b3c503853f0a5d064636486371581061e36486fd08e6522c1018721173e272456e896b170e05940c3808b013618fc1f285530e9e077c4688b7b224659ac0c8941d0b9a11d20c3c473201645545ae83ad02ca061a156c3851252143419980b105b507de95d937a818b0c840628085055a42040fb8390855b0fb44b741f7810a07dc49d896e83ef02141e58fa9066e00443b587610135031604282f9079624cc0428391055a09b41f4846b28461a9419f9637076a1b243908941128e103c3b5914109ba0e4ca0e83bd081a200c0fb8965018a106a207c08504da1a9419f941112821b248c09213228213742fc8965022648e416b86210e2216a2156c3910796021449a83371f5224cc4a089470c3618fc1da8011227e23543f588890c3e0ab42b6896485f302144b4951d010a24d404282f907c6251a17cd51d010a013c92d86c912624e043b58fa912ba13743d0905f082a103c30c82d70bf21a942d4879a85df16dc818419182ca0be206bc0d70cc211e43b087650ece192c5918b21164a2c644a986b50a86019461689b1118e120458d9079162e240c2ab8190826f138462584de81af198490f937901ae04dc5924163a0a23c8c27a9056826f04dc274847913622b1c4a98125005a04b40c28b1b02c614fc76540d796461ca417780d713022c5a177c13705de124427486610eae1ba458f8425209610fc9be838b21d50bbe09b855726f226c206bc1370dbe0bbc5a280d7165e4de44da855709d211e448746df964a04dc06b93790dbe484417746df8a9215344d942ef826e035c5a18b4d0a7a2ccc08b877f11921b7a06bc13701ae0bba36fc40b2c8d0bbe5a182ef030a1b7a06bc2ef026e2c6c39e818501ad1cf658d82ef026e1ad424089b08dbf13a42b089b1158e254c986854d024a059476640d789d22b344ad89b9024a035c2a68ecd261a158209bd21d163100b609b813d02761a9c27084df005a01dc94c464baa6e131c37594b9078112ee26483c1257612ea31ec1650a82439a2f9c4c7277e41e4a4f83f3078205548c443dd898a152c1ee4197832e3e3a2f5cc8119be044c23d44f989f21a842e1c1b11c79164e1ea89788b0f2e142a989c6850f0a1c47f457381d6223a292c75f0e7d025630385ff01d6204a00bc72509aa527c88784c9002a025400b441b8836007a00dd05b02fe006c00b410f816e15844928466802f005c0874523802e1f8226bc01711dd0ace00b82b289a7005c2f543b9802e0ee2237c01719ad11ae00b8cb887af005c23543af802e568a1c6c01711210dd600b889882eb005c87e40ad802e267a03dc017278501b600b84d680d7005c2f94069802e216a033c017197900ee00b803a80a3005c65d404f802e32d2026c0171141012e00b8ca88063005c865401f802e00c200ec07b002f01b44748017252e06d40348067003e0074025804d0306084c2dc4017802e01a40338586802f06d4025804d0b72476483c9263002e01a403383d70425005e03588db009e007400f818302ea005c394838c809f443c46d801700a202b42a184d302ea1ca4234891512ea088c1ba804e80a30144025865508de12a2056c975015a05d400b872911b6088c47440ad80960134737404f91b6005c2a1801f003a134c034806700a202b44758b53122a1b64325874711a21dec0278919084a04841d7404f91b6005c2a184d300d6058402788fb122e23f40ef44d382ea244a1ebc175002e1ca446d838d92ea088a158c1c31c7d01ae025804d00d60ac20bac8db009601344f987670962452c0ba89f711b627cc258876722960f5c0bac3ed02e9005e485801f002e0074036818100ce01a4109804b009a0ac62dc88e880db021446d406b809a012c0fc401791b60214034806700d601b41c684d3002e0f2c15844d3871a01a400f812100ce084c47488db00960134269438d80d2007c46d812100ce084c00e838d0e7a1da4a02839f0156389a1c6c06b00d20e3400f88db0242019c109804b009a148c2dc850d0665148e315839f20bd126e31f928488871b64aaa404f80a2013c2e1936a886f14f445643758ab60dd49df88ea87af01a4033821287834dec94a84df0a0a1b2c16b410f821e47bc0c041b7a9c215cc0e181b71e950efe4b587e91749)) (q (ReplayFast.packedGroup 6 0x6e462c402f806a00cc63c8c3b02aa03c400e400180023534227800d1a2a09c40da805d007a33440718457029a02ec6a08401005e13a4098801d01e203ac61d8c59041a21441e6402f829a50547ef8c7918b20fbc0219168800300f4668800d1a2a308c031800119fe01c46a0802f017609bc1348d2719de056410d935b19f621e4446402f806e02b4677802f26b902ee02481b501c605342b4856722ce1ddc3e6882d085613a4a0a8c7907de469a056c037006633bc8d48c3a80e31004750858101750006131800080c706d40068d15007a3344071814d1846018c2238d4108023a842c080bb19fe02b403840bba66a169c11090db0c2101c62b58567023901760068d15007a3344071814d0ad6159c038807504be01740da80bb1a9a08b467f820b0f8e1f6c08ec24b05ca0b9c69d81f518b102ee0da825f01c60534227800119fe09e4693827310621f2c0428204800306d4071814d0ad6159c0008c5903ea34ec172824b015b1f7c1054001808e15ac2b382e704961f6c3ee87770f3a000405d405d84be01d4038803d19a2115c0068d150ad615a48c4813502764aec657802501f213a463c805d006a349c0568ca31a9a33fc2278047023a345c62c80830ee500f622b800d1a2a05342b5856902ae279c04980f504be32bc01e930d25124aec274802501f231e401a805d1a4e02b46518d4d19fe113c023811d18b2037404190e2823b15ac60a830f1a81017663c80250ace159402e8d4d050208b46778cff06b61f4c16f82e7019a316202ecc79195e09cc44187a51fc2351a01ec093195e097c0ab800d1a2a15ac2b381eb03d234ec62c80dd05d6047c3ce87dd1062092c67f827908b2349c1398d4c801b15ac2b3845701ee0eb4693800d19a2055c4f3805123aa097c13e8d4d19fe33bc6a282731102220c3ed87d5049a08c41b38c791f7a34ea006cd4500ba505463c83ef029a047423c848b1876037c01e800d195e06d48a1411d875a349c02e941518f20fbc6a3811d19de03dc6a8867b1a96338c248840f10ca09cc6a6824126ae1bc41d7440fa82a31e40a687cf0f5630947f08c59195e07bc8a1411d84d608c49a4811c848331e41208d26875f05342b485670a36212c8d0882d0f9610a46128d41141e316202ec3ad1a4e01746a243ad85060eb202ec457003213a402e83cd089e0ebc6a643cd829a144a1d7cc79081e0906611856b0aca111c6a08241269633ba120c4011d4216249a684850481017622b801918f213a4611885310961f64432882d04e63534028867900ba018c22382311a8233bc2008ea1269a5224490405d98f2103c10185690ace0f34215805d01be35041188c3b080246a4677401989d203dc0a68155075e01446938d4d1a8a1bd4227801904e5103e07b845707de31e40aa83af00a2349c6a68d4504e6136c20843ef834a351a1e6cd4519a205344278512837306e449443bd836a021484e43ad88ae03dc47f433988960c72118c56b0aca0d6c11842738ace159437a8273089e170218ec5690aca104a0a6c31d18f205346a2431d863a5074645431d828e351218dd01d1dfe076472f4303a01a076472a4295a83a1e1a128c6c50dce479c8f886bf1acd08de7d48968843b485c140841f0c6208e413a821d079a009c01584df024201bc2eb80ab2306123c18d831d07d211920bac0990c82185c0ba8669113621bc4a095d7128d05d62d885bd12ba485c4b2409992be094400b809912da0ce44b7409984a225b40ba896b0cce524c1d68099046e23443bd8c4320cd08de4af8673222902661d6895f0c8218643339493013219cc1674099876a0a8c1d686cf04a2199c4af845f0c821864a498673222a126c46a88d3064a20ec420888910de336424b849918ee1fcc0248423089203742d885bb046e0eec04c898312ae253451a83031252143c3d4867e813311e43658635052a333404c92d727ce2e346979652846f11e449e8943076e1b2c31a8237052a24fc66680990add0eb600b896e870f156c2ab898c82eb005c4b7817508f2061a19cd12912c505d6128867312da257c0ba86cd08be19048ae88d51082125c372819112c105d64b091290d8a44649b788d511121fcc2d8871302ea263c39286bf260d05d6894897b0c0a443c4b14017802e33a4967876502e90c2e69881250aae1094304401784a2257c00b8339134a1b441858423084a23b44c5433992be094400b896b0b2a11e478d86d106161094220954b12c10c2e30c85bb0d12523441e4017802e259c3748659259a0ce449a892912d60c2c2a8897b0ac625b2185c92908f20c2c2ab89610976258a185c0b924ee0f5422f8641093225ac4a3883f12f2250200bc45f08f2254c18589350cc2259c3748c7b0c9624a44b0855712f62174463806b12da276cb1e90670d66005c4c8430b92ce186493b83d512da4b744a042f98ac24f54061425186160944152c761126109461d6896b06160eb44af82f90e361054364874308be190430c896504a224cc35b85bd11160a9411f42f985f224c2185c6c9076a0eb44af845f12d609441de8761070e0c2c4b38bb712c10ef64af83ad076a09441de812d12c50ef62a489610ec20c2a128c96b12de09442a785550ab6258c4b089292ace1de2128c96b12de1b3c22f86410c32445424d88d5064a0ef441d884111120b7c24c849718ee) (q (ReplayFast.packedGroup 6 0x1344d1941d0082014444e838480a33c2c042858f05b5013601e802e808300bc937803d82b6039c2f3403b8af23dc201ccf6d031e374a01bcda9031e3b7a017c5b30abe4832011c0e703d259ea00cc08705063be413e8ee7058a3c141aa82850b4216442bb8a9c801b006400680371f250076338886b090e2292006c019003a017c817803d1e12003475a80fb02824dccaa282ca803b006402f902f007a3c246a9801d10e220547aa81b526e6016a00ec01900be40bc006803d1e123ad407d93730075006601e9373004640bc01e8f09001a3ad407d8019005e010412f95e1003a1ee4901401d836a007401e80391e1101060118019205e00f4784800d1d6a050401a804521b900e681b9545039e076c0738f550ba2407a017c023003240bc01e8f09001a3ad40a08035008a4374803902f007a3c240068eb50282144c425884d0f5e1e947bc837926bd0066817803d1e12003475a80fb0282112c22784470032408481c902923fa135c803802f02561ec43d2810123521392017c03d1e12354c1b580711f91008e011902f007a3c240068eb501f605046a9947102323f0c225844f088e00643d181b5204240e481485810f5e3a847bc80711f920db41b5901f200e15cc26b9202804700f49b9401d801a354c40a891a801b0034029803d12624dcc81a801d010a258200ec92913be15042a18b53252e2762006c561001a3d5401e8a152a89003601e8f09001a073c81b400d807a3c2407f800d007a3c2402e902e801b40bc3d887bd003a39940069021089600f402b8f08801b00f478480ff001a37dc0409035033a05b42909036803b00f478480ff0ac203d40ad80830046015406c80dd1bee3fb4017902108ae122c1a3801c805f15840ad805120721edc40887b1007a3c2401c8fc9005e40a4229804d200e0dac1bf402f8b2e00ba01cc56101ea056c01e8f09008a354c8ea827708a640a41fd802f0eea165410a8257060e0bf424688728047020c01e8f09028e1ed43cf87b101fe158407a815b008a514c16f80231fda014481c92ff1f6609f400e845708a64084814803907f600bc02087750b2a3f2410a8256804700f478481470f3e158407a815b008a008c7e4822d2072113c13892ff28b608347d99021214e37da02ed373019101660768fbb2189014e2b0880500a64084817844b007a3c247aa8057814a40da029c03d0a0e114420085611aa6014c6fb80ed09161684987933908420fcc01380250c6a01a44344053807a40dc81784e91e1240d40248f55039e2832024c8050ac100de06f80371bed00f62b0803d02c20ca40249035206e40bc029941d1d69014e0898fe10f5a000c43184790a890126986891d206e07a4a0a902f036a3d5473280831eaa3ad407e9035033e3f84290811a807b024c7aa403b9d6a1394a3840379aa6038c06d8fed1cca528c984863b090e0adc40c830125510066223844b20521004810400d8916528a001c4c7078100066a2805d0002322c01b8c7901f6000c0068d3f008a15ac2b4801901921ec43ba803b00fa168461d4019807a351402e8001191605346a581d9039e31646578019011a30546a0403b8002322c01b8c790f4a00ea01ecd4500ba0004645803718f203ec001800d1a7e01142b58569036a03243d887a50eea01f42d08c3b0077014c6a340379a8a01740068d3f0002322c0a68c230ace351c01b8c3b0076334401e80df0352006484e82071a82113c3e387cb1ab210046a680710fb6468423c934d19fe018467782610de2120c693403b806e30ec01d8805195d00ee02e80030002322c022856b0ad203fc04087750f62018c0644037801a34fc6a3805d0006115c0008c8b008a15ac2b4856509164c0c65780ff006e33440ad90a7007616849878cef04be01f4151822e806f064c02f88268033111c83b80488007003469f8001191600d401b803300ae016402a8c7919de30ec8538cd1007a351400c800280c7073c6a5405d8002006464540498ad2159c27b842a801b15a42b2800d1a8a112c209402fa6ce4e0c017403d8002322c0e18d4a805f13dc479401989ea352a006c00d08963512006cd451a96209442680011916053427a8512800305342b48565000234fc0068c79282a13a46a2844b283500360068093195e000469f80390ad615a407e802f03d2316402180830ee6208c00c402f801a000469f814d261a13a4017884d1a8a112c289402f800234fc412801986723512006c03d195e003463c9415003213a40178d40801b003401e8caf1a9607bc62c80011a7e35142258cd1029a0c7441287c907de309201ec0011a7e35142258cd1007a31e418e9375270900f60008d3f1a8a112c2b485670aca50542748019105e350200cd41519a200f40718d1508a6006201ed41509d2000469f8d45089600341de8cd0805f000469f84450ace1f14410800d19a205340f781f118b210b469d400d99a2351495d8c79000234fc0a6844b063a2094415884d0f5a144c9c284e9228632ba000cd45001a345422b803d00ba00bc000806302b2349c1378cd101c6053405d8d41009202b42788d4a817702ec62c803d19a2115c02e802f00024aec63c83ef182a352c0468caf037a24a205dc457007a0174017800119a24aec63c83ef1a96071c49440ad8ad2159c22385da80c7334495d8c7907de00748c480eb195e) (ReplayFast.packedGroup 6 0x37613f9291052e55cc026805b0ee21582026c2972ae6477476e8b8d01ba0fb402686a50dd61d4437483b101ca453c6318eb71d1e4e5c17c40e5809a2e3406e87510ac101365c680dd052e55cc16993e71dba03941d883ed009a4624084813d00ea4564997856e809b2e343ab855f009903ce04c895c809b2e343ab805b01ba0a5cab980f305a64f9c07283b107da453c68c822705b20e3c0269243026204dc02e8dc3027637341408584827716c4a79821913de26847e38541228e278a09bce6f125e38f2098c929126a1a1c8c794d712d6259432186f30dea08fa026cb8d01ba0a5cab980f307da0b4c9f391dd01ca0ec4747838b009a108426f40f3971a596a077d4df1cfe38240e186a081cb1d5c1f683a7043e0d349b08345281e0a0403a8135021a04842b88929128206dc4f4876501ca417206ed55b24fd01160da87e5034611ec0c68196803b1a5c39889fa8033533400c801d007e050200cc019003b53340bf817d281a135400f4019a99a0f5c7828045026239f400c8fb91b5206b4494813f087a39ba00cc045026253341eb8f051932007476f948301e6057c09f8143003236a200ec13101b9006616483ff05fe007407780190675007664c801c818f02e44af4045828a0114777813b026d01160988e7d1dde53341d48e2507ae3c1406e8edf008a36a416993e7171a06b4ab680c681bb0f5c101853901b904c6a6683d7026203740a2cf05299a050c6d4929726050506a6683d71e0a326440a8da90282050e0d681a71cfa04c476f41419e0a3bbc1eb8c99102a36a415489331dba443a09fcef91e0a280c73e413b9e0a0aa409d8da8818f24d468c80c68277533417983d712524c247374137826e3b7c49994cd1e0a069c6d49297283d03767378928818f0b9c77440459dde389406e8045006a0a8c076885f297a3be40a5826f092604ec64e813f05be031c774413b9e2a112c2458f10826f157c78e413183ce2492096c3031ded04ae5a985590a96273a022c04523a1049e2e883b080cf019c018c76f0c0612dc25f84bd0062049a094c151231500c6362862923e251a4018937a824f1b1409b815d102e48e492282aa80cf1dbc8f2871526f6174c033815b0ac1047e220896c823b25bc4658934823707440fe8928820f4a5c4b1410592de25a44b2896712c206443f740f784ea03da080c2951ab9006e9d0801b100d03ee3b18aa081ef16bc9e885aa81e30bfc19b40e3a8aa033650080cc819f4f5485840cd88f2033c04e80cd01c6558c6c540e3896a373a06fc9c115aa04945b940cd819a036640280d8819b484c04284790199033e067853f01be03c440280e281e3037c067853f08f203c4858806f0d921cec3158a13099220e4671920081e311e406f941f1146033a071ca130992450206fc47901b2434493740cf9f4e033c06cc9312442013c92640cf9f4e11e440280852426033675b84ca81770cdc11b80108167034c32a8812815b3f2c7f782e71ccd02963118461086d028e0af95f6812f12cc5bc4095825a0aba03cc3db07f901c6119899880d31aa41c640638f12458a00ec0f70039018635c870a80bf0a8c50e405d810a18ca02dc727051d015e2f8817880ab183404a405390ce0d42028c71d21f101360ae8f58807b0aec44f403b816611b201cd011207a1bd4821402f8d3a138a012c3d10645001e04c87a6800b021400288151ae200140428815000e355465f81d50e4a1c9c2504007800a021485a8814800b0214017837b000a36dc79680df033600bc95d8ecb006600e401480250122023c91c81211e9201dc7b0803b007a3cec1b5800725763b2c0a1844d008a32fc2fd8f5f1fbe10ec27482c30b3e4374308844b0b023d7201ec02f000a066c01c802524723d2401d812100ea02440138db71e5a32fc95d8ecb02864634201803d089a0b7c18983151e16080479a82a705f500f6013809704a9001e248800709463d7a01dc26504d609bc79d8f3511763cfa01cc0051b6e3cb406f802f25763b2c0198039247204847a4806f019a3d8401d826504de3cec1828f3e807730542fd8f5e807300bc07c80051b6e3cb406f92bb22de3d8c7658f2d02863d8427a88f101910016017803d1346001491c8107020a0e1444e8560800b00f416d8085009a001201bc2531b19001601e80391eca100c13792af005e4aec01b814501fe03ac90380cf05be0c4c014803b06d610d400280510e12145c27485950256543c12740058c16426c0028248809b00bc04292bb009a00bc01e82db010a4aec01b814500a6541c2798d8c80a7124401e803701fe1d146c6916f0946014427d855d025101467ce818f1bf501362518506808312941888095103100f601c802f01ce056c03c4039805e50740268041005e157c785803701fe15f421a8147007a0b6c01c81271b921ebc3e3849d1b76082c9578305077100f613c92528073013402080eb007209dc18289d680730104026803d0abe268c01b804505b6051407f8f0b0afa049c3da87b123360144040818f00a600e401987b70ff60da420192af2cc64da4305832d08f23e74333823a80a703ac45d8275010a4abc15182b9059a47eca2d80a30cea20647cd847919c50146135826f007222ec201403d805e00f40cd404d805e5074026805102ba0b6c284941d1e1602144d64051805e04840178105020e))))) (q (q (q (ReplayFast.packedGroup 6 0x5342a7809c829b051c1c2850d2029052e8bd91731389051e4948015138e01344e08541029505169d8924a8287273406689bd002a271c02689c113e61d9c4df92670a92271421288e52095033600a84b1138d027625889bc802b027445f80151396185c066805d0e65033600a80cc813b005404e80cd809a27044c489ca813b418442b809d139201344e080cd137e561c08b89cd11ba26f2066c09d139200544e58617009a270406689bd224e27343b2921d2a921f9c1f840cd813a272437384c70a0a454c217843309564aec94d409d802a033445f809d13961bc402689c1125215040a28143137e1bac91295dd1386471c26f840d0a4d050e35a8617009a27044e98142828b005406688bf013a051437595dd0005051602689c1139626ec29e89ab019a231c43d88c5137e438437b8146819b272c35a8617009a27044c4872c813b2734367863f0cce1bc400a8771009a2704830887528425634b0083d509e626f4ae389c50b76166c36e84230a0e4334613856111ce024c97b4015802a24a4b2f876b0b4618e404e4015802a05144dd80cd2821051600a892901c603363b08c26802b005402680cd0d924a3c02782ac819b2724364866724b64a3c1da89a7135626b4286861b0d721b5434589c3095604bc90b89bd043a16c432089eb27350056494804d030a00544e687610d925044978809d819a26ea00ac92902c20054b358145137d0056026912102c224a436489c1218a00540a6925b137614fc15289cd028a26fc9c09255082a269c8e393c7013a38020a6c015139201348628113275a061433389c10e3a0ed41d190bd079626ac85889a70d7201d42eb8239029a273443689bf135a1434262834106c21ff49fb8ceb1a260a9c61b414d809a06141e593ad216201d411c8077134e26ac00a89c902c224a43648667028a26fc26382bd135a1bb49c585dd2206270a0a2c63f009a270467b822b1376118c0a1c4ab137900560268103030602349d6818512521c843338143127226fc00a86cd0dca1b8c4f889cd09e626b40a2928b079642c44d380750bae096418c89a913d6239c1f190a0802b1c8449c89bf009a040c9a7818502c224a44e0801524b60eac29289bb07aa273429f8442802b01340c286c90e42005494789a709b2044c9d683b5217a4e9c4d58d69135a16c44e183410c41051602689c124b61b020a1c6c90d4a42f43b58710809b1324026926b09aa38d483c93d52162527a026c04d0ece043a02ec05d125101360a6804d0992533c0a18145139641e44de89c7139a24a495d9525137e4464468877b18ea26aa026c143028a1dc4026414da93e0ed40a189c7028a272c30b9079137a273431f84c9029a27243b882cf0aaa49ac4df83f30006311c2b0414d876a050c4e38145139641e44de89cd0992533c49492bb2a4a26fc88c88d10ef6180494b8543137505160a289bb029a05520a2c1511362050c4e389cd20b6051492d4155984e05463649079137a27340a189c7251e24a44d3861b252e26ec04e845f2402103423f883720c2524c336414d92521dac07141438286052e19089ca8287050c83c847900ce272435a89cd137a052c4df899b2b2d052e1f992bb0005051e4e292770b2626b20a2c3b502c201e44d64143a52e26ea09fc8c511a6499207fc20f028605840ad80ff1aee24a207fc14302b6051407f855f1c0503fe0a1813f01fe13d406487b10f4a056c7f0855f1b3d04fe0a1815702b604fc49441459bfa36640cc89288287050c0e7855f1c09050e0ab855f1b5905061fb931928860c243178828827f36a40cc8d88827b0a744428833063d04ee5d2854316b9049e0ce81991b3d04560e58e7281db0214061407385de3acc0d78df280b706141c4808d1d45016614b805907621a7402487270d4a1fe48a84059809203b47dd8073009203b40f394bd052e526402c8087275a0acc02d41058a1a139c2a883c880e749fc357869d144a4c4a02dc10d00e50136494805d001901260248115009a016c2af871480b70b4c9f38297009a03d41a281270755013608a80490e4e04eca8c893905a64f9c86c8049171a0454a5b804d052e04eca8c83b1095e24dc76e93a70a664f9c8ee83ab00b63a3c0c181032535016e0f984a905ae1b1426e404d852e0454024813b2a320eac1ea83b1009a55cc02d8b8d27ce0b4c09e83e904463464a5b8104827b22cc1fc90d92b6504ee16993e7052e477402483450ac21c9c44e827f24a604ae20284de822b0b4c76e829723ba55cc026804927ce0a0422d85d90dca045402d856102561abc1d583b107aa058409d81f102f602148a9811f12c23a244b6896f12c6251c37092b0827701249f382d30502116c14b95730bb21b9476e91dd009a04542b0812b0d5e0eac5c690d90ade089411d829907f104ae14087270dfd045622d828109ae11bc2af8711116a4d6c299932e81cb2e8c8a3858681bb04ac4e88bb880934f9c14b957301ba016c02682d300921a941d883ab044e3b7407281e7021a15bc887932e8093013414b957300b61dc406e86a500920ec206ec2d327ce2e3414b957301ba43642ef85d5009a016c08a86ad0ee2406a08ac2d327ce2e3414b957321b2177c2ea804d044e016c8e687710d5a17d43358e07001a06cc08a4131932a265c5cf40e58ee2173c4a3896b12d225940458393189d) (ReplayFast.packedGroup 6 0x2e2423185f513f20e1435c806b16fa0d8c262854924ee34d41ea8511128a22ba035c9f90d722c9438f8adf2a6e131c23e8a592992048c099829129aa24045cd880d101e518445c8b932bae1b2c2d8834e80bf1d9c02f839100d6017c00b86b50026185c4fc837d0682101c1dd82dd11c22314400886f06c25424089937b18f6294c2c9927680d70d9402fc01700261d9c02f8adb00ea2b4c00a8a830da6185c56386b50e32242416e8343118e22fc43d806b15aa527c83c816115a24964aa783d524ee2b62035c857098a01ac2f8878e80eb131c23e92bb00063ae426f8ad7081a2a0c2de89092221017e00a801700261d9c03a83d9019e038c082896108fa048c066805f12c504163b38017002a004c03a80e3019e4a5c25d896080bf1d9c067805f002e00543b0801300ea0d241ec86b502d21e5492c405f8c46185c30e805f16f1038e35a917d06920f64ad086230c2e187450c8b5b0a462e3a067c7670026005c03a8349002a0f6436a86b50e32033c94b8057170a258c30b95a080af0d241ec8056819f005c3b3801300ea00541ec83490d6a033c5ad86172b422572067c01707b20d2435a80130ec2188c89695a112c6527c0b0885524b101d600a80751636527c94b90790976450c58a8b171632035c2ab812507e23bc478640759642185c00a86b500ea0fc406b8b15019e2c642a68125020a137c95d80e31e310416206841f163a16f429380e38a82254a067c6d508fa489495d8b1d09be16f42068a8906fa051203ad27700ea2c64a58847d11da4aec86484de80eb2c8458f851d002a13a42a692110a1601d2066cc3f1012240202bc4c5117a01ac26294f0802f1d940098b230ec22e9456e8767173e03345b6805716ba038c00a80cf170e527c25d914316f6155c0928f190276005a071cb6d16ba117c5cf8641174a185c59180e314ae27b44b583bf0276425c4a840e3973e54dc032801680af1d943b38add0ec22e940098b23019a2db494b8b87019e00542318b9f0c82015c0b3896a80af2c8c5d28b9f0c2e25ac1df80650a82015c4a8953714ad033e1a4855107b2033a066c4ab0eca1d845d2876701d203340098b2320f22e1c0b48add07b2197c1a48b9f16ba14f41468a1b01c615345bd94b10c960fc2071cb870a7a1c8c949903f1ec62e443a8818a819f4b1c4b540758b761ad430b8075163214ac4b040758c2e00544218b170a5617a202fcb5b244a2e3a016c5bb27b9004e3b28013005e00b2009c55f0026017c03a80ad8a52005203ac05f0abe00b400987670ec21d9403a80ad2bf2119c94b80ce815b14344598e6f0bee473203ac01324ee461c32f94b128f612bc49b8d3926f5017e01680130ece1d9402f918901c6450c03a806f24464c9cabe833b24ee096c0828209029602b202fd2bb0026017c8a883b280bf45542af801300aa0542017c085239900b62af802f002600b423b805f036a463c07181b51d1e463c0849277026a450c03b843b11d9038ea58914280bf1d9c3b08765002a0214074896912da25ac0ba895e805f00b423b8013005e0ccc08d402f80261d9c3b08723005e54ac34e86a5115251ec0379229217d00be016801303fa074423b8765005d00b6016801300be038c02a92070cbe5572071c01300be1d840fd80e3282a14ea071c02d00be004c93b86eb2a86181c1d986af042e141202fc7610ece00b4046924301d23cf2016c76700260a6c33092cd22aa02343b080eb0e464dec15581031242338c07491870305004e1f6855f00261d943b087670ea600541cf83a907da0fac1ea872301c6490c1cf83a907da0fac3918155247e462497c91cd00be01240164155870a47348c740e3a486038a078d143257604248c4890d00e1038e02f8071257604da02fc48d2605004e2af83ed07d61d84009805f0bd603c407185eb02ba2e240aa81d3037a057c0028e4282bf150c0cc8b5508f612ac25c80d282ab17ac0aa854316aa12ac9038b6508f602e40d28e2a82bb05942a881550a8214fc1868b6e82ab00143878f2c81c70fac527854d0aa229340718a4a81e3541c0b88535240e1a9c2dc405f87da0052009c3ed1252157c3b0949f002612ac001811f22dd000e95d800280270fb42af83eb0ea61d9c3b08723240e055495d800309be122420b8921090a0e7414b829f054203c411b8933003e017c009402d846e28747e94003800600b2017c02f125105562dc815481b303642b0415583f224a20a8c1d10029051e26180a8800f001c0a3894e81c7038c52c907b149e15044f988dd14aa295c2558a491e36571c52940e382a224d4a0880e3149105463b68a550ed6295c0a888b12b8e294c51c85bb2bae28c20a8c7ff2cd6044c3b6876b08aa10541da8a57146228e410493a4829b431409b40b38e4e47ec07588490165052e1788e4905ca393a08ec11d128d001e003894e828f02644b9409d86be25ba02ec7d112dd01360dd85748013112c004402f8a1a0b6a00ac929028e050c00a89c7009a270404e86c5005e26fc9eb89bd00ba1e644e284ad0c8a1b0202ec015138e1dbc04e402f809a270400a89c7028602740a68929028e00bc3b489cb00ba230c3c1814b137900be04e86e7098e1b140a38015138e479c491860323e21ac42d886bf138600bc206852713965044128414d8e8a2794279409d828600544e3804d1382)) (q (ReplayFast.packedGroup 6 0x1b8c151818b00ae1ba43758b770316293414581190c4a1c640098ad319b612dc00a8b530f0212c45b1418b87d6004c90d405780ea015a0c3c6bd0d762a420c0c96112ce257cacc896282ff03340a2800c818b195c3178293014203120bcc65129d246d42d691f9055505d61238649061504567b581151e4105b676881d91c6d02fe05f920c82d307641584087853649ca00fc045036a3a3c09b84f9010e040c8628887003e14cc23483a082cf1c4426b870c803b19942818f528033006400e411f8032047a0afc0190bed057600c879482b3006442a4155803217d20a8c0190d55052e00c82b4828f006411141458032287209dc0192a5504d600c881e826700645024075803201d2098c01915f904ae00c8a58825300645e54127803225b2091c01916dd046e00c8bf8823300645be410780322e82082c019154503de00c83ce81d3151c0c040e58e4a1c0438386bf08cd038e13882671e6d0366323838712fd033e00c89db143a4c4c4a9406f894e004c93391e10dd63adc06784d100de45b494440cf9d6e2afc2684051898a193c2a480510d021a3c39a40cd80320f4a060c541171502fe0938e8d035e36f2058c5410e81022e365808a815b006425880e88153006404283cf0f76003204ec15910c1015e19b8056813303f48e281188083010445b409783f602b204ac51d020d022e097841901ed018638d9061253a1e3a029c131203500663648018805b27e400a40198032477c016805302561382029c01901b1013e8f2871527c60aaa016d21300331db4009876b01360254016805300322e7c5bc838f153e0e4400a80e507ca224c092869111a50066029802d0ed6004c045809b0c7e006431886c7082a0ed4030806b0e8e234c46b880b108a1f0c04c801507ca025c04e8341009e577c4838b7b170e04948b884c518e605941b8826509fe0e040f080db0251027631f8a9b153233dc0b28a95045612ac2318a96812f025c4a0409993f2021404bc04f12d501ae27980851d110186009876b013618fc029809501160184884914907ca0052030c019082a0ed404a84cd0d8e18c4009876b013618fc02988d5107622240308a1b12d64a5c83c8b5d267a2db2030c8d5111220ec469863f009e27fc4a0929720f22a5499e8a96809f21bc40095d7296a018200cc76b070a014c01680950026026c02788d511a600648cc8801172219ac54e8b750d921bf404b8b812402119c206811300d5025e38d854b098a34d4629404f80261dac04d8053011644241f2804f00290066029802d012a004c3b5809b0e36022c468809700320ed41e5873701322a8450d8341028e321a04bc8d51112234430a871b012e16f4af2409795422dec5c384c5190d006604d83d7299a00548a1816101322dec092838124b6025c00c409991aa466404c9314812f04944b58539035206ac37e80b11b49014e009876b01361db456d863f005a2b4c56e871b01162a0c04b8ad7013a2b548e084c500a6234a04ec947010a00542ac8c2f01331034900409780261dac04d876d15b618fc0168ad315ba025431886c7099a251c5038085002a1564ac688d51076222404b8adb20f24a5c568933d159d025e4a38085002a18fc56a8cf702ca2b3c11584ab08c62b42016c097013200b456b4099812e004c3b5809b0eda2b6c56e8a83000e2b5404c958d0aa60d9400a40998b7a185435c88d5233215ec3649256812f00b404a838f0ed6004c045809b0eda025c00a83e50d921bf4b3584c724aa044c2068099221223544699199100201ae0358a9d262a2a82035c06b172215fc50d406b868201ac1be931525b20d8204cc01507ca25a45cf80e5171e2a7c50c92f507860d040544097805a013e04289f9012a1dac3b6896512d225ac9c586fd126500b604a876d000e1dac009808b013659ac263941d009e00bc4fc808526a2141c4b4896b12ce108c31f86b90059013eb35941d244a10543188721002a025c945804f0b7201040c340978eda59aca0e84c7082a133436386310ed64dfc04b804f0a51025e15e90b10dda030204ac76b00261db404b8099232610541da8631013602543be80150b4a508446988d1100221bc839809d15064e1c563409d81360edc54495d7066a018204cc0990135025e009876b01361db404b809996462b745cf83db2c7e2344839809515421df49c38014812f004c3b5809b0eda464c04b8099002a169463f409980261db48c98013012e1dac04d863f013201943be40998d9202fa04bcb1d0bca2b5a03ac0130ee101ae35b86b91539001e2f9800702e201d40f18560800f41ec26a806b000e4efc0014007800e2794a494007812e05c483d84d500d607c4ab38013000e02643b68385005e0f3c42a90008133559c042894e812f559c009808501390256042877c80f33bdc7bf81c32019001e0038075a0f60fca035c4cf26a2145c28340078cce01ac33393bf22b241ec0b895670bfa18140b081f11e2e021404c8007129225cc4aa965f13b601e2035d3bf20f605c49ea918880bf024c2b04057812e004200bc92109bd004e00b80130ec21d9402f943500d62c9456f801507b20d2438f86d50bea2a8c15786b91712015c5be84c708fa048c95d800306e2137c75c880d081a3b3c9d78b9280d71d8402f8adf00262c941a4871f002e1b54a1a87670eca03a45b78641012a) (q (ReplayFast.packedGroup 6 0x82427386cd00a248bc14886bd01f502561ea81550a1a0fc42a680a501ad022e00988ab012a03dc0a5800c81130554311853d22521ccc04d88bf13e6215c08b88aa80b300ec0438143011601641f589350112028a00dc18b252e006c0a180a380b224d402280a30c2e02e408d801502461dfc464924f1461048e02c89350fda18f40948a5e8173016452740a380b204aa00dc01b252e01d48b08059011224d200dc03b00360164009818b11f20226527854102550166009805925860fb401d92670ac2028c0b34059832200ec08382df0112481c1c2805902aa397405c812280b30e140c8803b020e0b7c044920701be0164063d1cd018e397206fcc4302c5016616f8057011200ec08381910ac20674903808701be0e7c02c40dfa61a0e1409f8c310a82057c06f8efc833b0224a5f85608323022400a41758a9e482202dc1e500b5043e009810e82d3076c0b44039828600e2034c34b00d105961f387d6827f004c1cb413380261d5a097c01326f1041e00990f0820b004c90e40b793fa0412026c1b508f501164b4804d026602dc02281070a82059409f8b2121461bba026c12f1746050c094804d016e01142a68551178d013605b81b5008a14740998013001a021c9458adb0252062c0a19267009a05947b54133826625a209fc0b7008a15340978ba302522de2099c107078e2a7a097c969016e2b6c36d83e5008a154c0838541256502de1c8801481571c6446988d1234a1dec2f1872e81531c6483893f7117d022601d95fe805b0f140164045970a011451a8015008a02241c79147025e2e7c0558adb17460f9444988d310162de44db8a9e811300ec04540458156019409780b7011202ac264819107be01140978adb011204cc09283df173e0edc44988d310162404549404595b6041c0978b9f0d6a02ac5a58349026202a4ad080450e2d04ce0978b9f01562b6c59e83b717f502de83c80ab15b6004c04580b70dd207dc114801516f22dac6678b96825f2e14a4f8b8520f24c1c85893d5252e2e12055c007170902a60838bbf1696188cad0408b8026593c3ab4061827e1c6403091a5117e02a2022c045083e137a022c4ab025e022c11a841f0d960112045c12f242e0a040999225065604bc90b8281083e1774155812f242e0a0411c8027083e022c8c184b9015504ce912812f242e0a044538133058e134c11c802b247233a4a3a413389a6041c0ba8133084d05d690b88a7242a48942d88107033a289c5148a21144605d43c9419da42e229c90a92250b62041c0ce8ab1156e2af455587930a8225020cec1070c4a04bc90b8281047200ac08386bd242a489490b85b1033a21dc468923919d2067c5fd917317ed067e083819f17ca17bc5ee419f919e446460d419d8d7a4fa204fce3d231e0d5c077407f8802162a01fd44d013e3d3c03f803f1cb9033e1da80ce833700fc02441438026050a0cbd0411ce6075c79041918bda20e40c8406f80de021a088c11124d506464ea81908327183cad340a38d861584051810d1d6e0e0cafa419193ea2fec2ab8be4831f001c0a341879e3a41540e78f6682eb15044994163819a00320a1c03b21e103ee0c386b501f501960328131812a2582054c68125550256054896f024e254c04a8963026225a4ac388d10ef60b744a04095826241e404a89688263019c3be80a9802602a44948131030a258c03188de8263004c3814095812a03ca054c013015104a6009805680f7004c4b7405780ae021a022c07b09b9007e02280f1003d00e61f8803882370fb4043c013243600e2026c92912fa26744c38175126900e6009954903261c8c02687590ac21a5401c820f00ca25844a99133208240f427884f520763c3c8fc8398809b00540098193036a481caa48759009a00e4381818480af01bc2b040538b720e7c09b403b8026158401c83ed0d461a5449284e08073004c8b086eb00a6015c8a180150026064c9198c8300720ddc374914b021a52fc12d8011007646fc51c405780721b8c017403980a6064c00980390dd21b8c37586950316015c66d875b0ac2015c108823d010e3bf480c811989ea404a043c5f925221be4a3486ad02c5015e8a19233002a320ca6890111cba075c77e40538326004c37586a50e8a531c91d808702860136026930d234500e600991610dd62934375801300720fb402987230eaa1ba40c78a1100ae18bc06a87f520b20464098845d0252046a098ce4b1f9e3f4424a8b62825304a41dc8b77048e26bc05c8e6b0b2e39d2094cbc5048e2ba208dc0130dd21bac3668011096e56a45a985b102520ba417382e118da31a40c88131048e046a0c8c6230f1a43fc56991d316ed04a66878e4b1f9e3f4468682e305da12540948bc50c4642b208cd591215256c202bc6eb0dc61ba402b811915a62ddc5bd8b790d6a22aca6a40578dd62932029c6eb149a1bac37480130dc6063c50884b103be2d4c08c8ad316ee2dec5bc824718e2260429e8b7280731bac01c819100261b8c37583851156404201cc03900261ba437186eb070a22ac0428fc5129624d412389848073064c00986e90dc61bac34a92a11a32564401c8cdb00ae1f8c455808500a500e6374825d0dd6064401c4193802652720c8c9bf149a0f8456940398dd2564495086e30dd639a401c89dd14da02e45e44087810e48cc1d9418f8dd6) (ReplayFast.packedGroup 6 0x3bf47c48d5f0b0637b2007c061007e00e41f4803503ea07b400780750ac1003e0508385001e06d400d82970e4e0e3c05c80eb1032010c068819f00fa026475740a1870a006c7a7809180ea02c40d980438122127c79e403580720fa4030801f036a00fc1c2801b052e1c9c1c780d501fa010c0788e851e4e3d3c01a80db00ea02e405880ad022e02847a381b91e9a346407180ae81e31584041801f036a0e1400d82970e4e0e3c1518075017202c407887c10f7a1e5c3e48d230142053c6128dc081fb06d41c2801b052e1c9c1518e3b1c5a383c72e814900ea34dc05c8d810162028206ac1b503d603f406a8e0f1c3a282c72b40fd9d8a3a145058f4681ab157c06a40f182de05ac29080fd1d5503560418eaf1dfa03f40b587bf0f66046444a4039802a018400f803912de031e2a9855912c2017e0038962807f00fc0f98106807f04d4030838500be079c0f8800f07d224b4030801f12820e1400d82a3007a3e247578e5d001a0d7406d8c251f621f2468c919b1f8a0b9c00882c1007e37b201ec075016202b401e40b180ea041202fc13500720fe402f8075016e064401e405f802a0e1400d801f020e017c72e81d91df90186042801507aa0e1400d801f01aa031c0ec8061016203c419940d5810a0e1400d8727102a041c0c440c79cb2383c0cc81b11c5a04d472940619df239e40cc81b11d8a04d477a401f80c2021400a872700360e1400f80ed02b6055c7568efb01aa396c06390050362405206ac8150679031e0e581d71e9604d4806401f870a006c0308085002a1c9c7c2801f038a070472d8efb102a50740d0401f80c2006c1c280c7010a0054806839f020e007a063cf85010a00540db8f4b283a0634756406180360e1480c80c70072006c4a0829700ea018407d80b707d2011a030c07b0f4224b402e92db11a6202c06a8061048659b44a340d58c9a4bb44b5406180f60174496807512d616c44a392db11a621bc35c87a10df6202c39383411202189c093896702ce25842778061146a05e409f811e818f006c4a08727022201d403d87a10cb61d2c469880b10de25ac35c865d0b62031c4a3834106de090c0b380d5126a189c4b340d582be02dc8fd8192818f250400a811100f625ac32d87a10e96234c4058961136e251a01cc72700b2035c08d818b0072004c05c80d5002a24d41c280c682230e1400d901881bb170c737402f802a17ac017854301b9041e1cf8727102a066a023c117070a006c4608085036a06cc05c82970e4e02942af80a3014206e40838d1900ba3edc6f28fc11faa403c8048f7f0066038402380ae820f02e40b1813d21b253940d3403d852e06940ae8727017200f2059c0b9016503de03a801b2c9103a60a88130817b265480d4073a61604c202dcc2b19b9015e01d80590255009601280e900b602240aa880500ae53b40c280f702963adc076815700e652f40888ce480e701cc00a80bd020e20e49a941078d46102408383f4817b02f40ac81d91cf606bc6d241599c2206bc6c140bda05637c48128eb11cc202f47824155804a015c0c2907901ee02240748057029603b40ab8025010e00541c48ced063503a607b8057004a325c0448015029603a42e288151c7903a604480e901ee2662074c089029603dc02b8025002a507408180e8825336844ac40a782d207240ee8e18804b03dc0538057002a00940ac941d0039029e0128daf011100960ac808901ee00947a980ed2062056c879402582b2022402b8015004a029c058c15701d900960ac808900ae02c46598e2f102a04a40ad8024825305640588e2f01ce015c10940b182b2022402b8015039e03b40ab815b1c3e323c40a8194814f074c0ec8ec6811304c4094805112a6015c00a812710fa172202bc08513f2254c09880892a6e24d402b894681130214093895313f225bc6a7894680af049c470861d0c462594912895c80a3001c098402faa0e006200dc09b00360f24017810e8037026c00980570112003402880a7003603da04dc155013600bc28691cd01620f240459079000e139c455911911a21dec6169297014d0116ae6804480b3199c02c417982f20112062c0c50089019e0338044806300c402240b38166011205dc667017506e6aba804483671fd402241ad93ca01120d5c66727a906a64828044834f46ac02241a5aae601120d1c2890089067e33a804480d301a4022419d8b8e01120c8cc93008905d6316804482cf53a4022416391b201120afc8350089057616a8044827f206c022412f903a0112095d15b008901d6333807482471dbc02241178cee0112082c66f008903ee32b804481af194c02240b98c5e011205bc331008902b633d8044814b12dc02240a38962011204ac03b2c160162045c6b5081502260aa88ab012a022455086b50116029c051801b896e006a051c15511560224541802f0a1a04942a6809515421ad404586d3076a131438c809b11260f9446980a309ce05d40b0927d067e042c46640a38956029a045c1552456120404d811b0a1902260aa83c7239901460aa805100b2050c4f984e71156022491a8359016d014604a808b13e60144455408b812a021c1ea81550a7a028c84b80130c460114045860123c2041446384e712220822051c08701ae00bc1f8409582aa05741dd847080a3021c0aa853d0c46025409780ad2c16)))) (q (q (ReplayFast.packedGroup 6 0x211440588d511121b6431f861711c61cb42ce86830d0a251c09284fd25d213fc22385e122c900d64b08033806600ac26391e71246539c1ca8287298500ce008802b80f6250401581271c2e22fc83086bd004a016431f801f128e444c36d865b22ba4524080806a805700cc03d802b024d00ce080801e805700ac003802f92c21b640128145052e18fc38d83b500b21c9c4a0806b12c61d1c1b984c511a623444ae91230c76148c860896512be19f4231833f25e500ae4a089610db2051401280590d7a18fc4b3800700d6258c3a3837307ba23544ae83532332148ca938964804f03cc83c811e8017001c982400980360bda003c0070012002c2649297293e135401789251c69008e0118014800f001c002801f001620149834007803e001c51a80e88047065c8d68e6903b23c3a005c0070015007e012800f00ea05fa005c01f0016008c00290791165008e017949e8017007c011800b0029007e00985608017009c00c85b9036a002c83c8561250616e403a80e5005605f400f8121252e06aa015d1bb0031002e01380090046005400580188047009c01781f88017002401381b50b7202949818561015a002c94180231c7a04dc1548131007224ca013c033004e4e7c0324027806641e40368561004e004c79e802b005e07f2015c0330026063c036802b09aa41e40f8905b0a6a1a8c09c8077035610e408b81a3023900ce8a18004805f063c0bd8050805302e414980c5016e06a4020804507ea06740074003830a000a00ec01d012a00240c28004804753746c381c3038e35f200cc03d0069002600480870ea2006200ec0090dd600ec0324019a93e15840f3810e802f401480081db1de9004600e80248013035c0994005806e00140018015003200240e781d30186055c7144005800a002600188f5002a00640048003002207342af90408023157c79040098012000c00a855f022900260018017102a0dec6bb80030abe00640018017102a039c10980ff010200cc01185b506f6054c0868141002a40640088ebf1e42061c020826f01c244ec00485fb1f6a411403f904a8047000c2af904e8033000c2af8f6b0006043475b89e7000a00dc0b68014800b00dc001837b002e205400c8005017e00a200cc00301ce3b8c1bd8023002e20540378507094602fc12240058006039c7718015005e006400240378abe000a00cc01500321a34060402f8d3e541c06c40298026015c0378130802f42d400b87270e4a005436b8003002a00a40ea81d3039e32440118c5c8053000c00a8cb703b60774642802318a1005e39387250e4600544b1896f00c6154c6614003802a000c393872307ea3352001c561002a005c02681130b72000c052807502024c7a00ec00f02fd005e00e80172576141c25183f2803b005400b92bb008e005400b92bb0ac2025c02091fb0a6e004c8b788150c760074017811e803b004c01b811e802f009400e8171002e007440a85b323f613a400a856122a200a4021803f07aa01040cf861300ea1b9c03d85050c7e1a6c04e95c90b6219a444b9061226e1d348a68553030100a68fd8501182a128c09d8029011e481c18983170a2e067c95c870500e9011e0668046803b009440a803f00aa00741d880410bf247ec01280cd001e437c3fb84df080a533a00ec025007e015400a810b0736007402d83090092051202dc0eb01a6050c1fc4055a602025a00bc8150b66005404b916f008217e42ff8017023d011e0a2801c808743341d9803f8536015201ec0a702d238840e38eda8073048c007403580b606fa00fc09f01de03744a0400f807200d4042811b003e017400783850036404407b80ac807300d408d800f010a006c1c2801f00ba404407b80b1008d007e01c801f006a046c042800f118206d41c2801b0e4e0a8c16f826d025e01d472e841d1bda00f401f92d5108e0cbc9aa403f810a06d44bb84e90ac2083c0908eaf01263f0c77e403d8036003c01c812f00ea0e1401a8085036a0b7c1518e5d083a37b414b9313076658dc16282d10d3a1e2c218831904f6393405e4039801e0a5c01a803903de0ecca0e9150807302d401a811b010a003c1c2801b007207ec0b9803f125a017407b9011007a01ec1d187a12aa602c446a804703661fc419295db057e0dd412182f4807f00d408d800f0ac201d405b80fb008d00e600f80350236021400788c1052e079498983b30d4a00e402e80cb22a625da01cc01f006a046c042800f118203dc05c8069264625da01ac00f070a006c00f82970072010c01f801b070a005401a81db0abe3bf2021c297003e006c1c2800f00720054011804303aa0724793808d22860424003818280870a5c00f801b070a003c01c803f81ee02ca01cc015007200fc02194eb1ca9010e0ee81c91c7500fe0498693251100e609681dd03b6387201ac07903921ce2007c3850036003ca0e8035002a00e41bd8107036d00e601a8015001e50741c2801b003e463c402815b01da031c03d91b0806b003ca0e83d5070a006c00f8297071e06d404283e9125a00d401c81e702b6048407c834d07620ed401f808513f228d403d87a12aa623444a3812712d6258c3bd834101164bf428f80aa807f3d3c72e8efd010605ac3df87b3202613d40644039806a003ca0e81ff007a158201ac3e9001e0e1400d82a303e607b4048941d1e9e) (ReplayFast.packedGroup 4 0x7a015c0530031009e06e80ee8023450c980400da3b607240ed81288003049c000802b0022001c34c8131001a00b401986630e922344891802f221625844ae84c502ea1174013853080670034033402d8056003449a80a5005e25840008015002205944689123239e2572000c00d0002019c0158131001e24ca000c947001a019c4b5802f036a00ac4b084c50d6a0a8c4a0802d019a0004054402f800e258a015c05f002200ac2a7895f001a028a015c011011200340d6800f0e8a03341c2814501364012013c16100090046006801d12dd0036019813100b225bc0068033026200444a3896107aa0fa449a92b52aa623443bd812712821af41a08e17076a0f5c4b183dd005e259a008c127001a00cc098805912c225bc31f86d9128200448a4817b11a2033c1934011806604c44a086bd12c201644b786d90c7e00344b18e890f0a1e444ae83b5019e009c0bb804a801b049c019813100b225bc01a80150ab24dc4468877b001a00ac01383b5002100ae00a80330056042c4a3865b2b71009e0198131005649fc91b80ba801b00d400a855926e223443bd8011076a0032008ce171281003600a803507aa00dc015800d0e56251c013855926e2234c40588d52332185c4a0801101be0d0426992e912ca0ddc02740378ab24dc4468877b11a6)) (q (ReplayFast.packedGroup 3 0x1495d8015073e001c0a6400d8006019c012800f070a006c06681450a59000e0018005810a0012001c01f0abe007c009800d028e000c00880072189004600f8013001a051c00181030016007c009800d028e0054008914300550046008801f002600340a3801522860fd467680730b31004600f8013001a051c9418003020600548a180070306023400c400d8006507400f8d5d00e9000e00f855f003e004c0108015005a001c001802f004e26640389283074a003414a8010804f0084003802d192e005440a8e63004e04d400c402f80ea007a016c0050043008400f878700e9007e042856101ea42ec492937b23ca) (q (ReplayFast.packedGroup 2 0x94007839f00060bcc0a2817f02460022005c00b000a024c00180a307120034011400b810a001404980250006005401c81230015003e001810d00624a42006c5cb0009001e00380030039002e06683850036051400b4007810a00540038005001a4aec081801900160012003c005001a040c00583f5001a) (ReplayFast.packedGroup 1 0x1000e002401280050016079c001801d07f21c9c01c802880130014402800b03ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31096 : (runProg 6 (evenMask 217) (s31096,get4 s31096 0) p31096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h91 h96 h104 h106 h108 h110 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31096 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7688,(R u1 Z4 1)⟩,⟨(R Z757 u111 111),(R Z5079 u90 90),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1689 65),Z5816,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),(R Z6879 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3793,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),Z5312,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u40 40),Z6162,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2916 57),Z7053,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4372 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1158,(R Z5482 u91 91),Z1158,Z1158⟩,⟨Z2230,Z6410,Z2230,Z2230⟩,⟨Z3085,Z7250,Z3085,Z3085⟩⟩,⟨⟨(R Z646 u78 78),(R Z4868 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2598,Z6720,Z2598,Z2598⟩,⟨Z3339,(R Z7439 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7747 u64 64),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5144,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5903,Z1761,Z1761⟩,⟨(R u53 Z2760 53),Z6908,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z250,Z3833,Z250,Z250⟩,⟨(R u117 Z1069 117),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2009 104),(R Z6232 u64 64),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z2936 121),Z7108,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4636,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1180,(R (R Z5517 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2299,(R Z6478 u110 110),Z2299,Z2299⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7291 u64 64) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z663,(R Z4898 u78 78),Z663,Z663⟩,⟨Z1478,(R (R Z5648 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2646,Z6749,Z2646,Z2646⟩,⟨Z3388,(R (R Z7480 u108 108) u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R (R Z7795 u64 64) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z916 u90 90),Z5224,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1817,(R Z6010 u108 108),Z1817,Z1817⟩,⟨(R u53 Z2809 53),(R Z6941 u108 108),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨Z1114,(R Z5412 u90 90),Z1114,Z1114⟩,⟨(R u104 Z2079 104),(R Z6282 u111 111),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2973 121),Z7173,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1239 57),Z5558,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2358,Z6541,Z2358,Z2358⟩,⟨(R Z3208 u110 110),(R Z7340 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z711,(R (R Z4983 u32 32) u96 96),Z711,Z711⟩,⟨Z1510,Z5717,Z1510,Z1510⟩,⟨Z2690,Z6782,Z2690,Z2690⟩,⟨Z3446,Z7579,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z973 4),Z5263,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z6082 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),(R Z6997 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4028 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1130,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1130,Z1130⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6340 u111 111),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u57 Z3015 57),(R Z7199 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,(R (R (R Z4829 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1311,(R (R Z5597 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),Z6646,(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112)⟩,⟨(R u112 Z3293 112),(R (R Z7388 u108 108) u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z731,Z5028,Z731,Z731⟩,⟨Z1570,Z5746,Z1570,Z1570⟩,⟨(R u53 Z2721 53),(R Z6828 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3505,Z7644,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z7700 u108 108),(R u1 Z8 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z5100 u91 91),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u65 Z1700 65),Z5831,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),Z6884,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1018,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1018,Z1018⟩,⟨(R u104 Z1962 104),Z6182,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2921 57),(R Z7064 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4458 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1163,(R Z5497 u91 91),Z1163,Z1163⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6434 u110 110),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3093,(R Z7256 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R Z650 u78 78),(R Z4873 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5630 u32 32) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2602,Z6731,Z2602,Z2602⟩,⟨Z3353,(R Z7443 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7753 u64 64),(R u65 Z30 65)⟩,⟨Z873,Z5183,Z873,Z873⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R u117 Z2780 117),(R Z6916 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z264,Z3840,Z264,Z264⟩,⟨Z1090,(R Z5365 u90 90),Z1090,Z1090⟩,⟨(R Z2029 u111 111),Z6242,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2941 121),(R Z7123 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z515,(R (R (R Z4738 u32 32) u78 78) u96 96),Z515,Z515⟩,⟨(R Z1203 u32 32),Z5523,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2316,Z6494,Z2316,Z2316⟩,⟨Z3158,Z7297,Z3158,Z3158⟩⟩,⟨⟨Z667,(R (R Z4924 u32 32) u96 96),Z667,Z667⟩,⟨Z1487,(R (R Z5652 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2660,(R Z6760 u110 110),Z2660,Z2660⟩,⟨Z3417,(R Z7486 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3722,(R (R Z7829 u64 64) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z938,(R (R Z5235 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R Z6968 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z323,Z3878,Z323,Z323⟩,⟨Z1118,(R Z5422 u91 91),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6294,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7179,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4801 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1248 57),Z5576,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2412,(R Z6554 u110 110),Z2412,Z2412⟩,⟨(R Z3233 u64 64),(R Z7349 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z715,(R (R Z4988 u32 32) u96 96),Z715,Z715⟩,⟨Z1520,Z5722,Z1520,Z1520⟩,⟨Z2700,(R Z6789 u110 110),Z2700,Z2700⟩,⟨Z3470,(R Z7596 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z982 4),Z5277,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z6097 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7008 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4072 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1136,(R Z5455 u91 91),Z1136,Z1136⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7223 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z615,(R (R (R Z4834 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨Z1347,(R (R Z5603 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6678 u108 108) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3301,(R Z7395 u111 111),Z3301,Z3301⟩⟩,⟨⟨Z736,Z5042,Z736,Z736⟩,⟨Z1593,Z5751,Z1593,Z1593⟩,⟨(R u53 Z2725 53),(R Z6836 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3530,(R Z7649 u111 111),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R Z7704 u64 64),(R u1 Z16 1)⟩,⟨(R u112 Z793 112),(R (R Z5118 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1734 u42 42),Z5837,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2752 117),Z6891,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),(R Z5334 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z6200,Z1977,Z1977⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4467 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1169,(R Z5506 u91 91),Z1169,Z1169⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6448 u64 64),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3101 u108 108),(R Z7268 u110 110),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z655,(R Z4880 u78 78),Z655,Z655⟩,⟨Z1469,(R (R Z5640 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2609,Z6737,Z2609,Z2609⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R (R Z7763 u110 110) u111 111),(R u65 Z34 65)⟩,⟨Z888,(R (R (R Z5195 u32 32) u90 90) u96 96),Z888,Z888⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨(R u117 Z2784 117),Z6923,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3859,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1101,(R Z5386 u90 90),Z1101,Z1101⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6254,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u121 Z2945 121),(R Z7133 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z526,(R Z4750 u78 78),Z526,Z526⟩,⟨Z1212,Z5538,Z1212,Z1212⟩,⟨Z2321,(R Z6517 u110 110),Z2321,Z2321⟩,⟨(R Z3181 u64 64),Z7305,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4966 u32 32) u96 96),Z671,Z671⟩,⟨Z1498,Z5672,Z1498,Z1498⟩,⟨Z2666,Z6767,Z2666,Z2666⟩,⟨Z3424,(R Z7521 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R (R Z7848 u64 64) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,(R (R Z5241 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1848 68),Z6040,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),(R Z6981 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨Z1122,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1122,Z1122⟩,⟨(R u121 Z2123 121),Z6309,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z7187 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4810 u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1290,(R (R Z5587 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2416,(R Z6565 u64 64),Z2416,Z2416⟩,⟨Z3244,(R Z7358 u110 110),Z3244,Z3244⟩⟩,⟨⟨Z719,Z5001,Z719,Z719⟩,⟨(R (R Z1550 u78 78) u96 96),Z5727,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2709,Z6794,Z2709,Z2709⟩,⟨Z3486,(R (R Z7631 u64 64) u111 111),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),Z5290,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z6106,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u104 Z2895 104),(R (R Z7033 u64 64) u110 110),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4220,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1146,(R Z5462 u91 91),Z1146,Z1146⟩,⟨Z2194,Z6362,Z2194,Z2194⟩,⟨Z3052,(R Z7235 u111 111),Z3052,Z3052⟩⟩,⟨⟨Z623,(R Z4846 u78 78),Z623,Z623⟩,⟨Z1364,(R (R Z5607 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6692 u110 110) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3312 u96 96),(R Z7419 u110 110),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z743,Z5050,Z743,Z743⟩,⟨(R (R Z1600 u91 91) u96 96),Z5793,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R Z6844 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3540,(R Z7659 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7731 u64 64) u111 111),(R u65 Z21 65)⟩,⟨Z833,(R (R Z5123 u32 32) u96 96),Z833,Z833⟩,⟨Z1744,Z5864,Z1744,Z1744⟩,⟨(R u53 Z2756 53),Z6902,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3827,Z228,Z228⟩,⟨(R u117 Z1062 117),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u40 40),(R Z6220 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2932 121),(R Z7077 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4496,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1176,(R (R Z5512 u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z2267 u48 48),Z6455,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7287 u110 110) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z659,(R Z4891 u78 78),Z659,Z659⟩,⟨Z1473,(R (R Z5644 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2634,(R Z6743 u108 108),Z2634,Z2634⟩,⟨Z3382,(R Z7460 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R Z7768 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z911 u90 90),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1813,Z5986,Z1813,Z1813⟩,⟨(R u117 Z2788 117),Z6934,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z301,Z3864,Z301,Z301⟩,⟨Z1107,(R Z5394 u90 90),Z1107,Z1107⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6266,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2950 57),(R Z7154 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4779 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1232 u96 96),Z5551,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2346 u110 110),(R Z6530 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3199,Z7323,Z3199,Z3199⟩⟩,⟨⟨Z707,Z4977,Z707,Z707⟩,⟨Z1506,Z5686,Z1506,Z1506⟩,⟨Z2670,(R Z6776 u111 111),Z2670,Z2670⟩,⟨Z3430,Z7568,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3735,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z967 u91 91),(R (R Z5245 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z6061,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R Z6988 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1126,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1126,Z1126⟩,⟨(R u106 Z2171 106),(R Z6330 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3011 57),Z7192,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4822 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1301,(R (R Z5593 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2420,(R Z6592 u111 111),Z2420,Z2420⟩,⟨(R Z3260 u111 111),(R Z7367 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z723,Z5021,Z723,Z723⟩,⟨Z1565,Z5731,Z1565,Z1565⟩,⟨Z2715,Z6818,Z2715,Z2715⟩,⟨Z3495,(R Z7640 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3787,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),Z5300,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6129,Z1924,Z1924⟩,⟨(R u104 Z2904 104),Z7042,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z387,(R Z4284 u90 90),Z387,Z387⟩,⟨Z1154,(R Z5477 u91 91),Z1154,Z1154⟩,⟨Z2204,Z6394,Z2204,Z2204⟩,⟨(R Z3074 u64 64),(R Z7244 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z640,(R Z4853 u78 78),Z640,Z640⟩,⟨Z1396,(R (R Z5621 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2579,(R Z6710 u64 64),Z2579,Z2579⟩,⟨Z3325,(R Z7431 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R Z753 u111 111),Z5055,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5809,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2737 117),(R Z6852 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3548,(R (R Z7682 u110 110) u111 111),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7693 u110 110),(R u1 Z5 1)⟩,⟨Z758,(R Z5080 u90 90),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5824,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3794,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,Z6170,Z1949,Z1949⟩,⟨(R u57 Z2917 57),Z7056,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1160,(R Z5483 u91 91),Z1160,Z1160⟩,⟨Z2235,Z6414,Z2235,Z2235⟩,⟨Z3087,(R Z7252 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z647 u78 78),(R Z4870 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2599,Z6721,Z2599,Z2599⟩,⟨Z3341,(R Z7440 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7749 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5161,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5914,Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R Z6912 u108 108),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z251,Z3835,Z251,Z251⟩,⟨Z1076,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1076,Z1076⟩,⟨(R u104 Z2010 104),Z6234,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2937 121),(R Z7114 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,Z4681,Z493,Z493⟩,⟨Z1181,(R (R Z5518 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2302,Z6486,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z664,(R Z4900 u78 78),Z664,Z664⟩,⟨Z1479,(R (R Z5649 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2647,Z6751,Z2647,Z2647⟩,⟨Z3412,(R (R Z7483 u110 110) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3686,(R Z7796 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,Z5226,Z917,Z917⟩,⟨Z1818,(R Z6014 u110 110),Z1818,Z1818⟩,⟨(R u53 Z2810 53),(R Z6942 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z307,Z3875,Z307,Z307⟩,⟨Z1115,(R Z5413 u90 90),Z1115,Z1115⟩,⟨Z2083,(R Z6284 u111 111),Z2083,Z2083⟩,⟨(R u121 Z2974 121),Z7175,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4793 u78 78) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2368,Z6542,Z2368,Z2368⟩,⟨(R Z3209 u110 110),(R Z7342 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z712,(R (R Z4985 u32 32) u96 96),Z712,Z712⟩,⟨Z1517,Z5719,Z1517,Z1517⟩,⟨Z2693,Z6783,Z2693,Z2693⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3749,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z976 4),Z5265,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z6086 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2848 117),(R Z6998 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4031 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1132,(R Z5443 u91 91),Z1132,Z1132⟩,⟨(R (R u106 Z2186 106) u108 108),Z6342,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u121 Z3026 121),Z7200,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z602,(R (R (R Z4830 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1313,(R (R Z5599 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2507,(R Z6650 u64 64),Z2507,Z2507⟩,⟨Z3295,(R (R Z7392 u110 110) u111 111),Z3295,Z3295⟩⟩,⟨⟨Z732,Z5032,Z732,Z732⟩,⟨Z1571,Z5748,Z1571,Z1571⟩,⟨(R u53 Z2722 53),Z6829,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3506,Z7645,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7701 u110 110),(R u1 Z11 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z5102 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u65 Z1703 65),Z5834,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2748 117),Z6885,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1027 53),(R Z5328 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1963 104),Z6193,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2922 57),(R Z7065 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4464 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1164,(R Z5501 u91 91),Z1164,Z1164⟩,⟨(R Z2239 u108 108),Z6442,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3096,(R Z7261 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z651,(R Z4874 u78 78),Z651,Z651⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5631 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2605,Z6732,Z2605,Z2605⟩,⟨Z3355,Z7444,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7759 u108 108) u110 110),(R u65 Z31 65)⟩,⟨Z882,Z5188,Z882,Z882⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨(R u117 Z2781 117),Z6917,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3841,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1093,(R Z5369 u90 90),Z1093,Z1093⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6246,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u121 Z2942 121),(R Z7124 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,(R Z4740 u78 78),Z517,Z517⟩,⟨(R Z1207 u32 32),Z5531,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2318,Z6496,Z2318,Z2318⟩,⟨Z3177,Z7298,Z3177,Z3177⟩⟩,⟨⟨Z668,(R (R (R Z4939 u32 32) u90 90) u96 96),Z668,Z668⟩,⟨Z1495,Z5658,Z1495,Z1495⟩,⟨Z2661,(R Z6761 u111 111),Z2661,Z2661⟩,⟨Z3418,(R (R Z7487 u64 64) u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R (R Z7831 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R (R Z5236 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z6026 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),(R Z6970 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z327,Z3879,Z327,Z327⟩,⟨Z1119,(R Z5427 u91 91),Z1119,Z1119⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6298,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7184 u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4804 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1279 121),Z5583,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,(R Z6557 u111 111),Z2413,Z2413⟩,⟨(R Z3234 u64 64),(R Z7350 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z716,(R (R Z4989 u32 32) u96 96),Z716,Z716⟩,⟨Z1535,Z5723,Z1535,Z1535⟩,⟨Z2701,(R Z6790 u111 111),Z2701,Z2701⟩,⟨Z3471,(R Z7602 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z984 4),Z5281,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z6098 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z7021 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4076,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1137,(R Z5456 u91 91),Z1137,Z1137⟩,⟨Z2190,Z6357,Z2190,Z2190⟩,⟨(R u121 Z3037 121),(R Z7226 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z620,(R (R (R Z4835 u32 32) u78 78) u96 96),Z620,Z620⟩,⟨Z1349,(R (R Z5604 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6682 u108 108),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u112 Z3302 112),(R (R Z7396 u64 64) u111 111),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z737,Z5044,Z737,Z737⟩,⟨Z1594,Z5752,Z1594,Z1594⟩,⟨(R u53 Z2726 53),Z6837,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3531,Z7650,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R (R Z7726 u64 64) u108 108),(R u1 Z17 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z5119 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1736 u42 42),Z5856,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2753,(R Z6897 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3809,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),(R Z5336 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1990,Z6206,Z1990,Z1990⟩,⟨(R u57 Z2929 57),Z7072,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,(R (R Z4468 u32 32) u96 96),Z440,Z440⟩,⟨Z1172,(R Z5508 u91 91),Z1172,Z1172⟩,⟨(R (R Z2264 u42 42) u48 48),Z6449,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3102 u108 108),(R Z7275 u111 111),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z656,(R Z4882 u78 78),Z656,Z656⟩,⟨Z1470,(R (R Z5641 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2611,Z6738,Z2611,Z2611⟩,⟨Z3373,(R Z7452 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R Z7764 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z891,(R Z5196 u90 90),Z891,Z891⟩,⟨Z1802,Z5981,Z1802,Z1802⟩,⟨(R u117 Z2785 117),(R Z6928 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3860,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1103,(R Z5391 u90 90),Z1103,Z1103⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6256,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z2946,(R Z7134 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z532,(R (R (R Z4755 u32 32) u78 78) u96 96),Z532,Z532⟩,⟨Z1215,Z5539,Z1215,Z1215⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6518 u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3182 u64 64),(R Z7306 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z672,Z4968,Z672,Z672⟩,⟨Z1499,Z5677,Z1499,Z1499⟩,⟨Z2667,Z6768,Z2667,Z2667⟩,⟨Z3425,(R Z7530 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3730,(R (R Z7849 u110 110) u111 111),(R u4 Z144 4)⟩,⟨Z956,(R (R Z5242 u32 32) u96 96),Z956,Z956⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6042,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2834 117),Z6982,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,⟨Z1123,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2125 121),Z6310,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z7189,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1293,(R (R Z5589 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2417,(R Z6568 u64 64),Z2417,Z2417⟩,⟨Z3246,(R Z7359 u111 111),Z3246,Z3246⟩⟩,⟨⟨Z720,Z5007,Z720,Z720⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5728,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2710,(R Z6802 u110 110),Z2710,Z2710⟩,⟨Z3488,Z7633,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3782,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),Z5291,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6110,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u104 Z2897 104),(R (R Z7035 u64 64) u111 111),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u68 Z377 68),Z4224,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1148,(R Z5463 u91 91),Z1148,Z1148⟩,⟨Z2195,Z6366,Z2195,Z2195⟩,⟨Z3068,(R Z7237 u64 64),Z3068,Z3068⟩⟩,⟨⟨Z637,(R Z4848 u78 78),Z637,Z637⟩,⟨Z1365,(R (R Z5617 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,Z7423,Z3317,Z3317⟩⟩,⟨⟨Z745,Z5052,Z745,Z745⟩,⟨(R (R Z1601 u91 91) u96 96),Z5794,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R Z6845 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3543,(R Z7666 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7732 u64 64),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5124 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),Z5865,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2757 53),Z6905,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z243,Z3828,Z243,Z243⟩,⟨(R u117 Z1064 117),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,(R Z6221 u111 111),Z2003,Z2003⟩,⟨(R u121 Z2933 121),(R Z7078 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4520,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1177,(R (R Z5513 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R Z2268 u42 42) u48 48),Z6456,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7288 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z660,(R Z4892 u78 78),Z660,Z660⟩,⟨Z1474,(R (R Z5645 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2635,(R Z6744 u110 110),Z2635,Z2635⟩,⟨Z3384,(R Z7464 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R Z7781 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,(R Z5214 u91 91),Z913,Z913⟩,⟨Z1814,Z5989,Z1814,Z1814⟩,⟨(R u117 Z2789 117),Z6935,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z302,Z3866,Z302,Z302⟩,⟨Z1108,(R Z5405 u90 90),Z1108,Z1108⟩,⟨(R u104 Z2072 104),(R Z6274 u108 108),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2951 57),(R (R Z7167 u110 110) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4780 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1233 u96 96),Z5553,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2347 u111 111),Z6533,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3205 u110 110),(R Z7328 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z708,(R (R Z4979 u32 32) u96 96),Z708,Z708⟩,⟨Z1507,Z5696,Z1507,Z1507⟩,⟨Z2671,Z6777,Z2671,Z2671⟩,⟨Z3441,(R Z7575 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z968 u91 91),(R (R Z5246 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6062,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2844 117),(R Z6989 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1127,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1127,Z1127⟩,⟨(R u106 Z2182 106),(R Z6334 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3012 57),Z7193,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4824 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1302,(R (R Z5594 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2421,(R Z6634 u108 108),Z2421,Z2421⟩,⟨(R Z3261 u111 111),(R Z7369 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z724,Z5025,Z724,Z724⟩,⟨Z1566,Z5742,Z1566,Z1566⟩,⟨Z2716,Z6819,Z2716,Z2716⟩,⟨Z3498,Z7641,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3789,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),Z5303,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨(R u104 Z2905 104),Z7043,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4324 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1155,(R Z5478 u91 91),Z1155,Z1155⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R Z3075 u64 64),(R Z7245 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z641,(R Z4854 u78 78),Z641,Z641⟩,⟨Z1397,(R (R Z5622 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2581,Z6713,Z2581,Z2581⟩,⟨Z3331,(R Z7433 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z754 u111 111),Z5056,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1663 1),Z5813,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),(R Z6865 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3550,(R (R Z7684 u64 64) u110 110),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R Z7694 u111 111),(R u1 Z6 1)⟩,⟨(R Z779 u32 32),(R Z5084 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1694 65),Z5825,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2744 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3795,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R (R Z5318 u90 90) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z1951 104),Z6172,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2918 57),Z7057,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4436 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1161,(R Z5484 u91 91),Z1161,Z1161⟩,⟨(R (R Z2236 u108 108) u111 111),Z6422,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3089,(R Z7253 u110 110),Z3089,Z3089⟩⟩,⟨⟨(R Z648 u78 78),(R Z4871 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5628 u32 32) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2600,(R Z6727 u110 110),Z2600,Z2600⟩,⟨Z3351,(R Z7441 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7750 u110 110),(R u65 Z28 65)⟩,⟨Z859,Z5167,Z859,Z859⟩,⟨Z1782,Z5954,Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R Z6913 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z253,Z3837,Z253,Z253⟩,⟨Z1081,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1081,Z1081⟩,⟨(R u104 Z2013 104),Z6236,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2938 121),(R Z7117 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z512,Z4697,Z512,Z512⟩,⟨Z1182,(R (R Z5519 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2304,(R Z6492 u64 64),Z2304,Z2304⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7295,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z665,(R Z4901 u78 78),Z665,Z665⟩,⟨Z1481,(R (R Z5650 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2648,Z6754,Z2648,Z2648⟩,⟨Z3413,(R Z7484 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,(R (R Z7816 u64 64) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z930,Z5231,Z930,Z930⟩,⟨(R u4 Z1822 4),(R Z6016 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R Z6943 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,Z3876,Z321,Z321⟩,⟨Z1116,(R Z5414 u90 90),Z1116,Z1116⟩,⟨(R u57 Z2095 57),Z6286,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7177,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4797 u78 78) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1244 57),Z5564,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6549 u108 108),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3211,Z7343,Z3211,Z3211⟩⟩,⟨⟨Z713,(R (R Z4986 u32 32) u96 96),Z713,Z713⟩,⟨Z1518,Z5720,Z1518,Z1518⟩,⟨Z2694,Z6784,Z2694,Z2694⟩,⟨Z3467,(R Z7587 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),Z5266,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z6092 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2857,(R Z7000 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1134,(R Z5445 u91 91),Z1134,Z1134⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6346 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z3027 121),(R Z7201 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z603,(R (R (R Z4832 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1343,(R (R Z5600 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6652 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u112 Z3296 112),(R Z7393 u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z733,Z5034,Z733,Z733⟩,⟨Z1572,Z5749,Z1572,Z1572⟩,⟨(R u53 Z2723 53),Z6830,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3527,(R Z7647 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7702 u111 111),(R u1 Z12 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z5115 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨(R u117 Z2750 117),Z6886,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),(R Z5331 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z1966 104),Z6194,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2926 57),(R Z7067 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4465 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1165,(R Z5504 u91 91),Z1165,Z1165⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6445 u64 64),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3099 u108 108),(R Z7262 u111 111),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z653,(R Z4875 u78 78),Z653,Z653⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2607,Z6733,Z2607,Z2607⟩,⟨Z3357,(R Z7449 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7760 u108 108) u111 111),(R u65 Z32 65)⟩,⟨Z885,Z5190,Z885,Z885⟩,⟨Z1790,Z5970,Z1790,Z1790⟩,⟨(R u117 Z2782 117),Z6921,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3854,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1098,(R Z5370 u90 90),Z1098,Z1098⟩,⟨(R u104 Z2059 104),Z6250,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2943 121),(R Z7125 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z520,(R Z4742 u78 78),Z520,Z520⟩,⟨(R Z1208 u32 32),Z5533,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2319,Z6498,Z2319,Z2319⟩,⟨(R Z3179 u64 64),(R Z7303 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z669,(R (R (R Z4953 u32 32) u91 91) u96 96),Z669,Z669⟩,⟨Z1496,Z5660,Z1496,Z1496⟩,⟨Z2662,(R Z6763 u64 64),Z2662,Z2662⟩,⟨Z3420,Z7502,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R (R (R Z7843 u108 108) u110 110) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z941,(R (R Z5238 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1834 4),Z6034,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),Z6972,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨Z1120,(R Z5429 u91 91),Z1120,Z1120⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6302,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2999,(R Z7185 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4807 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1280 121),Z5584,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2414,Z6561,Z2414,Z2414⟩,⟨(R Z3235 u64 64),Z7351,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z717,(R (R Z4990 u32 32) u96 96),Z717,Z717⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5724,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2703,Z6791,Z2703,Z2703⟩,⟨Z3472,(R Z7604 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),Z5282,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z6099 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7028 u108 108) u111 111),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4080,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1139,(R Z5460 u91 91),Z1139,Z1139⟩,⟨Z2191,Z6358,Z2191,Z2191⟩,⟨(R u121 Z3039 121),Z7228,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z621,(R (R (R Z4836 u32 32) u78 78) u96 96),Z621,Z621⟩,⟨Z1358,(R (R Z5605 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6688 u64 64) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3304 112),(R Z7407 u110 110),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z739,Z5048,Z739,Z739⟩,⟨Z1595,Z5790,Z1595,Z1595⟩,⟨(R u53 Z2728 53),(R Z6838 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3536,(R Z7651 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7727 u110 110) u111 111),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5121 u32 32) u96 96),Z811,Z811⟩,⟨(R Z1738 u42 42),Z5859,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2754 53),(R Z6898 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3823,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,(R Z6214 u108 108),Z1995,Z1995⟩,⟨(R u121 Z2930 121),Z7073,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z446,Z4472,Z446,Z446⟩,⟨Z1174,(R (R Z5509 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R Z2265 u42 42) u48 48),Z6453,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3103 u108 108),(R (R Z7283 u108 108) u110 110),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z657,(R Z4889 u78 78),Z657,Z657⟩,⟨Z1471,(R (R Z5642 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2613,Z6739,Z2613,Z2613⟩,⟨Z3375,(R Z7457 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R (R Z7765 u64 64) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z897,(R Z5200 u90 90),Z897,Z897⟩,⟨Z1803,Z5982,Z1803,Z1803⟩,⟨(R u117 Z2786 117),(R Z6929 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1104,(R Z5392 u90 90),Z1104,Z1104⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6258,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2947 57),(R Z7136 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1229 u96 96),Z5540,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6521 u111 111),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3183,(R Z7316 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z705,Z4971,Z705,Z705⟩,⟨Z1500,Z5683,Z1500,Z1500⟩,⟨Z2668,Z6769,Z2668,Z2668⟩,⟨Z3427,(R (R Z7565 u64 64) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3732,(R (R (R Z7850 u64 64) u110 110) u111 111),(R u4 Z148 4)⟩,⟨(R Z964 u91 91),(R (R Z5243 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),Z6046,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2835 117),Z6983,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨Z1124,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z6316,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),Z7190,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4814 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1299,(R (R Z5590 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2418,(R Z6588 u110 110),Z2418,Z2418⟩,⟨Z3255,(R Z7361 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z721,Z5008,Z721,Z721⟩,⟨Z1553,Z5729,Z1553,Z1553⟩,⟨Z2713,Z6809,Z2713,Z2713⟩,⟨Z3489,Z7634,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),Z5298,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u104 Z2899 104),(R Z7036 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4252,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1150,(R Z5473 u91 91),Z1150,Z1150⟩,⟨Z2196,Z6374,Z2196,Z2196⟩,⟨Z3072,Z7238,Z3072,Z3072⟩⟩,⟨⟨Z638,(R Z4850 u78 78),Z638,Z638⟩,⟨Z1367,(R (R Z5619 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2560,(R (R Z6698 u64 64) u110 110),Z2560,Z2560⟩,⟨Z3319,Z7424,Z3319,Z3319⟩⟩,⟨⟨Z748,Z5053,Z748,Z748⟩,⟨(R (R Z1602 u91 91) u96 96),Z5795,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2735 53),Z6846,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3545,(R Z7672 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7738 u111 111),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z5125 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1749 106),Z5866,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2758 53),Z6906,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z248,Z3829,Z248,Z248⟩,⟨(R u117 Z1065 117),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2004 104),(R Z6222 u111 111),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 Z2934 121),(R Z7079 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4620,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1178,(R (R Z5515 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2295,Z6466,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7289 u64 64) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z661,(R Z4894 u78 78),Z661,Z661⟩,⟨Z1475,(R (R Z5646 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2639,(R Z6745 u111 111),Z2639,Z2639⟩,⟨Z3385,(R Z7470 u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R (R Z7790 u64 64) u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z914 u90 90),(R Z5220 u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1815,Z5994,Z1815,Z1815⟩,⟨(R u53 Z2807 53),Z6936,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z303,Z3868,Z303,Z303⟩,⟨Z1110,(R Z5408 u90 90),Z1110,Z1110⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6278 u110 110),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z2953 57),(R (R Z7169 u64 64) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1234 u96 96),Z5555,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2356,Z6534,Z2356,Z2356⟩,⟨Z3206,Z7333,Z3206,Z3206⟩⟩,⟨⟨Z709,(R (R Z4980 u32 32) u96 96),Z709,Z709⟩,⟨Z1508,Z5701,Z1508,Z1508⟩,⟨Z2677,(R Z6778 u64 64),Z2677,Z2677⟩,⟨Z3443,Z7576,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z969 u91 91),Z5254,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u117 Z2845 117),(R Z6991 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4016 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1128,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1128,Z1128⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6336 u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u57 Z3013 57),(R Z7197 u108 108),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1305,(R (R Z5595 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2426 u48 48),(R Z6638 u110 110),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨(R Z3263 u111 111),(R Z7373 u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z725,Z5026,Z725,Z725⟩,⟨Z1568,Z5743,Z1568,Z1568⟩,⟨Z2717,(R Z6825 u110 110),Z2717,Z2717⟩,⟨Z3501,(R Z7642 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3791,Z175,Z175⟩,⟨(R u68 Z1008 68),Z5304,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u40 40),Z6134,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2907,(R Z7049 u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z392 1),(R Z4340 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1156,(R Z5479 u91 91),Z1156,Z1156⟩,⟨Z2212,Z6406,Z2212,Z2212⟩,⟨Z3076,(R Z7247 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z644,(R Z4855 u78 78),Z644,Z644⟩,⟨Z1398,(R (R Z5623 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2582,Z6714,Z2582,Z2582⟩,⟨Z3335,Z7434,Z3335,Z3335⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z5060 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u1 Z1666 1),Z5814,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2740 117),(R (R Z6874 u108 108) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3563,(R (R Z7686 u64 64) u111 111),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R Z7696 u64 64),(R u1 Z7 1)⟩,⟨(R Z780 u48 48),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1698 65),Z5830,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),(R Z6883 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3797,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R (R Z5325 u90 90) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1954 104),Z6174,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2920 57),Z7058,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4457 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1162,(R Z5487 u91 91),Z1162,Z1162⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6430 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3091,(R Z7254 u111 111),Z3091,Z3091⟩⟩,⟨⟨(R Z649 u78 78),(R Z4872 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2601,(R Z6728 u111 111),Z2601,Z2601⟩,⟨Z3352,Z7442,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7751 u111 111),(R u65 Z29 65)⟩,⟨Z864,Z5168,Z864,Z864⟩,⟨Z1787,Z5958,Z1787,Z1787⟩,⟨(R u53 Z2763 53),(R Z6914 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z254,Z3839,Z254,Z254⟩,⟨Z1088,(R Z5355 u90 90),Z1088,Z1088⟩,⟨Z2022,Z6238,Z2022,Z2022⟩,⟨(R u121 Z2940 121),Z7118,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z514,Z4708,Z514,Z514⟩,⟨Z1186,(R (R Z5520 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2308,Z6493,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7296,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z666,(R (R Z4908 u32 32) u96 96),Z666,Z666⟩,⟨Z1485,(R (R Z5651 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2649,Z6755,Z2649,Z2649⟩,⟨Z3415,(R (R Z7485 u64 64) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3721,(R (R Z7827 u110 110) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z935,Z5234,Z935,Z935⟩,⟨(R u4 Z1827 4),(R Z6018 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),(R Z6945 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z322,Z3877,Z322,Z322⟩,⟨Z1117,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6290 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2977 121),Z7178,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1245 57),Z5565,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z6553 u110 110),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R Z3232 u64 64),(R Z7348 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z714,(R (R Z4987 u32 32) u96 96),Z714,Z714⟩,⟨Z1519,Z5721,Z1519,Z1519⟩,⟨Z2697,Z6786,Z2697,Z2697⟩,⟨Z3469,(R Z7593 u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3757,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z980 4),Z5267,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z6094,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2859,(R Z7006 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z4035 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1135,(R Z5446 u91 91),Z1135,Z1135⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6350,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u121 Z3028 121),(R Z7211 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z609,(R (R (R Z4833 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨Z1346,(R (R Z5602 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6674 u108 108) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u112 Z3298 112),(R (R Z7394 u64 64) u110 110),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z734,Z5035,Z734,Z734⟩,⟨Z1573,Z5750,Z1573,Z1573⟩,⟨(R u53 Z2724 53),(R Z6835 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3528,(R Z7648 u110 110),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7703,(R u1 Z14 1)⟩,⟨(R u112 Z791 112),(R (R Z5116 u32 32) u96 96),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1724,Z5836,Z1724,Z1724⟩,⟨(R u117 Z2751 117),Z6890,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3805,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1036 53),(R Z5332 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1975 u110 110),Z6196,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4466 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1167,(R Z5505 u91 91),Z1167,Z1167⟩,⟨Z2252,(R Z6447 u64 64),Z2252,Z2252⟩,⟨Z3100,(R Z7264 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z654,(R Z4878 u78 78),Z654,Z654⟩,⟨Z1447,(R (R Z5639 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2608,Z6736,Z2608,Z2608⟩,⟨Z3359,(R Z7450 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R (R Z7762 u64 64) u108 108),(R u65 Z33 65)⟩,⟨Z887,(R (R Z5193 u90 90) u91 91),Z887,Z887⟩,⟨Z1796,Z5974,Z1796,Z1796⟩,⟨(R u117 Z2783 117),Z6922,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,Z3858,Z277,Z277⟩,⟨Z1100,(R Z5384 u90 90),Z1100,Z1100⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6253,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u121 Z2944 121),(R Z7127 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R Z4743 u78 78),Z523,Z523⟩,⟨Z1211,Z5534,Z1211,Z1211⟩,⟨Z2320,(R Z6514 u108 108),Z2320,Z2320⟩,⟨(R Z3180 u64 64),(R Z7304 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z670,(R Z4957 u91 91),Z670,Z670⟩,⟨Z1497,Z5662,Z1497,Z1497⟩,⟨Z2665,Z6764,Z2665,Z2665⟩,⟨Z3422,(R Z7511 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R (R (R Z7847 u64 64) u108 108) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z942,(R (R Z5239 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1838 4),Z6038,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2822 53),(R Z6979 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨Z1121,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1121,Z1121⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),Z7186,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4809 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5585,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2415,Z6562,Z2415,Z2415⟩,⟨Z3237,(R Z7352 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z718,Z4994,Z718,Z718⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5726,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2707,(R Z6792 u64 64),Z2707,Z2707⟩,⟨Z3473,(R Z7617 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),Z5288,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),(R Z6100 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u104 Z2893 104),(R (R Z7031 u110 110) u111 111),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u68 Z372 68),Z4088,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1141,(R Z5461 u91 91),Z1141,Z1141⟩,⟨Z2193,Z6361,Z2193,Z2193⟩,⟨(R Z3050 u91 91),(R Z7234 u110 110),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z622,(R (R (R Z4837 u32 32) u78 78) u96 96),Z622,Z622⟩,⟨Z1363,(R (R Z5606 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6690 u110 110) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u112 Z3307 112),Z7414,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z742,Z5049,Z742,Z742⟩,⟨Z1599,Z5792,Z1599,Z1599⟩,⟨(R u53 Z2729 53),Z6839,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3538,(R Z7657 u111 111),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7728 u110 110),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z5122 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z5861,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2755 53),Z6901,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3826,Z225,Z225⟩,⟨(R u117 Z1058 117),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1998 u40 40),(R Z6218 u110 110),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2931 121),Z7075,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z452,Z4492,Z452,Z452⟩,⟨Z1175,(R (R Z5510 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2266 u42 42),Z6454,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3104 u108 108),(R (R Z7284 u108 108) u111 111),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z658,(R Z4890 u78 78),Z658,Z658⟩,⟨Z1472,(R (R Z5643 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2623,Z6741,Z2623,Z2623⟩,⟨Z3376,(R Z7458 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R (R Z7767 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z903,(R Z5202 u90 90),Z903,Z903⟩,⟨Z1808,Z5985,Z1808,Z1808⟩,⟨(R u117 Z2787 117),(R Z6931 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z290,Z3862,Z290,Z290⟩,⟨Z1105,(R Z5393 u90 90),Z1105,Z1105⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6260,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2948 57),(R Z7141 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z541,(R Z4778 u78 78),Z541,Z541⟩,⟨(R Z1230 u96 96),Z5541,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6526,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3197,Z7320,Z3197,Z3197⟩⟩,⟨⟨Z706,Z4975,Z706,Z706⟩,⟨Z1505,Z5684,Z1505,Z1505⟩,⟨Z2669,(R Z6775 u110 110),Z2669,Z2669⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3733,(R (R Z7852 u64 64) u111 111),(R u4 Z150 4)⟩,⟨Z966,(R (R Z5244 u32 32) u96 96),Z966,Z966⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6050,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2836 117),(R Z6987 u108 108),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1125,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z7191,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4820 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1300,(R (R Z5592 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2419,(R Z6589 u111 111),Z2419,Z2419⟩,⟨(R Z3258 u111 111),(R Z7366 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z722,Z5011,Z722,Z722⟩,⟨Z1564,Z5730,Z1564,Z1564⟩,⟨Z2714,(R Z6814 u110 110),Z2714,Z2714⟩,⟨Z3493,(R Z7639 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3786,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),Z5299,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨(R u104 Z2902 104),Z7038,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1151,(R Z5476 u91 91),Z1151,Z1151⟩,⟨Z2198,(R Z6386 u110 110),Z2198,Z2198⟩,⟨(R Z3073 u64 64),Z7239,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z639,(R Z4851 u78 78),Z639,Z639⟩,⟨Z1394,(R (R Z5620 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2576,(R Z6702 u111 111),Z2576,Z2576⟩,⟨Z3323,(R Z7430 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z752,Z5054,Z752,Z752⟩,⟨(R Z1603 u96 96),Z5807,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2736 53),(R Z6847 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3546,(R (R Z7681 u64 64) u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7740 u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z5126 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1755 106),Z5867,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2759 53),Z6907,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨(R u117 Z1067 117),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2007 104),Z6226,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z2935 121),(R Z7081 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4632,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1179,(R (R Z5516 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2296,(R Z6474 u108 108),Z2296,Z2296⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7290 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z662,(R Z4895 u78 78),Z662,Z662⟩,⟨Z1476,(R (R Z5647 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2645,(R Z6747 u64 64),Z2645,Z2645⟩,⟨Z3386,(R (R Z7479 u108 108) u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R (R Z7791 u110 110) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z915 u90 90),(R (R Z5222 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1816,Z6002,Z1816,Z1816⟩,⟨(R u53 Z2808 53),Z6937,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,Z3873,Z304,Z304⟩,⟨Z1113,(R Z5409 u90 90),Z1113,Z1113⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6280 u110 110),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z2955 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,(R (R Z4785 u78 78) u90 90),Z546,Z546⟩,⟨Z1235,Z5556,Z1235,Z1235⟩,⟨Z2357,Z6537,Z2357,Z2357⟩,⟨(R Z3207 u110 110),(R Z7339 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z710,(R (R Z4982 u32 32) u96 96),Z710,Z710⟩,⟨Z1509,Z5704,Z1509,Z1509⟩,⟨Z2684,Z6781,Z2684,Z2684⟩,⟨Z3445,(R Z7577 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z970,Z5259,Z970,Z970⟩,⟨(R u53 Z1874 53),Z6074,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),Z6992,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4027 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1129,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6338 u111 111),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u57 Z3014 57),(R Z7198 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1310,(R (R Z5596 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6642 u111 111),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3291,(R Z7379 u110 110),Z3291,Z3291⟩⟩,⟨⟨Z728,Z5027,Z728,Z728⟩,⟨Z1569,Z5744,Z1569,Z1569⟩,⟨Z2718,(R Z6826 u111 111),Z2718,Z2718⟩,⟨Z3503,Z7643,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3792,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),Z5310,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1947 u40 40),(R Z6150 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2914 57),(R Z7050 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1157,(R Z5480 u91 91),Z1157,Z1157⟩,⟨Z2215,Z6409,Z2215,Z2215⟩,⟨Z3083,Z7248,Z3083,Z3083⟩⟩,⟨⟨Z645,(R Z4858 u78 78),Z645,Z645⟩,⟨(R Z1419 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2585,Z6716,Z2585,Z2585⟩,⟨Z3337,Z7435,Z3337,Z3337⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1674 1),Z5815,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2741 117),(R (R Z6878 u110 110) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3564,(R Z7687 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31096 ok31096)
