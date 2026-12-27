import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s20258 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131955220676686) (lf 155659) (lf 155659)) (node (lf 131403519221927) (lf 1153018271159943182) (lf 131403519221927) (lf 131403519221927)) (lf 48934106488855) (lf 1135043461982748852)) (node (node (lf 5436219409) (lf 125358016593996) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 846759198686937110) (lf 134702591025301) (lf 134702591025301)) (lf 6510288977) (lf 17249067255)) (node (node (lf 981886983751221386) (lf 1022405086409916438) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916332548268) (lf 6789194543922755797030) (lf 103916332548268) (lf 103916332548268)) (lf 8855486620552901755048) (lf 3244337)) (node (node (lf 11342766245) (lf 124807321092158) (lf 11342766245) (lf 11342766245)) (lf 6107553867) (lf 17114718415) (lf 3482023))) (node (node (node (lf 1384593) (lf 125359358771296) (lf 1384593) (lf 1384593)) (node (lf 62125695672337) (lf 5903633724897170210836) (lf 62125695672337) (lf 62125695672337)) (lf 8120901719) (lf 2023655)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (node (lf 12819161239) (lf 7969714100451206758426) (lf 12819161239) (lf 12819161239)) (lf 1859779) (lf 141304224686305)) (node (node (lf 10805772432) (lf 1022408385615937568) (lf 10805772432) (lf 10805772432)) (node (lf 4765294659) (lf 1153024871048380472) (lf 4765294659) (lf 4765294659)) (lf 2056429) (lf 3195205)) (node (node (lf 11611234467) (lf 17181925456) (lf 11611234467) (lf 11611234467)) (lf 5436448781) (lf 1153054011731837160) (lf 3473789))) (node (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 1080961229026295952) (lf 7969849205141493235732) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12765696388194831515674) (lf 141303956185273)) (node (node (lf 117657945956498) (lf 9298239990318203011150) (lf 117657945956498) (lf 117657945956498)) (node (lf 16711622825) (lf 7969741125347505913888) (lf 16711622825) (lf 16711622825)) (lf 1892455) (lf 3326217)) (node (node (lf 10773348923201055662114) (lf 124805576261668) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 125357748953282) (lf 972885277557784644) (lf 125357748953282) (lf 125357748953282)) (lf 7584194605) (lf 3359063)) (node (node (lf 103915728511147) (lf 5534689832924518449166) (lf 103915728511147) (lf 103915728511147)) (lf 13893197967) (lf 2056437) (lf 117659824472116))) (node (node (node (lf 3154239499) (lf 117659824472116) (lf 3154239499) (lf 3154239499)) (node (lf 33538661834773) (lf 1153006177068728342) (lf 33538661834773) (lf 33538661834773)) (lf 15101288655) (lf 2056411)) (node (node (lf 10805780629) (lf 1022405085873045518) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1153025968949411872) (lf 105015911276699) (lf 105015911276699)) (lf 66528037642341) (lf 3211553)) (node (node (lf 11342766243) (lf 1022424879901212728) (lf 11342766243) (lf 11342766243)) (lf 5973286983) (lf 1957999) (lf 3424613)) (node (node (lf 8707709976289488486540) (lf 7010456380421731205134) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 745555) (lf 8389599349) (lf 2064508)))) (node (node (node (node (lf 1204363) (lf 125358687682646) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1153024868229808142) (lf 105015105872015) (lf 105015105872015)) (lf 14564384979) (lf 8121147479)) (node (node (lf 10805715085) (lf 139651667968076) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 7969849206241004863510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401054597152) (lf 17249067199)) (node (node (lf 2214780943) (lf 1022435872735952918) (lf 2214780943) (lf 2214780943)) (node (lf 138551150149804) (lf 1153022670817132582) (lf 138551150149804) (lf 138551150149804)) (lf 909421) (lf 3227961)) (node (node (lf 11879653541) (lf 124807723745348) (lf 11879653541) (lf 11879653541)) (lf 14698520779) (lf 1974385) (lf 3539315))) (node (node (node (lf 1646761) (lf 138553498501216) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 1153003977911222292) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 136904298930391) (lf 13872496543863466164312)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 7010609509406131847194) (lf 855785096216887446) (lf 855785096216887446)) (lf 107598678076773038304280644) (lf 1157564759124345056)) (node (node (lf 123156108083344) (lf 1022424878290599968) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161584323) (lf 1153025970828460092) (lf 14161584323) (lf 14161584323)) (lf 2056431) (lf 3293511)) (node (node (lf 12550791339) (lf 140753059471464) (lf 12550791339) (lf 12550791339)) (lf 112713499443340) (lf 1153054011597586608) (lf 3408255))) (node (node (node (lf 1206988890464952330) (lf 136350985551916) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1482931) (lf 140747421122580) (lf 1482931) (lf 1482931)) (lf 1126020317460381850) (lf 9445854497302812360888)) (node (node (lf 3825410071) (lf 8486529217773582450784) (lf 3825410071) (lf 3825410071)) (node (lf 1116994424494424216) (lf 792721500716531744) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 131407277777063) (lf 3326221)) (node (node (lf 125906229436579) (lf 846767996055027750) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 1153040265016705092) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 3227993)) (node (node (lf 103915728511141) (lf 7010429358823966933006) (lf 103915728511141) (lf 103915728511141)) (lf 1071970524325265550) (lf 2056439) (lf 1523770))) (node (node (node (lf 113261375783055) (lf 113262180548666) (lf 113261375783055) (lf 113261375783055)) (node (lf 64325255864341) (lf 6936696430122569564182) (lf 64325255864341) (lf 64325255864341)) (lf 17114603727) (lf 141304224653501)) (node (node (lf 14563942553) (lf 1022435872199081998) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1044923081460154400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108807456308923179341512744) (lf 3195173)) (node (node (lf 1035923583082487970) (lf 140754334187576) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 7047028805) (lf 8523735143) (lf 3424615)) (node (node (lf 26941189316623) (lf 1153006176531857422) (lf 26941189316623) (lf 26941189316623)) (lf 14430134419) (lf 8389566565) (lf 123158993305676)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (node (lf 8781442908838841073806) (lf 7969849201842958352398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564384919) (lf 17114800375)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 140747555340310) (lf 12819308711) (lf 12819308711)) (lf 141302345441441) (lf 141304359002361)) (node (node (lf 4228079639) (lf 1022405086678351898) (lf 4228079639) (lf 4228079639)) (node (lf 8523341883) (lf 1153022671488221232) (lf 8523341883) (lf 8523341883)) (lf 909387) (lf 3359035)) (node (node (lf 15637815465) (lf 140754334285892) (lf 15637815465) (lf 15637815465)) (lf 13893197963) (lf 13577312605488510795824) (lf 3449251))) (node (node (node (lf 2885787659) (lf 138553766936676) (lf 2885787659) (lf 2885787659)) (node (lf 132503030849705) (lf 7969714097152671875092) (lf 132503030849705) (lf 132503030849705)) (lf 136904298930329) (lf 136905775456473)) (node (node (lf 10201768082) (lf 8265123241897275113548) (lf 10201768082) (lf 10201768082)) (node (lf 1107989974287171734) (lf 8560145018799807512602) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 134705812644037) (lf 3195139)) (node (node (lf 11208532131) (lf 1022435873407041568) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 972880879511273532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859755) (lf 3440975)) (node (node (lf 1417261) (lf 7010483400919983849484) (lf 1417261) (lf 1417261)) (lf 129756131000460) (lf 974947) (lf 3539327))) (node (node (node (lf 112711552835723) (lf 113261375242286) (lf 112711552835723) (lf 112711552835723)) (node (lf 1532083) (lf 5903651740395191353366) (lf 1532083) (lf 1532083)) (lf 745549) (lf 9445854496202495295672)) (node (node (lf 5972893717) (lf 846753702403866636) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 7010609512704666730528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076870068535266394278) (lf 3293461)) (node (node (lf 1026919682362613922) (lf 846773493613166640) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127008023109831) (lf 8560262136579375169606) (lf 127008023109831) (lf 127008023109831)) (lf 16175177933) (lf 3440987)) (node (node (lf 130304812916909) (lf 6493929531958414721038) (lf 130304812916909) (lf 130304812916909)) (lf 62128917192781) (lf 2056419) (lf 1687630))) (node (node (node (lf 2214731791) (lf 131953878499386) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 7969714098252183502870) (lf 101716973740181) (lf 101716973740181)) (lf 17114521807) (lf 1153060609606910140)) (node (node (lf 10404369013426299748362) (lf 1022405086275698708) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 33539064504365) (lf 1153049058693939232) (lf 33539064504365) (lf 33539064504365)) (lf 136904835916005) (lf 3211559)) (node (node (lf 3825541159) (lf 891816086956720188) (lf 3825541159) (lf 3825541159)) (lf 13490512069) (lf 7449731119) (lf 3342697)) (node (node (lf 91277957943850287122169894) (lf 7231844330904412749838) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 729171) (lf 7852564533) (lf 136353133035596)))) (node (node (node (node (lf 335897) (lf 126458467762266) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 140747018469390) (lf 1450033) (lf 1450033)) (lf 14430036119) (lf 17114783975)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (node (lf 16577405095) (lf 6936696432321592819738) (lf 16577405095) (lf 16577405095)) (lf 811075) (lf 141304358969569)) (node (node (lf 1288063580436119566) (lf 124804905173018) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 140200551866543) (lf 1153030368069730352) (lf 140200551866543) (lf 140200551866543)) (lf 614443) (lf 3522875)) (node (node (lf 3959791659) (lf 140754334302278) (lf 3959791659) (lf 3959791659)) (lf 1679437) (lf 141303419347177) (lf 3375485))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (node (lf 797232803100295312) (lf 1153018271562596372) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117012018962432152) (lf 141303956283577)) (node (node (lf 1237015) (lf 9150611993433217990732) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 1153040262198132762) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 134705543946405) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 1022408385884373028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1153049060572987452) (lf 125907840311491) (lf 125907840311491)) (lf 1941613) (lf 3244369)) (node (node (lf 33538124849165) (lf 1153018271025725452) (lf 33538124849165) (lf 33538124849165)) (lf 12322920481182758551566) (lf 811059) (lf 102266661453876))) (node (node (node (lf 112161729912970) (lf 9150548926545760272430) (lf 112161729912970) (lf 112161729912970)) (node (lf 12550824083) (lf 7231817313704694988822) (lf 12550824083) (lf 12550824083)) (lf 1024097) (lf 1007707)) (node (node (lf 10268893333) (lf 1022435872064864268) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 7231979448788838760480) (lf 105016045559979) (lf 105016045559979)) (lf 62129454243941) (lf 3293463)) (node (node (lf 1324083581899038754) (lf 140752723509296) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1035945575865450695) (lf 1153049062452035672) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15906676909) (lf 3440993)) (node (node (lf 130304812884109) (lf 8559964868217642598414) (lf 130304812884109) (lf 130304812884109)) (lf 101553901350691461298454544) (lf 1859763) (lf 1867876))) (node (node (node (lf 3288473613) (lf 8855419042361449857082) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 1153018271696814102) (lf 103916265447573) (lf 103916265447573)) (lf 139653010899150) (lf 14093884496544902529086)) (node (node (lf 119857170497674) (lf 124804502519828) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399665325) (lf 7010591500505180471332) (lf 103916399665325) (lf 103916399665325)) (lf 136905372803273) (lf 3457325)) (node (node (lf 7046766629) (lf 1044938474623098940) (lf 7046766629) (lf 7046766629)) (lf 15638012101) (lf 16175194287) (lf 3375473)) (node (node (lf 105015240155307) (lf 1153009475066789902) (lf 105015240155307) (lf 105015240155307)) (lf 5973254165) (lf 16712114357) (lf 119860592590926))))) (node (node (node (node (node (lf 286739) (lf 136353267253326) (lf 286739) (lf 286739)) (node (lf 105015240155279) (lf 1153022669206519822) (lf 105015240155279) (lf 105015240155279)) (lf 12618104419557713788998) (lf 2023543)) (node (node (lf 9731956877) (lf 126457528238156) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 1153024868766679062) (lf 103915996881045) (lf 103915996881045)) (lf 6510288929) (lf 141304358953151)) (node (node (lf 2214813719) (lf 846759199962005526) (lf 2214813719) (lf 2214813719)) (node (lf 1135011022429913260) (lf 8560081975002093977638) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9150634525732254580904) (lf 3260721)) (node (node (lf 11879653543) (lf 972881979761164350) (lf 11879653543) (lf 11879653543)) (lf 99739700883462732043010058) (lf 17114718383) (lf 3359091))) (node (node (node (lf 1646737) (lf 126458870415456) (lf 1646737) (lf 1646737)) (node (lf 91882494582086001678942224) (lf 6789077440436839301140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66526963769431) (lf 2023639)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (node (lf 16577454247) (lf 1153009475872096282) (lf 16577454247) (lf 16577454247)) (lf 1859747) (lf 141303956250849)) (node (node (lf 123156108083344) (lf 1022413883174158368) (lf 123156108083344) (lf 123156108083344)) (node (lf 5033730115) (lf 855785089639366712) (lf 5033730115) (lf 5033730115)) (lf 1941707) (lf 3227973)) (node (node (lf 12550774955) (lf 1044959922616074328) (lf 12550774955) (lf 12550774955)) (lf 5167947789) (lf 1085498367919587504) (lf 3539325))) (node (node (node (lf 13624270987) (lf 102266124582956) (lf 13624270987) (lf 13624270987)) (node (lf 1080961228892078224) (lf 8560145015501272629268) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14698569931) (lf 141303956054201)) (node (node (lf 1253401) (lf 8855419057754612645974) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8560036935707285307424) (lf 16711622809) (lf 16711622809)) (lf 57731273252903) (lf 3178765)) (node (node (lf 10773348927599102173218) (lf 1044959919126413348) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125358017388738) (lf 1044942872669454404) (lf 125358017388738) (lf 125358017388738)) (lf 8389501029) (lf 3424599)) (node (node (lf 97318390292621) (lf 5682263785514463297550) (lf 97318390292621) (lf 97318390292621)) (lf 16040714439) (lf 2007267) (lf 119858847760436))) (node (node (node (lf 5301985295) (lf 131953475846196) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 6125039690877872898070) (lf 33538930286629) (lf 33538930286629)) (lf 17114603739) (lf 2056379)) (node (node (lf 12416393365) (lf 846754801915494414) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 882793493264105504) (lf 105015911211163) (lf 105015911211163)) (lf 66527500738601) (lf 3244321)) (node (node (lf 11745419427) (lf 124806918438968) (lf 11745419427) (lf 11745419427)) (lf 7047028807) (lf 8523751535) (lf 3457381)) (node (node (lf 8707709974640019669132) (lf 7231817309306648477710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6107619411) (lf 8121131109) (lf 2080894)))) (node (node (node (node (lf 1335435) (lf 126458199326806) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 7231979438893234110478) (lf 131404458745999) (lf 131404458745999)) (lf 119311441748119) (lf 8523800679)) (node (node (lf 11879456909) (lf 125358150811726) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 8560145016600784257046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 17248821465) (lf 17114783935)) (node (node (lf 4228128791) (lf 1044959918186889238) (lf 4228128791) (lf 4228128791)) (node (lf 1564735) (lf 1153024869840420902) (lf 1564735) (lf 1564735)) (lf 893003) (lf 3277113)) (node (node (lf 12416524453) (lf 1022435875822960708) (lf 12416524453) (lf 12416524453)) (lf 13758980235) (lf 62129454063665) (lf 3252619))) (node (node (node (lf 109962438312080) (lf 126459138850916) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524526761) (lf 5903651739295679725588) (lf 97318524526761) (lf 97318524526761)) (lf 136903762043081) (lf 13872496543863466164280)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 846761397710192666) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 107598678076773038304280612) (lf 1157564758855909600)) (node (node (lf 123156108083344) (lf 1022425977802244128) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 7969876248729490063420) (lf 13624729795) (lf 13624729795)) (lf 1958091) (lf 3342663)) (node (node (lf 11745452171) (lf 7010402336126691033100) (lf 11745452171) (lf 11745452171)) (lf 1062962225558880396) (lf 974965) (lf 3441023))) (node (node (node (lf 1207006482650996746) (lf 138550008840236) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12550840499) (lf 8560262109091584475156) (lf 12550840499) (lf 12550840499)) (lf 794715) (lf 9445854497302812229816)) (node (node (lf 5972893719) (lf 9298240003512342544486) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1153018272367902752) (lf 1531963) (lf 1531963)) (lf 128108608413863) (lf 3178773)) (node (node (lf 125906229502117) (lf 1022424878693253158) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106405347394) (lf 1153049061109858372) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 8389500973) (lf 3277145)) (node (node (lf 97318390243469) (lf 1153002877996924942) (lf 97318390243469) (lf 97318390243469)) (lf 53331750412365) (lf 2023651) (lf 125356808634426))) (node (node (node (lf 113261375774858) (lf 117660227125306) (lf 113261375774858) (lf 113261375774858)) (node (lf 33538661720085) (lf 7010483406417541988374) (lf 33538661720085) (lf 33538661720085)) (lf 14698602703) (lf 1153060609606975724)) (node (node (lf 14564139161) (lf 1044959917650018318) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 140748226428960) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108807751456828358694338600) (lf 3227941)) (node (node (lf 1384489) (lf 855787289937690684) (lf 1384489) (lf 1384489)) (lf 5973352521) (lf 7449927759) (lf 3457383)) (node (node (lf 34637904994319) (lf 6493974567954688507918) (lf 34637904994319) (lf 34637904994319)) (lf 14698569923) (lf 1024117) (lf 125358016593996)))) (node (node (node (node (lf 1597603) (lf 139652339056726) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651726) (lf 8560145012202737745934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119311441649815) (lf 16712130791)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 1153040261929697302) (lf 12819308695) (lf 12819308695)) (lf 140752589619360) (lf 141304359002353)) (node (node (lf 4228079631) (lf 1022407285701640218) (lf 4228079631) (lf 4228079631)) (node (lf 8523341871) (lf 1153024870511509552) (lf 8523341871) (lf 8523341871)) (lf 909355) (lf 3391803)) (node (node (lf 15637881001) (lf 124807857963078) (lf 15637881001) (lf 15637881001)) (lf 14698504387) (lf 141303419363561) (lf 3473785))) (node (node (node (lf 5033271307) (lf 131956831289446) (lf 5033271307) (lf 5033271307)) (node (lf 132503030849681) (lf 1153009475469443092) (lf 132503030849681) (lf 132503030849681)) (lf 1117015867454570696) (lf 136905775456441)) (node (node (lf 98966248267922) (lf 8855419052257054507084) (lf 98966248267922) (lf 98966248267922)) (node (lf 1107989973884518550) (lf 1153025968546758682) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 134705812644005) (lf 3416479)) (node (node (lf 11476967587) (lf 1044959918857977888) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 140750105477180) (lf 1613893) (lf 1613893)) (lf 2056395) (lf 3457359)) (node (node (lf 33538393350181) (lf 7231844329804901122060) (lf 33538393350181) (lf 33538393350181)) (lf 1695823) (lf 974931) (lf 1409068))) (node (node (node (lf 112711552868493) (lf 119858445107246) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 6493947550754970746902) (lf 1466531) (lf 1466531)) (lf 1024091) (lf 2056315)) (node (node (lf 3825475609) (lf 1022424876948422668) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 846764696245076000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076843046387410583718) (lf 3162391)) (node (node (lf 1026919682631049378) (lf 1022424879364341808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963883583378350274) (lf 1044953867785797712) (lf 963883583378350274) (lf 963883583378350274)) (lf 16175177901) (lf 3473755)) (node (node (lf 130304007577741) (lf 7010438366023221690382) (lf 130304007577741) (lf 130304007577741)) (lf 62127843418129) (lf 2056403) (lf 1753174))) (node (node (node (lf 3288473615) (lf 136351925076026) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 8560009908611962896406) (lf 103915996995749) (lf 103915996995749)) (lf 1144037465285902542) (lf 1139548161054703804)) (node (node (lf 120409073868947) (lf 846758100450377748) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860085) (lf 7010555471708161441828) (lf 68723570860085) (lf 68723570860085)) (lf 136905372803303) (lf 3309863)) (node (node (lf 7046766631) (lf 103360737443900) (lf 7046766631) (lf 7046766631)) (lf 14564270279) (lf 16175194343) (lf 3359083)) (node (node (lf 91277957943850287122169870) (lf 720654011073822734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 5973368901) (lf 958517) (lf 138552156323916)))) (node (node (node (node (lf 598041) (lf 131956025983066) (lf 598041) (lf 598041)) (node (lf 62125695688749) (lf 1153040261392826382) (lf 62125695688749) (lf 62125695688749)) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (node (lf 16577405079) (lf 7010483408616565243930) (lf 16577405079) (lf 16577405079)) (lf 811043) (lf 141304358904033)) (node (node (lf 1288063580033433614) (lf 1022435873004388378) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 17114325167) (lf 140749300170800) (lf 17114325167) (lf 17114325167)) (lf 109412288176133264657432618) (lf 3350935)) (node (node (lf 3959808043) (lf 124809065988176) (lf 3959808043) (lf 3959808043)) (lf 44535388921869) (lf 132507057856689) (lf 3391869))) (node (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026328744) (lf 7231970434992514236436) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9150593986187843141784) (lf 136905641238745)) (node (node (lf 5838659603) (lf 9150621000632472748108) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058262794264) (lf 1153049058291286042) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 9003074085041039229124) (lf 3227913)) (node (node (lf 1351717) (lf 846766896543399972) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 972881979022901310) (lf 125907840344261) (lf 125907840344261)) (lf 7584194661) (lf 3260753)) (node (node (lf 90673421238059478307651620) (lf 1153024868095590412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12322920481182758518798) (lf 679987) (lf 1474612))) (node (node (node (lf 112161729937549) (lf 8855419035764380090414) (lf 112161729937549) (lf 112161729937549)) (node (lf 1482805) (lf 693636811356061718) (lf 1482805) (lf 1482805)) (lf 8389402701) (lf 1007675)) (node (node (lf 10805780631) (lf 1044959917515800588) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 855771895499833376) (lf 105016045559963) (lf 105016045559963)) (lf 66527500755045) (lf 3162395)) (node (node (lf 10847144907794660253730) (lf 140749300523056) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1035945575865442498) (lf 16980484301) (lf 3514795)) (node (node (lf 6936768500368374268044) (lf 1153003977508569102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 101553901350691461164236816) (lf 1728691) (lf 1884262))) (node (node (node (lf 5435957261) (lf 9298239979323086733370) (lf 5435957261) (lf 5435957261)) (node (lf 134702859493557) (lf 7969822184643240591382) (lf 134702859493557) (lf 134702859493557)) (lf 139653010866382) (lf 1720444884832141374)) (node (node (lf 119859250946194) (lf 1022435872601735188) (lf 119859250946194) (lf 119859250946194)) (node (lf 139100906021045) (lf 1153024869706203172) (lf 139100906021045) (lf 139100906021045)) (lf 136905372803241) (lf 3522861)) (node (node (lf 3825606697) (lf 140750105632828) (lf 3825606697) (lf 3825606697)) (lf 15638143177) (lf 17114718439) (lf 3408241)) (node (node (lf 97318524510351) (lf 1153011674090078222) (lf 97318524510351) (lf 97318524510351)) (lf 565269) (lf 16980549861) (lf 123159127523406))))) (node (node (node (node (node (lf 548899) (lf 138552290541646) (lf 548899) (lf 548899)) (node (lf 131404458762415) (lf 7010609502809062080526) (lf 131404458762415) (lf 131404458762415)) (lf 12618104419557713788950) (lf 8523817079)) (node (node (lf 10805715087) (lf 136353133035596) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 7231979443291280621590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510223393) (lf 17249067247)) (node (node (lf 2214813711) (lf 1022424877619511318) (lf 2214813711) (lf 2214813711)) (node (lf 138551150198964) (lf 1153018272770555942) (lf 138551150198964) (lf 138551150198964)) (lf 9150666052579047833768) (lf 3309873)) (node (node (lf 12416524455) (lf 140754334236734) (lf 12416524455) (lf 12416524455)) (lf 13893214411) (lf 16040714415) (lf 3391859))) (node (node (node (lf 1384601) (lf 131956428636256) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795126800) (lf 7010438369321756573716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8120967257) (lf 2039929)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (node (lf 16577454231) (lf 7010555466210603302938) (lf 16577454231) (lf 16577454231)) (lf 1876069) (lf 1157564759124410608)) (node (node (lf 15033704600) (lf 1022418281220735008) (lf 15033704600) (lf 15033704600)) (node (lf 13356277955) (lf 8560145035292481929272) (lf 13356277955) (lf 13356277955)) (lf 1941675) (lf 3342661)) (node (node (lf 11611234443) (lf 140751984681048) (lf 11611234443) (lf 11611234443)) (lf 112713566560397) (lf 1153054011731837104) (lf 3359103))) (node (node (node (lf 11476885643) (lf 119858310889516) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 8560172037099036901396) (lf 1466419) (lf 1466419)) (lf 14698569883) (lf 136904835801273)) (node (node (lf 1677910037) (lf 9298239994716249522262) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280873) (lf 6789194540624220913696) (lf 136901614280873) (lf 136901614280873)) (lf 108203214782563847118798918) (lf 3195149)) (node (node (lf 99517413499043) (lf 140752723410980) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358017413317) (lf 140750642348100) (lf 125358017413317) (lf 125358017413317)) (lf 7315693645) (lf 3473751)) (node (node (lf 103915460059301) (lf 5903624714399380570126) (lf 103915460059301) (lf 103915460059301)) (lf 13893165199) (lf 2007251) (lf 125356405981236))) (node (node (node (lf 95667176464522) (lf 136351522422836) (lf 95667176464522) (lf 95667176464522)) (node (lf 33538930286613) (lf 6493974572352735019030) (lf 33538930286613) (lf 33538930286613)) (lf 15101255887) (lf 14020088513050675347516)) (node (node (lf 14563877013) (lf 1022424877082640398) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 1153030366995988512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 66528037642313) (lf 3277089)) (node (node (lf 15503515811) (lf 1044959920468590648) (lf 15503515811) (lf 15503515811)) (lf 5436416069) (lf 7584211023) (lf 3359079)) (node (node (lf 8707709976289488437388) (lf 693632413309550606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698602707) (lf 991349) (lf 113263388508236)))) (node (node (node (node (lf 1597579) (lf 131955757547606) (lf 1597579) (lf 1597579)) (node (lf 7010555477762724118670) (lf 7305766415188206534670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564384967) (lf 8523800663)) (node (node (lf 11879587985) (lf 136353267253326) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 1153025968278323222) (lf 12819308723) (lf 12819308723)) (lf 15101272225) (lf 17114718399)) (node (node (lf 4228128783) (lf 140752723296278) (lf 4228128783) (lf 4228128783)) (node (lf 4228341807) (lf 7010591507102250238000) (lf 4228341807) (lf 4228341807)) (lf 892971) (lf 3309881)) (node (node (lf 15637749925) (lf 1044959921273897028) (lf 15637749925) (lf 15637749925)) (lf 13893198019) (lf 13577312605488510992464) (lf 3375481))) (node (node (node (lf 1006739467) (lf 131956697071716) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526737) (lf 6789122476433113088020) (lf 97318524526737) (lf 97318524526737)) (lf 136903762043033) (lf 13872496543863466033208)) (node (node (lf 1243022086067363858) (lf 138554572243056) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1107989974287270038) (lf 1153024869035114522) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 107598678076771388835266596) (lf 1157563659344281824)) (node (node (lf 1335331) (lf 124805307826208) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1153029269363392572) (lf 14161600707) (lf 14161600707)) (lf 1958059) (lf 3162443)) (node (node (lf 12550758563) (lf 1152999579327774732) (lf 12550758563) (lf 12550758563)) (lf 129756131049612) (lf 958563) (lf 3473791))) (node (node (node (lf 9887797121270329483274) (lf 9298167914032467279916) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12148170915) (lf 1153040261795479572) (lf 12148170915) (lf 12148170915)) (lf 6510305357) (lf 9187586568371679461560)) (node (node (lf 2214797333) (lf 138001326563388) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 7969822190140798730272) (lf 34638710399003) (lf 34638710399003)) (lf 131407143297191) (lf 3195157)) (node (node (lf 810742502202319010) (lf 124805710479398) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12027736550504451858498) (lf 972886377069412422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175177957) (lf 3342681)) (node (node (lf 130304007577765) (lf 5682272792713718054926) (lf 130304007577765) (lf 130304007577765)) (lf 62127843434573) (lf 2023635) (lf 131953878499386))) (node (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 7231844335302459260950) (lf 103916265447603) (lf 103916265447603)) (lf 17114554583) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 140752723230734) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8560262115688654241824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108807751488355205487591464) (lf 3260709)) (node (node (lf 2751782949) (lf 882808887701962812) (lf 2751782949) (lf 2751782949)) (lf 7047094345) (lf 8523735119) (lf 3506535)) (node (node (lf 34637770743823) (lf 6789122473134578204686) (lf 34637770743823) (lf 34637770743823)) (lf 14698569875) (lf 8389566517) (lf 126457528238156)))) (node (node (node (node (lf 106663500726410) (lf 123159932829786) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781505959783715618958) (lf 1153025967741452302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14430134423) (lf 16712130775)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 1153049058022850582) (lf 16577454265) (lf 16577454265)) (lf 827491) (lf 141304359002337)) (node (node (lf 4228046863) (lf 846761398985261082) (lf 4228046863) (lf 4228046863)) (node (lf 12819325103) (lf 1153025970023153712) (lf 12819325103) (lf 12819325103)) (lf 811083) (lf 3440955)) (node (node (lf 1400875) (lf 1022435875957178438) (lf 1400875) (lf 1400875)) (lf 14698504331) (lf 132507192074417) (lf 3187075))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833321) (lf 1153012774004375572) (lf 132503030833321) (lf 132503030833321)) (lf 1008925627905540248) (lf 136905775325369)) (node (node (lf 12080816274) (lf 8412724216084984234060) (lf 12080816274) (lf 12080816274)) (node (lf 1515577) (lf 972862187813601306) (lf 1515577) (lf 1515577)) (lf 128108474179749) (lf 3383707)) (node (node (lf 12013838499) (lf 140752723378208) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 8560262131081817030716) (lf 6778626117) (lf 6778626117)) (lf 1663147) (lf 3490127)) (node (node (lf 26941055082509) (lf 720652911562194956) (lf 26941055082509) (lf 26941055082509)) (lf 44535523106831) (lf 974899) (lf 1425454))) (node (node (node (lf 94567664820362) (lf 139649654702126) (lf 94567664820362) (lf 94567664820362)) (node (lf 1466515) (lf 6936669408524805292054) (lf 1466515) (lf 1466515)) (lf 8389353549) (lf 1024123)) (node (node (lf 5972959257) (lf 1022425976460066828) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 7969840204539308245024) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9076870067985174806694) (lf 3211543)) (node (node (lf 1026919682631073957) (lf 124806381568048) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035941177416278210) (lf 140751984590928) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16980484325) (lf 3539291)) (node (node (lf 103915460010125) (lf 7231799294908138962958) (lf 103915460010125) (lf 103915460010125)) (lf 101553310987325458780586000) (lf 2056371) (lf 1785946))) (node (node (node (lf 5435957263) (lf 138550948364346) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 1153009475603660822) (lf 99517816152213) (lf 99517816152213)) (lf 123159933796558) (lf 2089087)) (node (node (lf 120409073868939) (lf 1022424877485293588) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 8560081973902582349860) (lf 68723570860077) (lf 68723570860077)) (lf 136905372803301) (lf 3326247)) (node (node (lf 3288670245) (lf 124807186874428) (lf 3288670245) (lf 3288670245)) (lf 15638012103) (lf 17114734831) (lf 3457387)) (node (node (lf 91277957943849737030778894) (lf 7969714093854136991758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 729157) (lf 16980582645) (lf 139651667968076)))) (node (node (node (node (lf 1188989886728962064) (lf 136354072559706) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 62125695688745) (lf 1153049057485979662) (lf 62125695688745) (lf 62125695688745)) (lf 1777753) (lf 2089207)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (node (lf 12819259543) (lf 7231844337501482516506) (lf 12819259543) (lf 12819259543)) (lf 1876195) (lf 141304224751857)) (node (node (lf 1318945) (lf 1044959918455324698) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 1153040263674527792) (lf 139650796044462) (lf 139650796044462)) (lf 1958125) (lf 3547567)) (node (node (lf 3154468875) (lf 127558583386192) (lf 3154468875) (lf 3154468875)) (lf 5436448837) (lf 141303419347121) (lf 3416479))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (node (lf 8855234388183685070992) (lf 7969840197942238478356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1117015867454455960) (lf 136905641107641)) (node (node (lf 1252047977019793426) (lf 8855419053356566134862) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 11511308765289616048152) (lf 6789149504627947126816) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9003074085041039229092) (lf 3260681)) (node (node (lf 55528894341157) (lf 1130506871569350692) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163609419970) (lf 140750239694910) (lf 112163609419970) (lf 112163609419970)) (lf 8389533805) (lf 3342673)) (node (node (lf 90673421238059478307651596) (lf 1153029266142167052) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12322920480632667160590) (lf 111830139851395718072385586) (lf 112162266251316))) (node (node (node (lf 1171471) (lf 9298239972726016966702) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 7969687076654419230742) (lf 33538930286643) (lf 33538930286643)) (lf 1024077) (lf 2072827)) (node (node (lf 12416393367) (lf 140754333827084) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 7969849211738563002400) (lf 103916399648923) (lf 103916399648923)) (lf 57731273498665) (lf 3490079)) (node (node (lf 1324114368224616482) (lf 140754334122032) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1646665) (lf 16980484269) (lf 3375461)) (node (node (lf 8707709976289488486564) (lf 5903651735997144842254) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728595) (lf 9224480056518695862450) (lf 1966192))) (node (node (node (lf 3288604689) (lf 117661435084876) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1153022669743390742) (lf 101716973625493) (lf 101716973625493)) (lf 139652608213198) (lf 1720444884832075838)) (node (node (lf 119859250946186) (lf 1044959918052671508) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021037) (lf 8560145024297365651492) (lf 139100906021037) (lf 139100906021037)) (lf 9150666052579048063176) (lf 3457327)) (node (node (lf 7046832169) (lf 140754334220348) (lf 7046832169) (lf 7046832169)) (lf 5302231115) (lf 16040911055) (lf 3441009)) (node (node (lf 105015240155303) (lf 7010555459613533536270) (lf 105015240155303) (lf 105015240155303)) (lf 12544308436063285182484) (lf 16980549813) (lf 125358150811726))))) (node (node (node (node (node (lf 1161964990027153418) (lf 123159664394326) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 131403519221903) (lf 846754800640425998) (lf 131403519221903) (lf 131403519221903)) (lf 12618104419007622332438) (lf 8121147495)) (node (node (lf 11879456911) (lf 138552156323916) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 855766397941694486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287299617) (lf 141304358887615)) (node (node (lf 4228128795) (lf 124804636737558) (lf 4228128795) (lf 4228128795)) (node (lf 138551150198956) (lf 8560118003799113007142) (lf 138551150198956) (lf 138551150198956)) (lf 9150666052578913616040) (lf 3211577)) (node (node (lf 15637749927) (lf 1022425980218163268) (lf 15637749927) (lf 15637749927)) (lf 13758980291) (lf 9372026984762097385646) (lf 3424627))) (node (node (node (lf 1646745) (lf 136354475212896) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 7969669061156398088212) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 103972048137830297584074776) (lf 66527500640313)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (node (lf 16577257623) (lf 1153018271965249562) (lf 16577257623) (lf 16577257623)) (lf 57731139018789) (lf 1157564759124410592)) (node (node (lf 15033704592) (lf 846764697520144416) (lf 15033704592) (lf 15033704592)) (node (lf 13624713411) (lf 1153049060304551992) (lf 13624713411) (lf 13624713411)) (lf 1958115) (lf 3162439)) (node (node (lf 11745452195) (lf 140754334449752) (lf 11745452195) (lf 11745452195)) (lf 129756131049668) (lf 1153054011731804336) (lf 3383707))) (node (node (node (lf 13624369291) (lf 125355869110316) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 1153029266679037972) (lf 3959857203) (lf 3959857203)) (lf 14698504347) (lf 9445854497302812360920)) (node (node (lf 2214797335) (lf 8855473103149164445786) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280857) (lf 7010555469509138186272) (lf 136901614280857) (lf 136901614280857)) (lf 108203214782563297027211302) (lf 3244301)) (node (node (lf 125905692565667) (lf 140754334023716) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 8560262135479863541828) (lf 1630279) (lf 1630279)) (lf 7315693613) (lf 3490135)) (node (node (lf 103915460059277) (lf 6789068429939049660430) (lf 103915460059277) (lf 103915460059277)) (lf 16040714383) (lf 2007219) (lf 126455917625396))) (node (node (node (lf 113259362508938) (lf 138550545711156) (lf 113259362508938) (lf 113259362508938)) (node (lf 31339638464533) (lf 6789122477532624715798) (lf 31339638464533) (lf 31339638464533)) (lf 17114603735) (lf 141304224719037)) (node (node (lf 12416458905) (lf 124804099866638) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 972865486348484640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66528037642281) (lf 3178789)) (node (node (lf 15503581351) (lf 140752723574840) (lf 15503581351) (lf 15503581351)) (lf 5973286981) (lf 7584210991) (lf 3408231)) (node (node (lf 1433647) (lf 7969687072256372719630) (lf 1433647) (lf 1433647)) (lf 14430134467) (lf 8121131061) (lf 119860458373196)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651750) (lf 855761999895183374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16577667287) (lf 7986798679)) (node (node (lf 1204243) (lf 119861129461846) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 882787995705966614) (lf 12416606359) (lf 12416606359)) (lf 17248821409) (lf 9445881521099734106302)) (node (node (lf 1812127759) (lf 140754333909014) (lf 1812127759) (lf 1812127759)) (node (lf 69823216705583) (lf 8560118009296671146032) (lf 69823216705583) (lf 69823216705583)) (lf 909411) (lf 3326265)) (node (node (lf 12416589993) (lf 140752723673156) (lf 12416589993) (lf 12416589993)) (lf 14698537163) (lf 13577312605488510992432) (lf 3424633))) (node (node (node (lf 1812045835) (lf 136354743648356) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849709) (lf 7010483405318030360596) (lf 132503030849709) (lf 132503030849709)) (lf 136904298930377) (lf 141303956299961)) (node (node (lf 98966248267922) (lf 8412643151291691417676) (lf 98966248267922) (lf 98966248267922)) (node (lf 1107986675349635222) (lf 7969849208440028119066) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 130307766132901) (lf 3162371)) (node (node (lf 2617548835) (lf 972865487086747680) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1153030368875036732) (lf 14161633475) (lf 14161633475)) (lf 1859787) (lf 3359055)) (node (node (lf 12550758539) (lf 7010438364923710062604) (lf 12550758539) (lf 12550758539)) (lf 1062962225558880396) (lf 958515) (lf 3506559))) (node (node (node (lf 1207006484530069517) (lf 102266258800686) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12148170899) (lf 1153049057888632852) (lf 12148170899) (lf 12148170899)) (lf 8389402715) (lf 9445854497302006923448)) (node (node (lf 3825410069) (lf 1022405085738827788) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1153022670414479392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9076870068535266394310) (lf 3277077)) (node (node (lf 1026915284316102818) (lf 1044959919260631078) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118210990497987) (lf 1044943972181082182) (lf 118210990497987) (lf 118210990497987)) (lf 16980517101) (lf 3391835)) (node (node (lf 103915728511117) (lf 5903633721598635327502) (lf 103915728511117) (lf 103915728511117)) (lf 62128917192783) (lf 2023603) (lf 1671244))) (node (node (node (lf 1140973581) (lf 126456320278586) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 720658409120333846) (lf 101716973740197) (lf 101716973740197)) (lf 17114554575) (lf 1153060609606975676)) (node (node (lf 6107389979) (lf 140754333843470) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 1153040262600785952) (lf 1548349) (lf 1548349)) (lf 132506789404901) (lf 3162407)) (node (node (lf 3288670247) (lf 1022424880169648188) (lf 3288670247) (lf 3288670247)) (lf 7047159881) (lf 8523735087) (lf 3260777)) (node (node (lf 34637770711055) (lf 7010483402019495477262) (lf 34637770711055) (lf 34637770711055)) (lf 981902380672499858) (lf 958565) (lf 131955086458956)))) (node (node (node (node (lf 335889) (lf 125358956118106) (lf 335889) (lf 335889)) (node (lf 8781505959233624260750) (lf 1153030365788028942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 118211661586583) (lf 2040055)) (node (node (lf 10134659219) (lf 136353804124246) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 6493974574551758274586) (lf 12416508055) (lf 12416508055)) (lf 843875) (lf 141304358969585)) (node (node (lf 1288063580436119574) (lf 1022424877887946778) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 17114325179) (lf 1153029268558086192) (lf 17114325179) (lf 17114325179)) (lf 811051) (lf 3473723)) (node (node (lf 3154485291) (lf 1044959921408114758) (lf 3154485291) (lf 3154485291)) (lf 8043708269824413548682) (lf 141303419363505) (lf 3219847))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833297) (lf 7010555462912068419604) (lf 132503030833297) (lf 132503030833297)) (lf 1117015867454570648) (lf 141303956283609)) (node (node (lf 12080840853) (lf 8486529206778466173004) (lf 12080840853) (lf 12080840853)) (node (lf 1405154423310975000) (lf 140747823775770) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 130307497435301) (lf 3178761)) (node (node (lf 11476983971) (lf 140754333990944) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512800755778) (lf 1153040264479834172) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9224444023323630321834) (lf 3211601)) (node (node (lf 33538393350157) (lf 1153011673955860492) (lf 33538393350157) (lf 33538393350157)) (lf 12322920481182758551622) (lf 811091) (lf 131953073193006))) (node (node (node (lf 112159850864778) (lf 9371873826633658515502) (lf 112159850864778) (lf 112159850864778)) (node (lf 12550824099) (lf 7010456384819777716246) (lf 12550824099) (lf 12550824099)) (lf 794701) (lf 1040507)) (node (node (lf 5973155865) (lf 124803965648908) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 1153024869437767712) (lf 105016045559987) (lf 105016045559987)) (lf 1908841) (lf 3277079)) (node (node (lf 1368103) (lf 140749300326448) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 140753058463824) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906676941) (lf 3318163)) (node (node (lf 130304812884133) (lf 675618014800035854) (lf 130304812884133) (lf 130304812884133)) (lf 101553901283135817486237712) (lf 1859795) (lf 1835104))) (node (node (node (lf 2214731789) (lf 139650460008506) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 7010555464011580047382) (lf 103916265447589) (lf 103916265447589)) (lf 139653010899158) (lf 1720444884832141422)) (node (node (lf 102264984453258) (lf 1022425976996937748) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 1153018272636338212) (lf 68723570810925) (lf 68723570810925)) (lf 132506789388489) (lf 3440941)) (node (node (lf 3825541157) (lf 972880880249536572) (lf 3825541157) (lf 3825541157)) (lf 14564270277) (lf 16175194319) (lf 3285391)) (node (node (lf 97318524510375) (lf 8560009904213916385294) (lf 97318524510375) (lf 97318524510375)) (lf 729109) (lf 16712114405) (lf 117661569302606)))) (node (node (node (node (lf 1253521) (lf 138553095848026) (lf 1253521) (lf 1253521)) (node (lf 62125695688721) (lf 5682272796012252938260) (lf 62125695688721) (lf 62125695688721)) (lf 6510288983) (lf 16577781975)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (node (lf 12013854871) (lf 720660608143589402) (lf 12013854871) (lf 12013854871)) (lf 1892579) (lf 141304224751841)) (node (node (lf 1297089471455625232) (lf 1022407286104293408) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 1153049059767681072) (lf 1597507) (lf 1597507)) (lf 1941731) (lf 3178821)) (node (node (lf 11745468587) (lf 17181728848) (lf 11745468587) (lf 11745468587)) (lf 44535388872717) (lf 141303419314353) (lf 3441021))) (node (node (node (lf 10403045515) (lf 139654620758136) (lf 10403045515) (lf 10403045515)) (node (lf 1080961229026328720) (lf 1153024868632461332) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1794139) (lf 141303956185305)) (node (node (lf 14429642899) (lf 8412724217184495861838) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 747685504442744864) (lf 16711622837) (lf 16711622837)) (lf 9003074083391570215076) (lf 3293449)) (node (node (lf 10773132750418941878306) (lf 1022424878559035428) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1026932878649893058) (lf 1153040264614051902) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7584194637) (lf 3424597)) (node (node (lf 97318390292645) (lf 140746884251660) (lf 97318390292645) (lf 97318390292645)) (lf 13893198023) (lf 2023669) (lf 113261777895476))) (node (node (node (lf 3154255887) (lf 102266661453876) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 8559982887014198624278) (lf 31339638579237) (lf 31339638579237)) (lf 15101288663) (lf 2089211)) (node (node (lf 14563877015) (lf 1022399588314824718) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 8560145022098342395936) (lf 103916399583387) (lf 103916399583387)) (lf 66528037642343) (lf 3178785)) (node (node (lf 1324114368627277863) (lf 846777891659677752) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 5436416071) (lf 15906480301) (lf 3391845)) (node (node (lf 8707655931444491223180) (lf 6493947546356924235790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 712787) (lf 2007157) (lf 2031736))) (node (node (node (lf 5436088337) (lf 123158993305676) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 7010609507207108591638) (lf 134702591025317) (lf 134702591025317)) (lf 1843297) (lf 14093884496544902529086)) (node (node (lf 981886983751221386) (lf 140754333892628) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 1153049058962374692) (lf 139100905971885) (lf 139100905971885)) (lf 9150666052579048063144) (lf 3178801)) (node (node (lf 7046897705) (lf 1022424880303865918) (lf 7046897705) (lf 7046897705)) (lf 6107537483) (lf 16040911023) (lf 3457393)) (node (node (lf 97318524477583) (lf 792711605111881742) (lf 97318524477583) (lf 97318524477583)) (lf 1761367) (lf 16443547829) (lf 126457662455886))))))
set_option maxRecDepth 524288 in
private def p20258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c62e84f309ae129432985d50b12268449b87490c8a217c015842d01be039447f890f13320d7c4c2896901a6268403f85290b4a21040d8822f11de04b44c8894702ee099c00e8c4d027d26462ea85c917aa0aba4c2c5e90a861254144828702760bbc25586650ec21e443cf48418cc62102487c5d50cc617041ab801311de08bc0a7828910830c0c420897c91df17542e48169055d217e043823311de197c331810d063a26123a4c9a10b82172462e893700fe189432589a706d6035424383d90e721e2c3a4842707fe217c1ab8011064a26441fc88ff11bb038c058485f87fe198432f85330a522664200890f01ba00ac04383c908f911ce2e085c918a2311427d85290b4a317427985890c4a0ecc4d0893700fe11cc32589a701aa121c46e835910be021c62748dd9342269c1b583b30ba617241ff84270e921e2c39c83db11ba217c20d808701ba00aa46ec39906aa2f5c0068991073e2e3c46e447388e610b40158087081a217a239c3b30cc2197c1ac885f010e00ac218847298bf07f40b44c5d98b2315c32546d38f2a1b4a62dc4310055315e0738c568f0b1e743c285bc90bf26844cc83b511dd210642f884305e6210242fc2f505ee217a627c2c300551b363cb86cc927b1b1435c48b18dc6047a44ec45d1161212e294884b0b49113644e88a1089a221a43ac5f10f0f1e443c385bc90cf1e2c3a4484b988a315462885c90b82313c32582c309f617242e0864b057e00ac2528663046e055443a86630606212c43382f1027a24f2627cc4509f631542528c510a661624627847f086200ac036808b010e0eb41a289a111ba23bc4c883a1005a0d941ed804b0e6f1cdc362c7970d89313e4508c4509f6314462c8c4f126d31660748c57811a00aa62ac5290fb2314e27a85a098a314a427c85a0989f12144d04c4d8dd21ae2625c453102d312635d878b0e71311e11b802a988b14a42d046eb8f161baa07ec0eb005503ee07e800901f5310e1178c418af2084a61fc0c901ae101238cc2d30e32110261ec2b3055630ee04f8c3981ba030261bc25904ae3012608c65f0b06304238cc7190e3a1d5261ac65f0c3215ec34747438f221d0a39ac75b0e6930ce38e87188ed71e043b547118f4a1c4433cc6570cf216d41674c318052090a617cbfd0a6d1cbe3d3872e97d3125c5f44c2d8c1615a433b4c2b810e019a614c52f0bae1122613c349098930960c782c898470e141d34c2186f200aa5b0c66316be0bac5b0825704b2301a36dc7950db51af635e801c96bf198c29a81ad035e2d7a384c6e30f161c22386c7570e19307e2a885a08eeb158c33b451b8eea146a60ec5530f370e3c1c846b38d661e6a60dc3cd0b2130660d48536982f301429b467d8cae19f25edc023004e048a1a8c351024d2dae2bb8bb8886f198c5b542bd803a2f6c15e4433883e101211fc433004e10da11dc23f004208ea1c8c5770a6d0e361c8838d0029305632b860b0ad219e2263c497098d304e349868e98230c643474c0f86361a3a606c187030212f23b9c49f094605a235ac6b50ee6146a5dec553177a0774117816898171e743a74c07872a301a604c04701e6301e1c98014980b0e2c1c3801497072e0c3a74c03802203e2600c5dd17ff011c19780a700292fb65f687aa97fb1284251801497f7183433b4bf98ab619c257cc17f02f22be25fbcb630ef12fd62af8bb897e7195c33c4bf1893a17ec2aa84bc97df2f943d24bed8f221da25f5c197043607c25f4c349098d2f8604582408cff19fc5f081f097cf0f7c20146778cae19da5f2c7a70f311bf63c086fc97c7195c0cd830f03ea19fc5f0c6fd0f021eb25efc06b00d2002400f80c097bb0aec00e8bdb8e161af63bb86bc97b309542ee80a305592f5e192835484031324100816897ab0604098815097a7073c02a409b813a026c2ee4bd184960b925e7c62301812f362bc805b00aa154401e81ab0a6d2f2e12482ac979317e405b41278c42049a5e3c409081e1772576c0a7088a0fba574cae915da0db45734ae986de0dac5744bc581c600aa266c49f099a14da5e1c131029e05342ff8286978304c40a74bbf833e06840b44bbd830606040ee4bbb92560d7c49643bf877e2d6c1ab8325074d2d6e1b883a6877f0efc5ad4bb98cc6068c29b4bb781d60dec5d94bb58afa0e1429b4bb3830a00aa057c099015d2ec60bd82b6975f03dc07c82e3175b111c29b4bab81322ea607180ae974f067c2af8ba5871214da5d1c0e702412e861ba802a973f2bc42c58aea973b073c1214b9b814e02c25ccc099172f09f40574b9580aa015c2af81dc9727022409046e98f2e1ba25c8c0e702511c9e3ca8726971f022c02b4b8d8cba15542fd866c9717025c05a4b89803e10d25c3c3df083e100a5c2c7a70e212e0e35987a896d312542f8854716d12e06125828a8977127425d4b7f8c4617725bec661071211225bdc65d0ab60e2433985c508912de61bb864696ef03bc16a4b7584a217725b9c5ed0a960bdc3324b718cc6094417245098cae19ec33e85ab0a1219925b7c7a90e271e743894b6d848e0b3a5b5c25103520b925b4c13d09592d9e1bc850496cb17842a4866496c71e9c3d24b618892176c1754b5f88920fac5aec3ed0029049e24f857f02ce1352092c125003e049a5adc32b06b513fe00f8025048513f627e802909fd) (ReplayFast.packedGroup 6 0x341e1b5899c9a0b04bc0ae4749810e080c3a48c6e9a07198423b4c158a9617ac33246bb8c1630545f686ba8f4f0dc43d347478e8e340639f87aa99ff04bc09f41cb8396053a67ec5fb06820e9a67dc203010e08e25bfc66304a22dfa67cc0e5016d33de0d182e8995303a4654843499eb171c1754ce184a23382679c25905d533c6044805a99df02140344ced8afa14da675c03901f133a601f80f899cf15bc5f949ef821e27ba672c2510559333e1288317199e3342671c01f0481338618a8cdf83520bb266ec6050cf5336e0538cd987de003407c466d8aba0bf43364cbd8c2e32f266bc07b07b61cdc0264cd5813e03023cac79502d2002c07c4cd3832e07ca62bc2bf18ad334630e83170d1d333e29682ec997b17e465e467f8ade19fa666c13b0955332e1bd8506827b04f42f884aa99930c4c33d4cc586263312663c2f30f0533162b7867c98af092462b4cc38bfa19b23c4c61d0b061e22660c6070f0d32fe12981688f170c340cd878a997b0afc3254cbb833e14da0a5c14b051532e61c08571077932de16e85dc98e317fc6384cb5835e0baa659c421080932c60a584bc87af0db41eb4caf89ae1342656c73f0c5907ce031857103e52a260818107151110ce1ef843299570e1423a4c2f89ae12f2600c0f501e60b8c617468780460cfa341c6870d0630045dc4ca9804604a2653c24b050d329616d80fa83af075c29b4c8187be3202651c6cd0d6d32862ab8340993f0bec3394c9d8b0a14da172c1a305c911ce12585dc87af11cc1eb4c9b808201aa64cc1a31781325e01d8054992b05140ee4c9381ce00aa613c37f01de309a648c4d7068e133a647cbef0cc9323609a814c99170c941a94c8980c6280a643c1870a0d32160818a8c9907027c5e74c818842100a63fc5550bf619aa3abc7910c521d5c3c647858cae0c441238bf30f0a1ea263ec2b5050931ee01f80648edb03ac21c4767832614023a3c5e309b618aa39ac38107c61d9c3b68c0b0e6a1d1c22083bd021e101a63cc6b90de6056263bc1a905c931d612382d098e700fc03542278d721c141134c7182960a1262bc5f9050d314605e86d30d61310e01f8066984f066438c4c13848e0b52607c55b0cd52fae399875297cb156c3364be393f2042c4ed4155831205525cec5f50c912e660c8850096ef1794212862896cb1ae4382822895db108c3144a9d832214124b4c08700d11e9e19283568f3b108431447198cb61c6233fc6570cfd1e5e24e8c508f2b095454e47918c1e309a3c7c56f17c51e2e32d8b768f13197c60747838cb625a235dc4970d751e060c78c568eff18545f247778ace2faa3b8c65f18251dbe2048aec8ecb038c5cc475f81162e72169c65b05a512a624a84a8898b125c262467b8cae19ea3adc79d0ebd1afe3d386be8eaf1e9c3b247418f4e1d02376c7770dd91cee3bb876e8e071ddc38147238eee1cea38ec78b0e451bee38e86fa8e8f1d6c3a346dd8eb61b7228dc7810a351d363c0877e8e7f1e443c747258f221cfa38dc71b0e491cf638d87708e5b1c6c3a6472b8e361cf2390c71b0e551c163ab87048de71d5c37940078f2e001a377c7970e410e0e3ca83828d5f1e5435746c18f2a1bba2dec7890b791afe3c185bc87071cb41c1401d8d82007235cc6bf00391ade35c801c8d631adc00e40078d62001a3a7c31101de0b442dd865705a614642da851317e61ea43ce874f08810b3e32d82ce85ab196c16a42d18cb60b4232cc65516c9110632c84408957125425544ad892a12b2198c4a10661268632f89a090bf197c42f484b893e212a49ec551127904b632e812c9853067c6214201830608025e9c08b17a5303624e8c0c97f319745fc4bd18ada2fea5e0c66317a12dce0c08bc08d1f197c34742ed8cc60bb2224c661089119be32e866e8273128c09c44d5893e135225ec49d0979134e24f84d289a3127c26844cf893e133a172c66305c90b9e33182e685d3198c17442eb8cc60baa4dbc65516e512fe24e84be8ce7197433946718cba19c2336c65d0cd919ae32e866a836f198461441b3836e06cc4db46af8d5e001a637c0650082010c29b4c6d88c603ea635ca1d020a2aea196c35709420cb42ee41af8a6206bc0d685dd07d30f9c1f4801498d32ccc2438b3698cf0044004839698cb0cbc1cb800907dd318e195835498c3170c2e5864698b7010c03341f783f207dc1554c558a8e04f40dd4c51894614c40a881de94db0df41e583b88ca30b0c536464f8c9e16fc3284c4f9892124a626c0e902550cc61b98377066131262178c5a97bb2f743f94c4581be03743254be5885a106a54ec00f013e05a41594a6d858200aa4f8c9f114da043c54e4bdd88a2207a5b6cb630eb91c4632a8710934f033c5ee47a58f4e1e9460a45e98bd2150c332c6550cc9253e24f894e9343184442f49998c22304237cc7810df1264657d8a3f04ce2c824c2c48d025125a60cd8b6c929f13cc309884a928f055c10c81f0927b15dc2d247118cca2f9438847338f021cca3b0c5730b411bde3b087910ded24de29685a4921f05b44a748ff927a0072477c01d127a013a42fc5750d1d212e2b984d08ed31da43c887309083094415547638f021d8a3a4c65f0cc6080c18e46bb8ad21312329c78b0d760072252c3d908e7312400e412d88e617042e48c51188a13ec29485a518aa)) (q (ReplayFast.packedGroup 6 0x376e0718d309ba3127425083429b9f01dc03f88d69a6b1b3469a4dc5801202c26dfc27d1b75259e69082108447162c111443b86e63742134c43b04d2122c6df42698b861574134866a8c0f008400f82c884d309a421d82ff093e128434f86070e8e0d5c23283548e8f009c01482c88c0f0bfc134843b0d3e1a846e2882f0d2a172c2eb8607083602e44b346079b8a20bc15a849d093e259c6e78401101e202c40488130c0e1d1c6164dcf9bbe265a4b3cdc51bbe242c5c588fd87ee23f2451c4df114520be24e849f105e268a134c5c30aba19ac134848f0875259607080b684d310ec2e1855d1bc609a421d896512cd2eee27087d892cb127424f869f09fa2594417c82f17763772134c43b0aba09a46e78ddb0b86378e350866a9b9f373c21d85cb0b86378c32487de9bc71a7c3ef4de1813202d26efcddb105d09a66e7826913511e963e783350fb109a66e7893308760bfc35086950f4a09a241cc10312391e965c5890b0206247404c8bfd007e042447542698b96176424e849f11fa1eec134883904ce2f543ec87db0fc61f7429d84ab05561d7418587a49b9f10ec24e849f1b7e1a7c35084fc9b8b127424f81930a06009c1644dbb893a128c6dd4db9893a127c41184db104110ee21d87d696cb002402b488397aa347a3cbc44b0fa910ee6e2862505fe127424f855d087636e43cb8c4d0256009c01280e10a061274250834111062d944c583fb11f52d96313848112c5220e4ce8481134510ee6e286250aba373c21d88830c4a127c24e84fd1bb626a2441c527093a127c2d085a5046a0dec281443b9b9e371431282ff093a127c2ae888308762d946ef87da9bb7376c6ee4ddf89b61f626eec49d093e20cc26d882c9bb7127424f8bbb89be13844514b65890a267221dc49d093e0dec28180250326061c21d84111a3d220e312849d093e06c44968ddb1ba22eec44184fd0b3e140c2c48923004a05ac0c9808108762494208890101922d92441cddb093a12844998341125a14bc24e849f074e24a41ce888109b6220a6edc92d0a5e1274251802906f60ddc0a88933074e24a448f84a7073a22026e7cdd91b9e24c26ecc4850906266a6ebc49d094606340a84dd5846e16926e9c49d09420d026e8c49f094210341ab422383d2088a6e2c5c30aba19ac6e2869d0fbd373e240892c9b8b37143ef4839928623f41338964905f127424f882f1072373626c88349b8b170c2ae866b0d221f5c17f8dc49b97038c05b4dc58fc6371424e849f0fb61f743ec84d90a7615a46e689330c7e24c42408dca9b9b15a42428dcb9ade30b26e2cdb90b96170c3cb8dc5025636cc3264dc9893a12846e3c377068137163cb8c4c9b87208c26c88249b830a443244dbf8b8636f62ae866a9b77062c0a84db98f2e2e426dbc0991b6b00e45fe4db3893a127c01380250a011e5e010808d01121e5a6d8c5fb0ce536be2b1860517e532c62ff8cb097631ae43868bb09b5b037c2098373087136ae19283409b53272c1338a029b4f04c40a64da5811601526d1c2510c420ab26d0c4bf031a12ea6bbc5e31aed367e31786390bb9367604483ac9b3702346264cad995a1eaa336c5f50cd936662b984f30b4116a664786768b4f16a428e85a68f23125c3c84cd18aea33426cbc0db01812d7e2ed844516be0bb26cacbfd16e9364e2fa8691181d1d5e2b2849709be1d5a6c8c1450ef5363e2228b609163194c4584d8d8c2e2dd26c5c37d076d36262708628976b127c5da4b758cc62dd26c3c7ab0e7e18a26c2cbf30a260b3a3bec73f0ef91d86277876096f30d141bc8b789b071a846074d8189e219326bfc34917a21eb439983b69afb158c29f83d10b1935ee0cc82ce9af318842ee4c7d8f5a1eac3b1873f095618ac09d8c7c9aeb35d43d6477b84961dea46ec389074d1dee5c088dd05091d6e3ad877a9a1b34343d54d7789c212a2666c763199935d63a6858e9ae717b4179866497ef2fdc33b4d7181ca10d2658c559196135be5fb858c9adb35b406f80c108160a743184d6d8142028c318c63b0c6217726b5c1ef02b135a605180a10bb9359e01b808300aa015c69080651acb0e142c28d4a9a67021409043b181be34ca1d5c51d0a560eaa1d4c3b10a460ea26b1c257035a0baa368c0ad056e1c343684d6181c202c26afc1470ab212f26aec07f0e720f541d98d209ab71b040ac8d5983ce01926abc07b0d6114d62928535075935562ff84be84471ae438282229aa71e241204d518052009421a4ce3804a338a6a7c7890475353628e852b0759352e2af8cba9a93136419b4d47812e02c26a2c3630ca5350e310857f02ce13426a0c55d0bfa19ca158c17701921af2154c2b10b9e0aa269fc0d10122100405e40ff814a00e416e80fe9a7b02942ee4d3b8afa18842684d398492177269bc4b302a134d60568001009134ce20980c09a6302640584d2f85360a3c2ee4d2d896a0d02694cd290a6d34ae01c80569a5301040334d27828634960ae86c10dcd348e19287a709e20d0236dc25500291b0e36d86c29a4300dc04180669a3f17642e582ae9a3b196c68d86798a361c5c3d686789a3716c42dc8bf31a332dbc1674d178312054268ac18b029d344e30b82aa9a2302345c84d0f86d6121c03f84a49a1b1cfc31545b58b6a0b3a685c07300e22b22684c07f00ea27aa26ac62109a9) (q (ReplayFast.packedGroup 6 0x3b8e1c283ac829717fc0a54ba58aa22e92770c61f10953b7e3038ba29dbb009400f82389db72fd46954ed98346092c17c82ea99330be464c4ed787c20e042204c1b8aca306a66fc31919bd2e3e01d805683c72e3c01c81e29dab1afc3ae4ed38116016a768c51d0a560e9a737ce6f05d53b3e2b3858e8293052400a4437862a10da601c00d18053b360118ecb804e0482764c609084218b2763c18502d13b1606f80c09d8702340904ec1808e00e41d64ebf9a7a03e2197c32f07dd3af62ed82dd08913aee1078c2b042d3ae612b86fb05d9141628284bc9d6b10e406f80eb055136866d0802906f23ad275bcc0d02d13ad60a684bc9d6730141d64b678ad60d2439a84c6897f12f45b384be9d63021c1214e518bca39426d0c4bf1b4205326f4c1630029016601c80589aeb1ad43bc4ccd89c2178c29d8d751b5e08643d68ccd03b92e061258de901322e0468a82869bd3092c3bd814f004a062c6f44e5d8aa616924a3c5730b46251c4254c958342325261cc1671cba0acc155801118713abe0d48bc0808331cc035804105d53ab61c4855118013aae0d3816302713aa60b2813897eb0e245fa4ea78aa6068c0ee4d0d9a1a36ba6bac5630a7636bc2708d749cfb065c62a46998d321844347471983462dc22d9c19f0aa614da288c0ef0cfa19ec28985110b661c6272ec1271a860dd41a949b7936e2fbe5f78cc496d7154c1c78b6a9af715bc0318e5d17e51e8e12882ea8df7002c00780f885ef0bdc0cb821b136e315437d87a2991f323c5f942f1848e0bc46bd4cb58cc632d2600c663180109c62998e7c81c7038c13846d1819e1b423abc60f0ead33f62ad8cfc9a1f035468741af8cc606ba71ec1731c7935e63b98d789c9b18147264d7f8ada35fa68dc50f1a352f0e0c08bc29c23033c70844c9830e1322026c07500993a9624781249cb30e4c72c4df382da37ca691c3791a453a8e17b87b29d430ddc21c4e85831a3a12738c2fb1ce134de0c68d369c33062c70c4e2581b2389267fc16d19fd35de29d8d76972f038c5cb47918ad61e423b0c54d0ec1072e0c481ca9a1701d46854d098102342262fc18318bd1dc62ba87708edf0ca43b7475f831e1d7a74fc69f1ce5384e01b8e129d3b03846984dab86e236aa645c371191504b6290812c97af0dc45eb4e7d9a7a011c080424f849e39f2661c2ff19853a6e30e868e9d33018c2b8831317e61eb437e873303ea14641de4e9786f610f274ac5cd089103f60c780fc9b97038c6e54e47867a391c1a04e9386d602043584e918ab619ca6e5cdcb04fd3a3e014802304813a3606586529d1700a401182390af2090a0a0c12f02813a262fb84bc9d0f16141e44e85896a0542741c5530b453a060458e529053021c63d481f864e0cf2381c7030dc92056414881508b2207a73fc047008a14da73ec24d002939ee2bb83850aa214da73cc0f3002911ce33184729cef07ec73ac08718dd39ce2fa8c0e842b17142e6864a841b0854296820c9b6315546d84e71978217f4737c5250ce539b63d8867c9cd717b42d44e6988920f9423d4e678626018c4e44e4b9c960e9a732c1470271398e65083ac9cbb397408c4e61810a310a72fce0919aa112272ec6dd0f5d396e07080b11a6202742244e59801a00441f580f70891395e2e382ac9cab0224729c03900a920a622588289ca3183c21087569c9f14f46b94e4d8bc216a2725c55f00aa0ea2414c45310511d2e35e874b084d15f61a9857d06ad34f60538d3c9c9300b47244e3d83de38f2724c06f0095391e2ab84bc9c8b0dcc0154e43891e04a2720c721003938fe23f81229c7b130c0af4e2f86e603a4206848d08693816017807b11fe38ba0f2c2671c09076e0ed852503c938ee1ff80bc9c7300446964d4181d235026bcc00f02d209546bc44c9899205a42bc85049c4303ac7104e3786f20d0271ac0eb0c8a0dec21c4e3381120152718c377086938be03d839f009538b6017804a9c5735a4060429d853a0a942ee49a18d2e2682714c37306a5389e01b808300ad389604b80c09c470a5414685dc9c43064c1644e038132380a5e4cbc9016109fe04d80b084df09fc13785dc9a6b1b1469a4e1f803e008c21e4e1d864e0cfa70dc0b317932f2404d4e1984de0542140c1930a0509c60598271050217722bec57d09a12eae13c8baa807700ec01e85369c2f104470a4d2d86f234b26d3c1811b4d0136016839f009937562a98dd49c2b037c66a4e13810601526a0c0890055227617f8d40889b384c22684591139384e229844c97bb2f74103c45308ba1f9a0fdc1fb040e14da708c09304ce02b2707c4b317a9383606f84110181382e35c870d056d382620a80a30181381e1e08c5a9c0b05dc15b4e0381ca02c2700c3c506a52e260118b889bff064c0c584bc9bfb0f146214dfb86e20f146454df986ce1af26e5c2811b952e3e0ee8b8f03c5013e03b804e9b8700fc5fe48219b862082473c07111cd37de2c5892c9beb0afc6dd4ddd9a8e24024a1c265019e02b245dc4d9117524e66ee898d06ca2672487c939121e250a6f9c26b19fd37c62cf84fc91f7035406688fa9bdf020c01b80649bdb01dc6f5c02f0091345e24e84a31a2d37a605882869bcf0a1c1568d4781b2351a6f2c0db1a3d378e044812a84d315742e182690ce524e60bc8173127137761b683691311) (ReplayFast.packedGroup 6 0x16fc20288710ae6117c201886a880b1f747a985731d5909ee2fc860508a6001419187d70bfe171c202879f0f5617a433b82ef0ada15bc13d846110a231dc434427b90da09ec42944058bf2181419187d70bfa10147a48f6c800b17e430285ff000a01842f4879916c60c4433d42b781a6047c38482b6800b001403082f50f6510162fc842107be1012002c5fd0fc206c42fc86050bfe12542fe85c30a86114c37f8589062219ec22e87ad0f561d8c39f8f6d0f9e16f47a587b509ae136c2718f3d000a1f6a37fc3110bf218142ff867b1a361f7233fc55f074d0e0e3028bfb1a02330a191c45900c317f43f0405f868e3a62002c19b062617e430285ff04b6177c2df85731096133c0ab83470cfe1e3c74c806100be08a438086ff0dd60e0c00283231e7d3bee306880e8cfb118444d45b586220b4a289c67d0cf6144c2da4c0183363bea16ac2d5088119e628185a687a7195c2b6837d0cf1087e10f83d30b2117e62fc87de974b158c33e479d89b21e4225ec60f09790b8e2bc8ba484f70c5421b827b0f39078e1718c0103c60514604479d8b8e16fc3ce459b8b3614da756cead16f93dbe71b85a68bff17fc3ec4bcb882208fa202c5df0b7e1d0c39f8405179618b268dc7ad0f561d8c39f8d1a90af15942b38856915b1a6c77b88ac9edb1f847b5c4530fa93da627a85a684bf097c5fd4d1b8c0a346a7b3c6150c9935be2b18d6f0ee9040601f81009ecb181433b4f638d3a19aa7b0c1cf1d013d7e2fa866a9ebb18f420585dc9eb703840574f598aa2168a794c0091bdb007c0594c9d8352327247fc8ff1bd93bd62a885a48a230c442884eb9893a3ca260cc66318312b1e32e8ac69d5306b475c4ba58cc22e92277c54d09dd38663068f3698fb127477a44c78c16131a2a3c2531d5104f62a3813c826b04d470c46838cc61a0a2f1c5e318f93c4630c8f109eaf0eb41d48d4d070e38dc60f4f5580c6286a456c6950d3622b2443c459110d3d4e3f08f5188ba1f3a7a7c4570f9d291e1fa8a468efb14ec2708cc30efa16362b283cf0b19306e29f8c1a9e9b153c35086709e972ddc3ad87d71e93117c3e94f47864a0cfa7a2c3cf0b213d0e2b1858c974f198424f857f174d362e1e58d8a89df15cc2774f418a92150c3f54f3f827e12b279ec65b0ade066c28d4d898bfa19ba661c5e31b1122be1e783d1115d32ee32e8cba8e9f157466145118e9e2dbc2884f3b8af2084279cc2cb06013cde2b68bf29e6b020435b41cd837e073429b4cd38436334a19cc557180a005419c83a69e67018c65c4f31834608e20a4c5ff029132ee2c28cba9a37179468d4f2f8ae6100a3bdc24b051602643bd43f387e636ba796cd2107592fee302877497072e0c5fd4f2b8ac62fea794c49f09fa26a262acb73055d1bde29d821b027a1bdc62a4f0386220bc23c3c5730c42100a1fec42107be1794392873f07fa3c0c3ad46b587ca2dfa255ce7f01ed097e270853b0c0a17943d687ab07e61d8c39f84ab04be18aa1f9c4e1092a181432b85e50f5a1eac3b1873f07e61e1a2b8c57106fa1ad277dc3811df53c9e347858108e93c9630e885e9e470ff40bf80bb0da13c8629681e09e3f15bc7264ce78aa6077a2b4c55303c1131e2b484c699230c3c67348c989c223225d8c17b1761100e304842107be1d0c39f840319221d6a6d0c30d00c628426c2c2f5182914160a68da10a093556042806692cf060c11e46db84a61b6a0cfc2690aba19840cf8d550af208bc65d81dd03c236145ea89669b0b09a433085fb028e177412a8c069aef3b4c2d24caf8a9e1a4c335427384e61772563c5fd1a7127f65638a77021227f25b6cdaf16da32ba55cc5770b45145e32b8516834f06dc0d3844895272bbc54981031571323e2b1853d191d346e2708d7707ea18a22dec6610af22e9a28bc5170b7a1e1c61987ab1b09145e28b8d1a983315e460c4f1d966e2cb41fc8a3e8b6715e42d94f1b830608e278cc5fd181d0b7e16f853689df13bc2d141a787d60fb40d385369e2f15447714bcb81722f2a78ac2fd0e312f2e15a8bca9e270a146e5828a85cb094418b82fd05c91d5674b837b0ea93c462bd84ce997715741348cba867b0ddc1a2414982920cf2659c3df1965058e75d81631811083e0d48579045e198418a8ce1041e03d4079816317fa30242d94f0f8262077a786c5511e170e241d644a98c520fd42544cc1892e33020d7c623035d3c2606e8c249d7b185c2fc82bf0c990ba617682e904960c2212cc1a905da0ba412b8259180e3af2783c36d0ca53c162e284489b2b03cc2228d949e07135c19984ba9e03184c2674eff8b8e173c3264efd8aae3a2277dc5710a350fce31483f31aed3be622f880c9def114c40d4ef58bfe11ca39bc73707a93bce09881689de3155c25d4eef8e721c7419b4eed81de3b5a755c5650b1d06ae1298eaa834f06ac0d380149dd734f407b49478c42251a774c54709513b9e1f285dc8eb717943ad44d38c42134a764c5e51d9135562c2838f0a6d32be19a8d768f3b059c155475b8c121e723aac0250a0d1d462b284e10a760cd41e68d770eb616320f8c6fd0e9a07c42c78157195d1cd626b8cb089a315ec30c84d085ab196c3a887550f0e30cc28b82d4897b0d2439a879087370e6c2c8433d9aaa0cf425e4ee5801a004407b4cb38c1232ca19ec3790679)))) (q (q (ReplayFast.packedGroup 6 0x8c00f83b31a1e0f644c5847f131e190c21e4227931204a40ac8226825304a44c740e781ce084c4a9806f0dd202f44a5815f0d8a09dc5c988d284ef0894024802d11ca02145d14225893a128c0d881b51a2a24fa109cf9b04262394086897f1f3a0a4c482421380de1ba405e894b02be1b34109893f030a24a40668225006e2ff40478f8512de09ac0564225817a252c03786e902be084c0ac81851252033436288d3044a06c47b9804e844b24fc0b68087031e08e40f38c788427063c03786c5093a128c6dd814f0396096c0d888d31a6a37ac06289171a3224120c2c0e71d85057e4c4849d0946020403a807b12a623944698f8503963e1c4b7893f036237ca05ec159131206143b980bd010201d44a981ff11c902f605e8297120a03140c28773052225fc29385310d7a1b5c7cc85d10426042c494898f010a390a05ec1850ee60a444bf8297120a02f436c870502be254c0ff8f9682bf06143b981e7093a127c251817502fa24fc4c68df5029e13f40d88589044902f6148897f052e24140c287730a4e14c47cc89530426042c088817d1252245c4c680851bfa261c5db8d3f131501be29385310daa01bc0c2829705223e643b9890502b225fc4a98213018a02440858111017a24a448b83ff010a37f44c48987010234fc35b898b02fa38d44c6415986ba127424f898906d624e44c58645050104a624e849f0b12162c4c6864109f901be4a58129052625fc378849d093e01bc00c80cd01a224a44c58e2f1c1a261c0048159131a19141bd828082b338f426188e502be02146ac406f852625fc378849d09461d9c6f88f49131a25147ca8159025e24fc6dd818b029e09dc64c896f059a2394039806f1e690b3624f84a11a32245c166886f0986261c1e2841906b505666b5815d02b2239426181e700d20f144c34f498ece0a4c4bf80dd0de2064c7a4893f025e35ac0ac88e503ce019401b802b11a60d747c986b69e93064c24e84a300560d744c486b700f6020479ac8d30396254a6f8c16f02e6254c6f8898c8ecf037424e849f00463cd40b6816f02e624fc4a9898d1e921d9a79ac06d0046127424f86b7128a2634140864513160dac4c4412992961b542e585d9120a0acc0628091017a0ffc7ce895302de17447c78f350252239408489288ba3031404880bd07fe172c2ec85d1093e170c01380eb065a262c69f89869f1f172c2ec85d1093e170c011806d065a3e4435b4f35825224a403e81030d6e245c4c48dfd1f1d04a6094848d131626241b58f349f3b3e744728087040631ec48b8103174624a27cec1091f3724a4073808d0252123c4c74f99831e0a443b9829703fe25fc4828f97822a23927cac1730d6d37c624e849f131e19046f84de582ae3b0c15a8de49f2701ec4c44c79927e04bc63c4f9193123e3e1af89869f1b136c4c6494586ba25141b18f3f9e7e261a68bc5d90b8637dc1438d169f17189424e849f1be2263a7c4c1cf04753e1e01b8da49f0b00dc5e94f7f9efe3e0e081810511bd346e2e5849d093e170c68d86489f0300940904f7f9202043c4704f7d8946128401f809900293dee7bc89929eef3ddc4954d079a0e0dbc1b6899a9a0f341c4d14f79933a130c4a64f779242130c499494586d20dbc4c544a79352263c25389449eeb12742518dc29ee7234c1d089889ee3233c49181b5123d3d960c381689217027c6da48399072242a114c17b00fa08a27a5c4111c493d2624e84a30312311c0a74233846600aa79fc49f0942104c1ab4d1f8b96176424f84a3055a317c68f4f3d84ce1b42789c17711610ade03e82b69dcf03544584ead893a128471b49598b16256274cc5cb0bb2080c0ff82aa9bef127425181c91b8706240a74d91926637dc4914d7f8a5e127428f84a11af70eb41a148ff9252234c48b8077019a23fa68dc64b06f62e6268cc09f1b8534063258cf586f6140237bc1970ded131e6168bed098d1aee26c86ba99e71e5c3eb4165802605941aa4c81861210da5aac48509062d5263bc3230c5931c627c84fb005531be1be8d7e985f15b47b24af198d62bc2600c4f31e01094e12985dc97e72ff433080050bba0fac6c8801497d307ec6374b2b862635ea576c55d0ce52b3e17a8199061e16ae2b785aa94fb157417e81a319ea19ca51ec6930f11212e3068bf28e23183c42545af87be183428b44d582ca13520a4c3eb07da148c0a445ab8e2216ac2d78d188b572fcc2d58710915314f4332488f831a053a436c03b17a5214e5028ad1021229fa428ca8302122822425c56b17d1163e3348c2f0b1d1e3e0c382a88f1702d46f08cf282970be476c824b0296376c63841e385f2078a3a9c6611dcd1c5e2c486aa84f700147894149872a0e240a4400584f60012030c44b0fad001603084590fae0014384c4630fa91c0651e83fb16551bfe27084db115117fe5018a7d02122b3a2ddc65b0b7517f6229888e8bf315d460f45df87c603bc22045bb81de0e0460087170ea61e2c2dd844083c7078c76c44e38c122bb2267c55111b9001600287e283c7078c64c44a98c123202202c4630fad0c8e21287d6800b0014030427b8bfa10fc7b64005800a1f6c2fc85ff0a8618142ef84db185a1eb43d587630e7e12a202fc5731dc2133c0ab805e800b17e430285ff000a0c8c3eb85fd04f60c2c33d8d1b0f563db42fc85fd0b8a) (ReplayFast.packedGroup 6 0x22c21adc183052e040c46f4179923a246c48980d502f222c2113c12b044e0d6c48e42278256089c1adcebd1bbd089e25184a1044e025c1088015006e23aa0acc12b004e172c25184a10b8619341ad8159067e377c04b891d002a00dc08288ea82b3000429385d9093a147c25185c30b46072c1428bd3001205621adc223016d0cfe6ef82279072009a111c2230001084e06a80c7121108460828026824305ac3b9890e80bb01fc473402780020484013805d0446390a0afc5fd1021017624e84a100460172095cead0001009e0138001093a12844708e37126604ac48f8179125a0db41098dc9126208444918d9102be020411386eb1d1a240404b8bfd006e3dc414b892100de33fa113c0810e723724498848107b60e641d08e27119d0846109892d09461284108807b119e00dc00a80971a3e084c25084a3125a084403d88cf006e005404b89011b9224c40c180870b96175c24f818f178a0dc44958f770836100444942118256060c1098933125a0db448f817904221ae43798921126605e424e8dab1eee3412108cdc91262032c6ee415f924a24cc2e585c3083a189c326815e825724cc095892502fe24b41b685cb093a128c25085c31b9224c432680d70c4e057c0e58f75119e06c41a1807b073223ba0afc5270a3e36442d188aa825736fc1094121804e24d4090800080bb017419f412191da088c699405d8a5e147c6ce40278002149c24e849f0942009c1d98bd700ba0d0c71b8dc9024208442478c1f18c2377a090c99d076a265a02ec49f07662f5c49583b51259009e000802700ba12746d5892a80bb127425080011c6e0174293852f093a147c24f812101c2089c1e489970ffe1ff426c84db1002200c2d0812b0b45048602e85270a5e089c1e4899702be0224293849d0a3e127c11187ff0ffa136426d8801100604842d0415f80ba089c47b89970a5e149c1e4815f00ea1274250835b067e0ddc4ca80d106da127424f87ff0ffa136426e8bdb08fe12921adc8d502be0db4297852700ba0f2403a849d093e0e647248dc90ffe1ff4363899509ba0344329415f893a36ac4c9402780ba00042e585270a5e127428f849f0b860d1c013892d1d5a0f244ce8dc90ffe1ff426c84db1002200c2d0864d0d4634442d1412b811a0486351812a804f0d7c0008027024214bc1a3852700ba0f24000849d0a3e127c25087fd0ffe057c1d6833f0fca0de41bb83a111b6236426c84db0902200440187fb0d4616820afc001044614bc1a3852700ba0f240af835b06ae1fea1adc0891c7d0d5e2eb852f08921fe424f87ff093a1ff425083431c6e247422984db100a3a7c401415f811214bc1a3852700ba0f2400085cb0bae39544858d2b04d220141ab8ead08361fdc22c87fb02be123c60f840118c220ba1abcdc90001048648881211b6e084e6e488f107ee24c2090c0750a5e127428f84a1075a233c19f802d0742012c1bb86c912621cac24083d4804f14bc1a3852700ba0f2410983a10bae0e6429780ed08920d5c24e84a1067e009c011880504d2016c09088ce86af11543fc4213868e14bc293805d07923724297851f04260eb43f24213842601747bf893107ee351c47842cd8112089213bc9a912b2267a113c49d1b5508962468c4c8447009c6e9421381123b2c6e94211893a00042508bdb0681079606d8cd482bf123c6bf8db5013e24320accdd3004e02c2000c00111ea351c482815902be24a20acc51f0a5e0e9c0ac800111ea170c72d8bdd091e19aa0afc00111ea040c08489171efa23920acc9890fae12140928928827f12143f440ab8a5e147c1d3406f84b62e2a024c0091ac1000e6e28054800300040378961015605ec0bb89531a2e24fa000c98900de25840678001120a024402488d3027e02b400180811a3e254a09fc06f12c21274251825b04ce099449f896f03aa054a024c001120a02444c4806f12c2033c24e807b000602b412d8267110624fa001c091131201bc4b080cf093e128436586cf0da61af41ae835f130e38ec1ab4001931201bc4b080cf0156176424f85c302b2057c38586cf03ca1adc3748001127e0a241338e11015a245c0478003027e050c6da88d3036a254c3e382b91f163e32000c98903ca05640378961019e084c47286b70d8a057c36780ab0a4e14c424e851f0946128468b89530446096c056808f0002024c00a89170072234c02481b1111e2dcc4c685a3129608442c581e90f6d088e03780ab1a2e254c4b080cf093a128c5ea8dd702a6252c4c681b10445084e4c481e502be1b3c0ac806f12c2033c24e84a30426254c112893f1a32245c04980ad04b609945ea8dd702a625bc4a5898d036207547ca88d30d8a04a2112c15f0d9e01bc4b08e111a32245a109c06f12c202ac68b893f1c22245c74c882883cb01bc4b0806d010201d403d807f12a6239446989291bca00dc4a581ff00c9057e4c486ed03ca020403a815f12a623944a58183830607fc3b941e5931205640378961019e1af20acc35d06d60d7c79f898a825300bc03c804881cf033c0f240bd840631ea037c06f0dd202f44a5815f0426254c0b780e71252033411381e703d223946f7812901ce02f44a5821312a605bc0ac88d3044a23fa094c21312a602f44a5806f0dd2057c0b780e7125203344c48159044e07a447281e70252194c39c8c7b18e6)) (q (ReplayFast.packedGroup 6 0x1fa641287e9079a1fea480c09118a123fe5538ab70b162aea47eca4304ce2c9247dc00504960bec73748f9800a0afc32448f782f622c2169c19b061e0b4a47ac5f50d222f92478c249057e0a222d7c09901f10d462f28c76842f17cc12385ae82cf15fc0d4831502ce33841a88ebb007e085a42fc61110be30d46808648831b06340c9828889bb091c26e48ed83423992475c54f0aea1a4c2d0451b81263cf21cdc53f0e9a0e6c28d42cf85e60b3a474cb6317f5058e0d48ce1062a058a473c69f18fd239624e85f70bb92386124828491bf0624142426b8bee1922130c49504d6098476a84ac91b3060477948d584363b3a469c6110c95233e27a8cb0915b00e407b48938f222fb45e8488f8d9e02b2441c6630cc203ea0dac9bb036a2bea43ac2db06090e5e02383968e231c445f68e1890af2f8c08a810d14e920e630a8f5c8f6f001441c413f874204fa022c0450f6d174e2e981ca90ab198c64e42138626084a091c0db024512f62b584bc815b0314056484f8126250a108c087042109fe0ff827e86a30c541a848418ac6215a41ec005194d11ce0028472850b0014142428b800a0a2a143c005050d180600286008b83001469b40e38b82170c2e285bf01c5178e00285e2907309246f34837800a2e02418ce7f175d20be2a88f569053188461c477b800a1dea413c6051a1909c6297827090470dec0c88c58815b02440564821865238da40ec819065b132c1964819800a383a013c07f004d20465ba8eea807715dc2a883890cc211ac78b83a7066600046b3803b07921e9c6d584ef17a636c2167c6b30e26091c6b9850d059d1d1617e8db0880f0f8c2038cb90e661d12407c2fb086d20262ad8bb482c703d4295838f02c5201e2fa8672900b147429183c88fff043408a8a6e8ff30bec6d847f781aa034c31647c79ace0f223dbc1ad1cf11ec61e383c10a6d0a2600282888ee702145c8476981ba3824697476792d20f1c73a44d597b2305a22ac83d0fe2115440e42819d461eea137c18b0bba09bc69b84b30a0e0a042b984d48c6b03940598005172e0ddc21c8e350c6a391c19480e285830b0468944c58c1215941a484df076f13143b483b6842b173432382150326324a3a5c2a9197e0ab20e5c0e503951cde15f800504a2315c14482f916e51c162a08197043606ea0a8c55d03b6078409981508ddb1a8c2d346eb93da2af40f48ac48dcf00ac07e81910c9115c61568c5f055d07b64fb81e9158507ae29f81eb03da306c2b887788db3086c73e46d7821a045453246d58c3a0c5c42046d3929e13cc30b86971b8226820dccb13137206e457b46cd84a20aca365cdbd060117f661987b1174916ae18785aa8bb315cc60045ab833616aa2ebc30f198d144e5c28b630622144a2e8c7ad0e9a3d0a1d7c54f075d14c630b8d43024e059c32283b1055d13b62b1853d0b510d46670825106a2059c3108c3c89bb125443a44c3953627bc53544a38d221e2220cc34917cd0f6652583fb168d0ebe34e8f5e86b71a7c7af43578c4600141248752867f0cd45b442b79c920ed439b427f810e259a113c3711e8d088e42a82138622213a0e5ccf9000a09fa0c1c17b056d05e60e78308825f14bc28f83ae80bb373c0bc807f00da01747c28037030625d44a6812f0396246410881071301072e251849d039625046db88f91be606c4740412f80fe128c0bc849d0396250402e8183129a04bc01b801700da356c3734211840601920bcc07d00fe25520acc07d023d009e1af86bc800300046e48026817b021c05e412b8d6e1b147164121810e310a054c1931841009e000849d0942147c013852f1af5009e0138001015201fc03e805d13362554756812107ee23e2090ce1304d2060c29785d7093a127c7be84491b563dec11340a98256056405488fd134502a624e80010bae05646d58dd31ba20e6401388fb0256341c6ec811d0a5e127c0908449015202e419f84930422088c11384db09b222b43f18c2d0c161eac3a1817904260f7c203421384261a8c40e84531079089e41b8453103105e66ec85d70a5e112419f811d02f21194113433f893a147c24f85c3102a36e44138f631041089e2eb852f0892376408e849d0926348410882270446137426d874a844f246c08288e88447312c41842118b861a7c6c18dde82f3124c24e88090422136c34f880e8153175c2978027000204ac0ac8dd10732170c6e9849d1b56048422488fb1a0e37642e585270bb2147c25184a10152106c00a80370792088c19f817902be201c113866a867f175c2978449004e376408e849f0b86208c40c849308a620dc113c69f1b060cfa0bcc001004e12741a487fb0ffa0d5c26e8d4502f1048601185d71bb204742e5890b1ca6106c13482110242088e4ca83f711ed04860118e5304d2242c47d8d070a4e176424e851f0946170c11185a30242072c7b0862505161d1c68f4223893a127c41087db04270d2410984d910621ff42298461102d084e41d880108c23bda090c5270a62127428f849f094616242d181cb1ec208bc5de8121003a1cac39e83db1ef213b2108c49d093e057c4058809100e136426d84931df21a8c4074159844634c41118159016d05e60818f83120e389c1cc8d5c82b305646df812b1a0e009c6ec822702f208446a382128423149c28f85a31b7e009c108835b121e) (q (ReplayFast.packedGroup 6 0x277c48e824108d2287c690848d13c2162450380df00561e241bd83771d1e2bc450c858b14ad290e2c58b44943f030412083a906ee11a44f989f713be019c50f4a278752156c63f83ad070e0d0250fc43901be09042468a0793c2268a4f9c24101823a7c4f8c4631ed927961c48caa93af0e14743424193c21e244f0823f018239cc4eb8def102a03044f08d510b122e241208c4d16fa171452189a293af08fc0608d93018220544c5cb7d07523c2c1f58377194123262af8f5f102901ce464807284f327cc13c8105131509e64f2810313ad090e7118648818303044f0858913e22e3433887fb0aba24744ef824304f127c651689e1018208fc3fd893093ab2a04503810f1555265e101896891ff289447f8103132e26a42c58a9493931e244e448e791ce2acc0858a6091cf041c64244d191ce28e2060c0c109a216244f089df123a354a453c3c117d11346060823f08c62f7406089e118fe09e64f08589123a332c11f848d144a11a44ef82791c1a36b43c480651e22228c6354279944a09e44d188a700d2082426848a7914e23fa13cc2791449239e527858b149122fe0828a14914f040c4518a9484f323fc45388bf020e162c59e40c18182278430888e70cbe16244ea86110cbe072c68d8279144d27567af851f0395239e06088e708c618444f0865f01ca2f2428f8f5f17b9239e060861113c2197c6a88a4b039503064f08a1f08d2123452885f51ebe147c06088e6926b27c449a810502062752473c6110bea239c5bc8a5294af28e41fd8b1694a7268c69081b50f9d28ae0e78ed29433289447f81051431268e4d18a2b13d204245304a51943e28b62318bdc943f27842c48d511712354c5c4861113c228b42378d51089a17d47af8c7f1486157450f4a4b8b12127c24e8cf504ed290e4f080df018200ac1bd8276945b11d465481b7110e17d406083cb13c2265a515c1050206276a486c90d1456041408189d0945727ac0878a648dcf021c3734a1f943e333c1804a1f857e287a4f9ca6f13e6043c54f45018b120c241838c7d08e6092c24f8500935326a4553450184ee06342804a27999e0c12174c2e9060d28965cf8aca94470c2417548bf917e2ac40818a8a943f23c41248c5493ff372405549f7875200341c58e6293df0b6c18349ed8f66086c3da48b584920a1a450cda7191a0aaa3e3c385116a37246d587c6910f228443fc88710fd228622b845d1141278e34484c293c3122c11f86911261207e1bb881e923b00a448e49df8046007c21c491d804a10e2482c3770652391a060c0df018106460c88904917f041c0858a5e887710ec48e48b580a2014c72542bd81a60af20e9c1c303a614da457c8af117e22bc1e688b48183197c060861d1ad126d6725805692c3147479048b789c2137c45b47e992c226d2255c65f1a7a12aa1e5c5890fd20f2c1e787e4899b0dcc1ac41d7838a075a195c65f09a23c4419584cc93bb157c1d6438d871a0f224ecc31719c923f647e8afc915317b445449d39c0e34a24e2c10b0212283a4dac9b51442032451648a7914e041c0818a76914f2a940858a529147271445188a6939b162424f84fd1b2124fe4fb8a73022a2b7a261c93f0985272630e874a938b13846e649c382222a6249ac9e3021229623ffc9d70ffe2a1a464c07d1191130e261893513ba0454528407380e623224b0c0cd12c101ce040807286a705dc0bf8af486570cac1a949c18dd2050a4dfca01154e043c53c49bd959628040848a7893532b2c0818a7890af215c50a8ae102122a324cac9a91329227e52e810b155d21be437889e936b033c06680c514cd26a64d48105020627024d4ca21021e271249fc935127e043408589cc9337266c4f949a3954627e40878a7491f3185c47c499b8ffe2b6a4bfca1902122a424b0c0d3018e288a041c083005523266858d0913fd21be26f88c890d725fc4b089c090d306240c782888f2321bc434879110d514ce2428b1a8a43148429983ac932f2adc57581031521261e0668986932b270c5158109143d01ce03989f2931f0d7c5a8498d86e200aa4c5c10914b5259e03e896693132a540848a1c930f03440628a709303031c06a8a2692ff04240868a2492eb042c4ec496f82120434545496780e627e24b0c10b1391256627288b08bab154461144bb8bee12ea2e4c5d50b920ab2074c0e91c61255632f85290a42197435386a90c7e168a4a9c3651c09253e32f8d02929b1a243534275800a09d42ee494b929625340be816f160d25364a58b0102e62c3a4a5c17102fe05ec5814945961205bc588494381a63c4a4a0c17f1e0d06be12881ae927f295c54d810913c124d649a8113020e04444e749358986041408189d28cdf1f2407787d48373049434886110bea19ac337851d0aba1a64246864b057e06e20dac1b507420e744de41b9862e0c020dacb45074626fa0d9c1b9036606d2498c7d7125711643f0492985fa2fe2492c49d0ab214da139c00504e5248e2a58ace92430264675491f81961004213491d8a5e149c1e440658012019248dc3651dde0f5248cc13104020de425a8b73039a301470e49179ad2365a489c0e9086924460028c9e921f1bf4669490d93be2a5c0848a5292172b8c1d189b4921327cc55f81e91591241e28f866a920b021c0154825830e00aa3fdc5f50cdd0f2e1e883cb1001) (ReplayFast.packedGroup 6 0x35241a6450188da1aa202cc41100b113461f28b7c896b217c1d44059896a049402c858f01ca34c474b88fe896b12d444384b500b2163c63f8589067a1d5426888b6896b01642c781251c3e18d41f2846b16fa0e24621840f0a020dec25a4501824a187c21e850101d62774181858110ad18d602c858f024a205430fc58918fe1d5451287d7090a2d5c5dd87de8b1f163c02c85890d5a09a4092849f093a13f470f89ff139a016c09fc8a3027d163e2c780590b1211b4355461b8db60ab22e9c1250c6e1ab417486690ba5163e02c858f0c3604942c486370d5a19a4344847108120ba42e9ce1f0cbe2f2c34289d30985163e02c87168ad7372431a426b86be09aa290c361123d147e2a088d4876f183c5b3438781121b2a181c0a506050d4e30e89d8863305ec1a942e18c8a3882166c0cd130105060b68140856f17342e941f18ace07c213bc2e10d0509b62fd858e80bf187c02f412b8ad60eda03bc077025509ae03d82b6834f19840d3424181ea36520dbc9fd0dae274408589ea81ff2be40ba8afc80b30164322864304ee03fc31e8615036e19841f28753048214845be888684831914321824104da18f413b8253117209ca120c3891316277412041b7902a03fe30a80590c7a190c483865d081217741368d8d04e5016630a80591c0603fc33081b7039503fe30a805901fe205432e8907039503fe02c89550c2a072c70181b719e5016613586150812104402c80ff0cc211ac6908319070e221c16689ff0a4218ec25a43878bea241c290431996fa11242918f5f110d03fe02c840904d6185418c80ff0a3e205218cc61504d610342088059102a0b3473985f51ebe31fc7138b79100a294a02cc58900b21aa4236881480b325542c48637081209ac166861506320e1c29089ff04d20162290c5dd1a7a0c0a1c3c46b1a4210442048b7d04f30f2c13c43198d2225542c4863708221034204826b0c2a11e418c80ff10a210ec5e343198d220c643e382cd1c4e09e218cc2cd12aa162431b89ff0bba094423c885113ae236a129c449103e094a135c26b10fd0ba645c80fa84d71854215858904d60f94785846d0ab6157c174426b824a1854215858904d60e1477189dd08e210242ad82e98d521402135c877075214844ff861508560ba446485010612176c135828885d321dc290842b13ee27fc30a85890c6e3afc216890b070e1624354842b13ee25fc0358cdf063230dc174438787520c1c18289dd19620e1c6e348779ce61a4423c422388d62052109c22304260c3443b493f927e25bc4ba49898f9217f618885fd05a125fe2c486a90822278a46dc31d098504fe4ce813f11b5241e2e18906921718fc74b48f588ae1f5a336c2db0cd9147e32e8b9d1ebe147c31848bb84920c0231bc6670c6e1ab245cc663196d22de5a58a43162d21fe7a787d690eb112c3f3485f98fe0ddc513833c89a30fec26842e993ba14d4174476f916e1dba428cd211bde389c7098385197511d623a890a845708b4115802a8b232fdc2c848378a76150442347c78f9e0f443eb478f801604dc5ca476f917622e2365cb651ac11a661bd8a9c8d17171c157466d860e0c140ea82888b03075414488748aaf01d40408a008a4f00341a043cd80f201ec58d42738d960c12135c2730652371c696826a82030f343e840c18202380c060447587420e744d942dd90a22b5a080c2dd018231b4080433194f2042c58a42dd862e0404060848d08d2385c4f088570f1231ca080c23f0182040423180fb01820b7401c810108c6184432f84750c7a0cc44ff8ebe896b28944c489bd0b1625fa23ac0c11c2e18444ec433193c20304080846305ba01643368bdc85bb040416e89e10a3a3d7c6a68a2c85bb0404060846313e61a62121c20918e5090616e8a18820303041208b891ca609040608611020218ec32f858906f610d46d98d3d171235444f082430d1a00e44568edb01f1090e01c863b0c8a184432f8f270d1e217c22284470a3a14b42c188e517c20c0c0ee84b51369090630881010c76030432f858906f610d46d98d3d0c8a385c4f08243088a18c412082e1066227dc07b4331818204041bd824313c2385c5c48913140d094e0da887e848718444f08f27020218ec060865f0b120dec21a8db31a7a03ec1708cd90c61090661a878f139104065c4824313ca03041208039024a184470b89e10cbe27fc080844508de348412985f710ae1a341988039136a3b946e3433197ea394a129c6491a7a094c0758015066210d2080cb891aa2090c4f282410c2203044f0865f08ea3c9c2c081010bee1f1c72941018b02184432f8649020203ac4cc8e451bde0f22181c03905ba03da121c0c10a4e090630880c113c2197c34589e50482090c47a89e5018227841d683a913ba155c1bb8341086a004c77280eb106e054c3f087bb05022642121c2db075a0ea44ee89ff0ab61dbc18180050485286613683028d1704940608e1713c22e243458a0788de310c138c3cb12fd0406324827101d639141e480bd020209dc69e497f92fe2baa345c68b018227ce18b80fa8d17049430880c11c2e2784793868f08de160c63988568a4f2e2469542419a9a1a3a060c0c113e60904345865f13fe072a120c24113e6039424684690182149c5038d211d420ea2503ce250985149e32f86110d32149c0e549f393e6))))) (q (q (q (ReplayFast.packedGroup 6 0x146e1ba881c842b171410a449d82ee146a055c4590fad000600083330156127202ec42900b91e9606087dc8b3f167c354449d800212743d244bd8faa1f6c3e984bd0fa10c666ed864a81ff2be407f8319161d227e2228cda8b3716542cd479b929e1e6a443c6611759187e30f89448b07160c086810713d121de23c84d108f521d63b382ae8feb008430387f490df0b143eb4851945204244e5479b88ee1e6c23d46998d320ab2023c047088e03e23fac2a91b4605a23f8c7f10fea270c534484f8aa615d46ea8b8e903f284c4b78ade89032cdc2408b32900b3c1433547f58216041c52a47f195a229fc0818aa88fd701ac79480688f8f281453f810f155111c62d285a70ae6140a226c36d06d6263a1e5c471089a0f2c56647b78016003c6f68056893f127c330838f19d91e3e02c80c086ab2d6c1aa47678ece05a23b8c55b1dc519e65938a4f04ce2bfa31bc525126d180651b8b0d04ce2bca09bc1371e1d14be2658f6486d32fc41a042df8cc60b7a166c2cd06d113c6297867883b3071c0ec853686d3261c31b80cb14410d9e278836716a60da45a044b9897218023b7c58b07b513c61b584f088e3035423844f186ca0db45a3436786ce0dbc5a144bb89e212ea3b3c1310f1d109e1b584268ebf038470d44198c1e10623aac7710b7e32ba3a5cde1016a0fb45be474999163c422a6c54d18a50bd61f182f48e7718242108cc281fb10bc07e47178aa20eb2388c22f0af23bd2380c56d06921c440f483bc8aff15fc78041bd8a82086c0cb81bc8dff066c1878d1c82430014090864a8ddf135c47c46e78c2e32f40e58c568daf1cec27546cb8b9e192a34ccec7056504f6270813c85ff0afc17f87b682570d2409545f78c2617dc6c0403d807a0e9a345c1a91e61081610285a48d0f15e41178e5c8d0717d4169c2fd15d9095e6488b6f05a506b60d682570271148e291852b0b4119e633085230a560e245c7463f8e92153c2ae823a8c6f0b344c38a308c6b328c427461f82e205ec58244ff956a041c59d44ef9146229437f88aa822313fc5508add022229c2099c1331b85044e2778add09de2a8408989f48bfb00bc01a89ac8afb2ecc2be45a38a4614ac2d14037806e37a46f745e38a9e19c22e9c61707a1174630b868b0c9507e60fc831c8b97258474145c38a4a14b42d14583954627e40898ae08a0318bc31c80dd1c5513fe544889e89df13bc5578105142113be083810d13cd137627085e2894f1a1c69544a18e020fd41fb8a3a88eb0fec52644718196035c533444d81a6031c53d4227844e13bc3d344418ab63c2a21dc5bf1cad10b62e88ba48857185c3a543ab875612042418ada884b0d8c5a643d1800a34e21e5c0c914e10eae59d848515b90bd62b18b8308810b1e23b893105ea0b1c43f43a38cb613721c8c45710e90e0e20f8425112d0c9e12385fc864319c440386aa85eb0bd43558bf910fd0bd6403855b10fd0b1e01d847a82430b1c090428185021f82178c7c90f660bd43f0427184e2120c2428b308343068400a42e9967e120c57041c39cf63c5c29681c31cb90b165aa8aef09022baa13dc661183909e60a2827a84e32b542408ad284d3154c1c842598a4614ac2d24253932e1692097c053025d08ce4e581e9146908162b982050cf108c618882f116de3372115c251055a03ac303874717661b32111c37b0b4508161bd85a6825f154409741d1986639b20e0c231046506d611a8c4680bb01741d78930827f154455c412f87561692090c2c5005501763ee80598b120164090849f093a00041998d9b00ba1a640558a2b025e24cc23a876e825f000419980ab093a127c09f405d80b20484215812f038228ac2c482690476127424f8b991b3637dc1ff81b50c86017474c843a80bb127c2508355079600041998939133a258c46b892d132605fc06983a300ba0c82097c121025e08140e0c001066602aa097c12100020ccc02c8df70b121aa40e08d1b0ebe04ba0e0c49d093e1624354899f036a094c75c41b5933e000419985cb093a127c2e18589085610b43738b990876129c4574121838211c40e081210cba01642c4841d03a21aac226822b18fe073c6b2833d036a1fd43f583830fe107460e0846b00b2366c090865d0856185421685f5081210445e382e9044607442c284c3010e1b9c33488a683a319742c4823b03a21d9c26141c184b211b420881210cba01642c48d9b04e20c9c70f844d045607440e082fd0b0614dc07d8e0704f10c9e02c82710242103c12c8d9b08da1044204842b085a17d434886e705d209e2138c58900b20484207825908da102432e855b0c3e21b425a86910d12174a12cc12100b2162412c81d1039e072443f84b5075a0ea431b86ab0c7e0c9c1bb8e4684b30164090865d081e162427f844d085608ec2fa8bc7081211e4111827104b222ea111cac7044509c645c88ba83f7316c0fd422b99c63a3c21e422385ae08ac180412184460482129c86f07a21dba090c589102a140402c881507ca18d40e78d9b08221a0c129812104e11a0e0e781d11e1518d602c858906120c1c226861508e5187e2c18f891a99113627f8e1f186210f2102c46d089907e60fc82050a6d08ae115831c8b1f163c30f81110226276a30fc9e9022a29822c7ca15151a043c5594581939e07a453143218d6e007437787210642) (ReplayFast.packedGroup 6 0x3d120ebc6051b0e36ba0e9c005049e1772027c04f0fc106d62b7884a809f013c3dd4193903217720bcc0d300fa23da0b4c99b138a1ffa0afc6a10c89054e1c5814d80a20eb208fc7e30faa14443e440d595c222fc5594077840618fa025c0050c22197c4d082bf049223e465e84f911fe23541578737086901261bf82f480630f0c645402784fa369a001c0271596049406a8049000601dc53c400381aa2c6c4ae80030aae0f340b4400388fe05342468b1d023e28e40a983f5162e2c6c1b580e1154e05e458c8031032621f400189b9005e09ac0258a010d8e1b2404288671d1a1cac290816b07b6139c6108b1e80070384044896500060e943a78e5b02bd064e1cc83a1070e26e20bcc14d091a2c7408f8a3907ea2c5c05c8371064a00c470089be82a72a9c1ff84011632054c1fa8b1682a737ec0878a00829b3a7451c811f87ee01262468b1c806300c40138acb1d3a02e44df84650092355206ac0271595013e17987c88063351c53c4027823a009c4de8b1b029a06d419880d512b6255c0a98533116205e408f819313721b8437283a10d8a1c8c027804b07aa0f6c2a0803300623aac2b28d74838734b40098e84832705cc1488b0482f3009c08e81791379054e299815282d3241c4dc4153804e04744de89a9007e06d406a811f0dbe1c9c5888b1b029a250c57b86e306622574458894102d6187c58f81310412090c40c81690a5e0ecc15184c1163224c41a5831f002905361b5835f06ca2c7458c8b1701c70f142068c8a80ef351c1fb8a38804f009c58e811d1636121c24987d6804f03544ae80df01c6064c58a8b111c2e38342088e09154e004400780a1012e0a9415083d1020a28e430f8a01036a009c6908e2913722c6458d835f074201da013c95d078e0f141e08b1b16320d7c01386350d9e2c4c7088af703ae05340a988e5123906d603f8b1a8327038c1498b1481c7041c70b8aa681ab257406a80d3018e033458e8b1114f228e404b8e2505360a3c071840b0bb905e64ae890682cb064c5d0412f832e086c0f841218a9e258207ec12101fa13d4351882e824303f43518e9f024213ec62784930c7610a40458ef50aea15e400f861709ea22dc7688e371042242c72c812e8243185c07e84f909f61a8c45b8e9f025a02240da81791dea24f412c857518920854015865102421d7c06d86cb055a17447b2876702ca19b43bf844908f906d604486a3025a1c4446b41798d46185c07e84f909f6317407e8595011213e427d86a3116e04b42e2802b0472036c0e981c318c60e243bf84bd08f903f635185230e2e3a7c37681b511f205e430b808b0aa216842bc852d0bf203f42e382350472395478d82c105d60c7211ac6a30dda148c38b808b036a08d46248ba30c9d0d064ba87e081fb191c07e8648836b1bb43518493086210bc0da85230e2e15441d3808b189206247448341001a36924bac2f30f75229e18787e28edb24b431e876c90db31144ba483f83960a1a409c8f918ae32f427c8d708e6f039446c88f08a2718543a9450999ba3cbc3d545038bc2181464743798c0a13746d742cf86220bcc28982cf0f321ea428440439936010c03540559b063bd42fd882f1da2169c2b98e3706f20034281802100a919162a7865d1b062fe477a85fb10da20ba2a5c689130510ae2a5866484db229c4098609107d069609d826c834306940d0412f825a185c48f85a70c6e3da427d863b0c8a31c44ba842b063a094439b880119b62084175812f06111cde1288617000a0afc39b8975055d23262a988c88087010c29b484f8aea213c6bb48878f9e11443ea40018002221a2cdc0010b35213e000884e8f3700043cd42df80020b7a0ecc00103b11d7e000875e8dcf0004373463f800218fa0fcc00103f11406000850084eb000413a45d38002174a171c00105c5070e00081c284f3000413c41d38002074a13dc00104f509a6000826887a300041e8497f8002367a45cc001117125d60008e2a92df00045c741d78002075a255c0010955245e00089169233000448c476980021da23d8c0010f612156000885489ab000426a41cd80020732137c00104dd25a60008d2e9023000440842b780020ada1abc00106ad072e00081ca90db00044364963800239da3a9c0010ea520e6000883892c3000460c495580022b1a2dec0010b79253e0008e7e928b00046b245b3800216ca49cc00116d524de0008bf49267000473d4473800211ca498c0011a7924b60008e22923f00045e4490b80022dd2483c0011acd24160008d4a91ff00046b64631800218c246dc00116fd09de00082768137000404d48d780022f3246ac001178d23260008bb8906300044184537800214da2eec0010bb9044e0898bdf022122ee1a48f32916f15446cc48af915e1f4a405c677185a183440545498a7a15243f748698a4a14b42d0469b90d23ac225ec5750d36119c2a985a109ae12f2457cbd10fa1083e1078c8090b319ec6628cdd10b115c600785708fd7351c3f589a2915730443da41fb92d2000404381fa8c6700043198dca914f181477d48598c1a216240ec3110f910a76000829c8d6b000435a4801800236323b7c7b502ce1f6a2b6c5630ada2002365c5c70d95160e18585828dff0db43b742378ade1bfa097c237025d06fe2e28904826706fc09945f184962fca130c5f104c1)) (q (ReplayFast.packedGroup 6 0x257c047892700ca233406385c5122d031e2468019119a125c24a823f12261894318835d057625e436b870a80cb023c493829712be0a9c14f8d4711e6233420585dd00ca0fec4b640658816037c466837700ca25e4318818709623a5c6438d41067a1244417406581be0194063872900da1c3401580e7030224ea063c41312e2006403283631c81023e06f82a112d610440838cd51229019e466817102fe05dc4a4897912760a7c153819280cb126424b83ff082625c41b1834c803705bc0b98951104625e200cc49b092e006400d8927019a034c06388f312be240c14b8b8b1292349424d849500c9006e00c849b092e125400d897701a2032c06b88f31206257c14b894902ba1bc43748b8b00cb096c13e806480370064466849b0932125c00d8903018a0324479895f011e25240ae86f10dd2019c48a809502b7001c01ac035005e238c48388d080cf126c24a8f5b0eca019a047c01b120603244af80c511e6233414c81ca80cf096c032c1431275006e00c849b0932125c03288e30036023c04f8097122a23cc01a80cf000e257c378829702ba252200dc01b0032030c466849b0932125c6cb83b1179e0ffc205897107a20d3439486f302ba019a032c01b0032030c4668499092e02140328d9707622f3c1ff840b12e20f441a687290de60684033c949052e257c5c580cf11e5019600d80190186126c24c84970022002405f8065012e019c0f388f30766033c4af8297053625240ad86f50e420d2c4b8837302ca15f20d0c49b092e05720acc86b145d05460088e00816f27b43ee40b584b619742df81cb1bc2259405a85e3045e1a843498a7d0f921ed43eb88a7063a0eaa05ac25b016e009405a801f001237842fd815100ae2dec2f186a119e504ae114870302b10406014845d0fc100a601487df02021f446d881a0820304043e8812b0bf606863a887d8825700a43ef410180521f4408081a10faa0bbc09587df06fa33cc34a84670cd631fc3e9855d0fb213141f187b309c21f6c30c8c35061607ac17d8c270f9107ae17787bb04e61bdc45541a182021f4401482ef02561f7c23187d70f1e11b409287d3058a108c33486890d0a1a0457384ff088a22e4255412b8fbe1f8c302837d0a7e30bc10a87ad046e1d347a184d709be0c42014c7d10aca04041cc85f5005219ac339835b0d220bbc3eb87e30342362c1a3812b072106861be853f0e661cbc3d68779185a35f40f887db09ae350c11b412b8cae159429f812b09ae16340d0842d0ef21f6c5b1872f0eea29b42d881eb024e1ed2095c2ef0bea19741be853f02561f4c3068c6f042a08dc2bf87da846f27b43da82d3046e1f22095c61500ba3d9c08ac3e50ed2106a014c8f50bea1a7c19287e30aaa15743d9865d0fa204043ec837d0aca0e642f7833500520d1422887d508be1f4c306812b0fb6184c4368a8f022a1d7419f8ee90dde1eea08acb630e5e386408a83b88053008c0148ecd189d0c96348855d0b120c9425189ed00050c963488d4e8257136409543119a861f6a17ac6950fc50b56515855b17a60e2c006808b039e325c2cd8369074d012e369804a81df0c341c080ef0b7616dc2d685b10b720b520f1c93703c50bce3e883490fb50b0635f878d06a10aae67c89650925097e1288ce1062a059c37d8505004a30346ff82a919060aaa0e8c38510a9071e781831103a106861e7860b1add051e124851280ef153c03b85a480a70bcc0a3845f113a3a7c1cc87e30fbe014c2ae8bfb0f52302c0d082fd03463c5453e8745061603b466688171dae1ff20d0cbfb0f52302c0d0825f038e0b046d841c7902e1ff477687ca83431f0c3df8eed0f71051e179889d1d3e1f8c2b1814704da19dc3d5873f0fbe0bd43e2873b0f81051e17981c70712227474f83990fc6158c02985890aba19742fd87451b623964177844111ba06ac02881d517a6241c0ec833b0db62fc40d0814709ae13241f68449102203b430186210cee161c3d687a9041a1dac389830b064a219463a8790864b158c33b87ad0ed61e442b186770f521c4c3d5873f05a2091c3ad8860838f0e64029847c8357071c29a41618a761f620a3c14711da151c0b084be834306840d5431f8fbe0bd612f87d885e70e6402982f310ed06ae02881d5002a06ac2a3858685e715742c487e306420bbc07682f31e2a22743dd83270f910bce17a831d0aba1624190830b07321f8c3eb8ba50f5e1b74679838900a639a40768ba70aba0bd472c83550b12197423d84450c460164179841b0bea17ec33380b909fa228c5ac8483022d0bd62c482f485ff018c3e842f3871239641f28355053a106a029c7e30f9e014c2c482f305eb0bf434186ab17f10bce3e7865d128a0bcc2fa831d04260bfc3da8cc505ea0bbc57642ff8c2e0bfa179c0530b121aac32e8945024a0c7410987d705e611ac11f82e885e703ec3378ab280a7014c23082f285eb1ea438987c90f061eea179c2fd05830bbc08f40538ee2227474f858908c23a4402982c10fc5014e2e385bf00a2014c1c2865d128a068c1758809180603e467e809f00521d1c7478874858336c444e8e9f0cba25143e487b50f760c3c12387df07e61f62135c2bf0d55093e2618e0912d1058e31183d08243058c090424386d60dbc5a7423581362ea210dc3890a6d08562b185908407243c3d641f18aca) (q (ReplayFast.packedGroup 6 0x9c06d829316520a5c58581ef0f6a3b0c106402f804e036c699402795ae009c634802708fe00bc56b801b12fa037c70b8aad00ca3d2c0378a3f1c1a3824597800f001200dc5908107093a2ca457d82a1053a08442e0861f16720d8c4d386251795019656b8e17155a0414504404d86e610d2013cad7005e01940338b37004e2b5c017801b1c4a0132033c06700da2cba037c3731c020044706406d9c2e2ab41b9802f15ae041470681511411019e56b897d00ce037c70b8aad00da01bc5908105020e38347048a091652003c00480a1054a1774108800302f2060c1b189910b822ce2037c067006f385c556803715ad01b60178e2480cf00bc7128b3706c22b5c017801b009a019661d8aad006f041c01b404d9e3a013400ecb2102ee0072026cb371dce2b5a00ec01d15f500de1498b28805f10440178a3f006b0fdc59b402f882a25f4016c1631715009e1b58b32803b2c844be817102f605fc5858b13167238e448c4019804e006400e402796660db41af8b39165e103471a401d950600741ff80eb147e0ddc0138ad7003600b40b5817500562c4c04382dc805b2a0c0628900804f0314075813b091a1e0421e80031bc61fec0ba89bb03b606cc03c88ef08ba115c426401982760ddc4be80df1c2e104421c8aad00322b5c00d8027147e03340168e350c7a06fc4b4402d947e2c840bb8ca31c21009e2088097171615ac470401d86ee006456b801b12fa007407284390c4a040c55680990ad602cc590825b02ee0af200ec37700322b5c09d801b12fa007471a81bf02161db4594401d947e04ec59089910562223a00dc07f1665005e4118f1d103206244be8097013202746bc81ff03fa163a003c017124e25cc242800712ee1f5c245897a803312344894007800e249c00bcea512f5001e4b980071206233408488e3120e234400c801712da001c48183ff080237ec4b84019800e240c085896b0206245408488e3017a2544243807f06d600642d8850f0a2a16b41d0801b11ee1cac390872d07aa1bfc00e8427077a18ac39f8730803b126424b84010699005e00b83f512ed005e00b83fb11e5005e4b984950932005c0178337073203940038903073e23441c38d31124e040c48a4017805e005c493871b0037001c481801902060424085891511c625ac05e895100fa00740bd816f12be0a444a44017803625dc1fc88f301c234c400b8914803700bc38e86c70e361c7c00389030032126c24c8973044a01b40468085011200744a888e311a2006c0bd8175009a00b44a4895f127606c43578027012223ca017c36512e5005e38f80071206233424d8499012a00d43574007802e252401780dd052625ac01b896d000e05ac0b9816f12f22544610808d010e249c08688e2800f00dc4b6802f01ba005c4a4800712ee006424d8499092e057437a86c10de61c84032818b12e60dac6ab86b911a201b403a898d11c625c469083b306950196003897700ca0dac4b940658936125c00b894902ba1bc4374849512760504017828f00ca0a2c37a873d0de600dc4b680dd00321ae403680a912f213ac274862504423c244a84065805e005c4a4849b092e125404b8b8b172e096c49d816d1a4d00de01b8d4711e500de00383f912ed00be00389771a8e23cc01783f912d900be4af8017129205c424d849702ba1bc400389770dea1cf401789791a8e23cc45a86e9006e070c49d4037893612541338142805f125c24a862702fe0dbc2754017852e257c00389770032125c24a801712f2189c0bf836f09d61cf438782ba802f0a5c4af82a7053e233424d8495002e022c153829f119a1714032806f006e254400b829712be001c4bb801906c225cc040802f12da0ca469688e112762e2c47982671761019601b8951002e001c4bb80190932125c1ff841712e20d841a687271d2625ca01bc067017e25cc038841707ce25c4032807500f6238c01b88d080e3019c00b829712be0a9c14f88cd093612540b180710bb9019e00b829712be0a9c14f88cd09361254033808b8bba0f44038c819171624ec479826702861ba438380e680cf0a9c14f88cd0b8a028c033806500df25c41ba832c80cf0a9c466897300fe245c4934065800e25dc1b08017052e257c00c88cd09361254017896d1232238449d8b8b11e61adc13389c0805f001c4bb83610032126424b8df9003a1c2c390834d08420fe415c806f11e5005e0c3829712be0a9c150829f000e25dc466801700ce05dc0bd85c5014624ec4a88131123208044b684150a3601944b88bc31142053c06c84af005e008c27b823d04fe07dc1c684d50a6e05246324065839a301c197402f893212540c8802b12e6238c046808b076a249c4688487073e246a003c8cd01be351c003802f12920a5c4af88b500ce05fc0bb817b0b8a028c2058979127625441bd882517aa369c0988919087208b425784bb1d6d00be00388cd02e205b40b9802f12be24ec4bc86230816104c147883906f609ba017c17102e6257c71a8978800f037c00c849b092e01944a4815d0d82023c4938411000e238c03886b106ba10e44b9836506be0db44b689711a4625e2003c4110936125c032894902ba1bc46a388f30932385448a8093000e00bc46888cd120d023e208849b092e01944a4815d0de2351c47988cd0932079448a809302b5019614b829f054e) (ReplayFast.packedGroup 6 0xc3c79b408780e21f7a03ac08708ea2d22038ce9f00ab1f3c2288020805700a432e8bf900aa01c441740218faa01d43f180cd0092117c0148f4d075e153c03383010202124c7668019004200ac23881211db904062a7891d040a277c090823880eb1f8c03a846101d21f72066c07508c20334074c1010f9d0336014804900ea1574230867105fa0bbc3e787c9103a1f743ec87d1092a151406683d280eb00a42ad8389100a117c739807501d23c2a082c4ef0cf103a67298e5501bb277c24940758ab600a41c4880517f2117c03380490cba24a472c8075039e07642b080e901ba014c43140dd80a622944388895092a0372074cf6f099d036e32e855b04350336014819b0d0e1ed205dc02900cd012663f8029809200a46d880e8805302ec333802905a61eca014c0fd01760bbc0828029019603340298886819b2114288884281771a7c3ef80cd017606c4334866700520124350869f0f92097c07440cd81fa04145fd87ad0362041407e856300921a8407487b5016e065c04740bb8362012479c408f8a820bbc37c874d034a06ea014c049020a032c34f82f50f761f7c2b1846100521f443e7805308be1ecc3e981c701b639443b787c88093032c3f180cb009202ec066808f05de1f4c1ab811e811f04145fd889d000a1a7c6d88e91106e181412484dd112222041ab8451011d033602480bb000a1a7c439889706ae226c288845105de3a4444240bb820a227400286a10d3e0bec73889110ff2203c748830b0a3a14e43da80bb112e22141ab8451113502ee12486051b5e1eb426e874d1122211c311851f025e13ba024c1050ac6092444e80050d421a7c30686770f5a1bf43a680bb05f623ec73889110ff2203c74880ed061614e43da804909ba211c66987770a3e222c0ab84d71a7613ba024c60d0ac619dc3d686fd1092221466980490cfa223205dc69f0fbe02ec30681050ac619dc3d5873f0e861c9400280cd1d221f3a066c0cb04b60bbc334811f0f9e23741ef85e508423b24659875b06663c8a05dc60d020a158c33b87ad0e9a1eac350869f0fbe0f7c39f8743000a096c76484a919661d6c0bf8c3f068e02ec27280cd0aaa1b441fe40cd82fe14fc2778e0b024e03343da41058d421f7207ec0cb0fc503a634f86a101961f8c3dd831f0fb900f671985270079037630683df01b9039e4908099007217345cd878b003e00d472940e38d4a032c35640dd8be61e1206dc313040606d206cc3890abe053206bc30d0692018c50640d583ca1a62068c3d907ee0342050c2f1014103461fa8a44819f188c3a940cd8ace087a012ccd5004a1e52065c69513e1032609e88e90eb9031e3f38101103502b62c985990a6d02a606480a9049618dc17585a7000a198c701828711aa38d2054c0a9015a092c33180c705d614b4434854d026618cc14240c7815202b406380051c06124c6ed80bd058d031e12580050cc618542ee8cb5056e0c62056c0a9049602b400280c91c060bac34581af13bd02a6668824b05160a1c06382e71db202a414989a2818f092c14580ad000a031c64c8bc11d5e08e42968133004615343b088d9035e3ad424982c6818f031c064c49310dd031e0638663000a092c46a40c784960a1c0028663113e24b2062c24b0ef60baa05ec69711a502ce4188d62815b063c46f40a9831233ea051c7ab0e7e0d42050c307002d01f6182807c813b160c06a40978aea057a04acf0b0df63aca048c53513ba288a047c89b09ba2262046cc6d0fad022e07d8cdb121500f66788e330ab600f2044c0fd075e3d4a043c3f7148d02165428a0b02122b62041c9ab135e04244d840818fc61f743ec87db0fa60bcc35d407f80a60c0203ec341002d01ee1648c250316077203cc7f3020220ea03acf0b01f501c60af81551d160b52037c06719f2124a010c02300420234238405b80b6022424940679e321f3c0338d8905f631fc3ec80710fc601d403787de80eb20745b64071913a0014335854f0f1201b2037c249000a19ac2a7889d18fe197430b88f9197a072c0c68cf511e2053c007853100db08ec05b800280cf0014335854f0fb90196002892d116901763308114806f197c427403585f217c2017c361048500b612a800f013e1a62013c955033d007644188108037185402e864a803300847c04017802e2cdc0138036802f00740178ad7003611fc00b8a83004e28fc06282dd0206042c5568b29017a2ccc001802d006a23dc32986bd16421ce436783fb01d602b4596825b06ee00641708afb1672062c37f8083074226ea01ac02f002e2ccc16e835f06ca2cbc0718b2c805f123400e402d82de05ec585829116410076092801c804f2ccc0138017150600b45568035010a00ba01ac035004e03844c24035806a2cdc1b589bb00f60e84240802d155a38b4364872b07aa0ecc5568027002e2a0c6b08009021e35545044035805a2ab400b8a8312fa241c017c10f141100b674e8027804e2cdc56b802d09061f5a016c493004f2b5c00b8a831c06040c556401d8fae2b5c2428b32802f009c0178b21006a2ab4016848d08223d2c7068a3f019e2ccc00b8065137602240914017964205c40bd817f02ee00745858b131672005c57d406592a603a4596402d966e009c06d8e0912fa00b401bc3f7147d00b60168e24806b009c74e8a3f1c2e00d2017c02f1412)))) (q (q (ReplayFast.packedGroup 6 0x1d63f1881d10a501c602e804d031619843178639088a111c34284ab12fe1494646892502690176006804d009e0114330862f0c72190c320807100ba118c3448769024a1fc2038c6610469017600686610d521da4230845f091e013c3f187f1125a110c250800d0fa6207402787f1063a350c3dd80810fe20c7440e8661096e07e40d3820b132a275448683f7042e2cd42c587cc809b18bc31c824116c10116006804d0d461a5c33086391a22021c022804f00ee18e432186970d46165c2ce8087008a0b0c330862f00c201c414786db00ba0e4c4b1405d9a22214c10981c1058e0d3c02e40718c7201fa022c25110022dc417383eb0089013600686a30d2e18e432085c300e2013c0268075010f0a3403fc0cf058d01d631c86970d4601c4330862f00ea1dcc03bc7690fe101d61618661049e310410987c7122e0a3c289404d8c8618e434b86a30c8201c431786611262049445685cb009901c635a82c680df0db41b78424809b00343eb828104e100860068341050233dc3e4401f857e007c02688b5038a01bc34b802080df154c3cd404d803e0a0c4098697058d007e006804d197a0afc30b80050c9a164c27d84f3017a167c12482890aa6351c1578bbf19ce01bc2e9891f013614dc00f84f1065d01be00686611029013615f82490512185c072804d0bb201bc0588d470ae101be15f82490512039430b81cb0a52154c111843480cf00341784065801a0c22030c5970b3a253a02fccef0925016e22f8055801a3db2015c00d014100863c4802a801b00340108cf280a72ffc2d780648097093413c403b88321f6a010c00d0fae3d3c0108357009500860258067000a003402987d7024a00841c4855b007608fc1c1847b0d121a0434284ab034e044a029c55b100e00ec1c4800d1b2639a42fa847b0a26029418180948043156c01089110f75012e01087ba80930c4c3f1403b88de00343eb838f00a611242e685db004211ac00687bb00ce012c3e987e30c1a107c40e867b0f561d0c5f38433068e02e47a7803b04d60122029c02108d61eec076804b113a1f4c3f187c90f662074306867b03321ea438985b505de0034163404b801a0bec1634049855a0abc18e82091d0d00de0028c9904ee3b62015c0050095009e0cb86f9073606f2010c0210fbe003443f80370d3a1f7401387e30056014c23587d31e561eb437c85630bea156c748804905de0b4c0e887b30f6a02dc36c8197011e1f62029c037004e1f8c015869d0fba17d40748e9100aa1f4c289824500a5015600680370d3a1f7407487d1004e1f8c3eb85f50c1a3cac3d687ab0e9a1d0c02482d30f6615040f8858d170e02dc26b83470afe0bca024c5f500923a42029c2ef0c2a0f9426888b901da2622024c027006e1a743ee825b00fd00f65af8800806f00342fa8c0f10fd009e00680271b2621fa013c7df004300343eb8021004e11b43cb40278fa6189401080270c1200341c180370bce18b43c9874d0f1a1d043cb803d01820f7c21981250f92196c12382c1134a24bc085854a807b16245c38251062e0b9423787b30fa20bcc4148541016e07c201bc02b0fa618242118027004211bc3e880370efa17ec3ec4037801a21fc3e986090846187415a85e70fa20f3c3be87570fb21f6c2bd840301b61c543ac8195091200dc21987410f1a18a426b87491de100de05c810b02060d4c60987c8805700346794027804e1f7401b87d5004215d43498625001a11b411f8a3d08de1ed43e880631d3615d434980771435009e006806080431f8c01080270f6608c43e440278092179c0068021103a33743d4871300561f24123862504b615743cb823f1c3e33e401e83e50c460bbc132832108d6009c3e880690f6a0c7473340498042207466e87a90e2600ac3e48247006e179c3cb803d05de09942ae800d15da0c842df85c5016a009c18e8a40807b181428b82d107ba03b422b8b7d0f9d00de006832280571814006802b103a028c66e402b8c0a00341a8878d16c600aa010c44b0c0a1f5401587ab0e7e00845bb87d309ae1ad42fd87d909c2136c3ee876f0fb6017c23587d080430034302802b0f561d0c191844b0faa189409283ff047e008421986ab01722bbc549810b058e0b6c174402b999200a6616876e80431d0c5c3800d0f0e0bcc01d887e801b00840148c7f00ce1eec00681b90056156c5fc896508d2119c76f8ecd0032289c01e81ab039e0754238850706560412015c00d091a0034766802900ce259463f834500e90036024806f006e00a4010846308ce11a4006855d00b60304029400d80de0084024803708ce01540158e27005231fc32e835b01ba25bc02b868d0af6003400484c309fa13bc1a18ec501a100de01080290a9e00da037c0290042025c23387a509250126014802108c6012402a855b181e2fe42df8ca5075a14ac34740558042118c23f806f08ce11a40468c0301820e5c02a805280df00a424940558a9e15d416f8f4c8093012401580290042118c249885f08ce11a406080530aea0ebc3aa805500ee037c49a83fb1329015601080c108c610e41bd88eb00a7031c22887ee809300a425a8492805700a4037402180aa00a45fc87e300e202ec010804907c2021c30287bb0fb2014c17e87b3005603243ee40538f76197418087c900a606ac1d187dd12661eac34387d10f6a) (q (ReplayFast.packedGroup 6 0x16c23e41138226003423381150f9201c44ba811e822b044c22f800c822701c43dd87c9059e33cc3f1846d001903ae24982e101d601f40448c248223019421b410d9e761f72085c9470fb9018603087dc821311c43ee40ad815a1f72054c0a90fb9022604487dc80db1624036410799ce1f7204dc09b0fb9041646487dc8207162434d41019e1a1f7207bc79b0fb903be2b487dc81cb168c3ee40e38b861f7206fc2270fb9037617187dc81b709643ee40d984f61f7206bc2690fb9035638b87dc81a704fc3ee40d18baa1f72067c4cf0fb903367ac87dc81933b843ee40c79e2e1f72062c5b30fb9030675387dc817f24cc3ee40bd9d061f7205dc58919c502de61487dc80ef162403b40b58d461f72058c5970fb902962c987dc813b15dc3ee40958ae61f72046c5530fb9021e2c4858680fb169c3ee40798042007a03ac93f103d01be22787d480d3032c6794067879e0ee202fc55f02a5009617c80248013188c004405d81a604aa028c0691345013e04f80a70b920aa421d8d78809b214451940278c46009c2494015835a0052025c5ed1c9a16a430581671069011642b8e17013900fe2c480788077198c21b894500c9009e208822a80430c5c01040258346198c0b180c5028a0fa200dc567004d00363e9800d0f9201c43f1801b0f6a009449187b2804b007c05080250faa006c3da87c900e200343f1860d19221ea438985d70f761acc3d5873f0e86229c01d85ab04ae17a429e80ed0fb21f7423088cf009a1f7a01dce5905de118400d87b50f9201c400687e30c1a32443d487130bae1eec3d587430076185c31087df05e612a201dc6610096036403e402588a601c200dc0711ed6003400d87d7004a0174033807500890096006807100361f5c3308077004a00ac2c2838f120a013a00dc661001a1f8c306807100361f740128585071e00ec4828f50807701c42f587e300ce207464740258fba00343f180710f921f440748bd10f521acc72787bb004a36143d9402597a21eb43b58ba70fb6224c3ce80508037006c230800d0fbe1f8c3e88bd10f561d0c3c38421007500360128405004a003401f87dd00be0174015405f804a003401f87dd00e21a5c3ef85e10846017403387b308561e7c3a1873f08de138c3e884d71a8600ea02ec0710b7a013e22d87ce804b33cc012800d807e1f742ba87c90f6a003407d87d50cde1e5c3eb8021019611a43e880ef00c614e412989e8801b00fc3ee83ff08c6013c02e800d047d01762318697047d013e3da803f0fba118c3eb83ff009e1a5c3ef84230f92021c237805d0fa1013e01f87dd08c61f5c3da85750cbe00343ef84230056154c23780431eaa1f4201fc0710f9214f404a87d7009e1ed4234803e809f0254027405d8766079c6d08bdf18e633bc08840518e6a1f62027c0250fad01362a1853d0eb6108426b8cb1105a3d043fe8b7d08321734284882a808b029400dc61700350036308800c803f02543eb401b80e2003435180aa801b00ac04487c9001a04b4002801f197a092415f801b107d00fe3e880ef0e1100c632a84df0bce36bc41381d70f560fc412e8cc0804b0c6c010c0cb0f12032c79280310042032c61a846708d200fc23188c310b6231c1a480631d360114677806f0049011602284cd0925011650b8ae517be31cc473403f806200842348463117900c601080cb186a119c23480310c3a011401f845300a100fe01f8832808b114c027403f901a018c3078349076e101c0ab80b90d9900c623480cb08ce30d4010845300a20174027803f008a0e0445d8beb0bbd009628e887910b622f4012830d00c600c41df8a0f14160e74459402590f2230c42d88bd01ae231a010c0cb08ce0304234847f00be118c010809d10ae023406584671876187461a80250da9008606584670182118c037861d08d2017c32f80fb0b1e245c002804d0042005a037c61d019630d42338ea904a20354667402f889a01bc0178b528147028c63982ec8023019404880168013004400480bf0c35029603f8016814706a464d407d8cc22d740e9403d857e00f2006c00d00f902860068f52813700341074097801a12e204ac00d125502460068280811f00344f74087801a2532040c00d08a901fe00686a680f300340714077801a1aa203ac00d060d01c600687e080bb00344624051801a2302027c00d10b90116006887a807f0034465403d807e18bc31c804f007a111445c403d8c72013c0228689007901160068661009e00fc02e82d705b225fc1f683eb08860114038830903aa014400a8291027101c60068090808b01c402286390c5e013c01f805d05ae1d4c23d86a305de21f4444860d00ee1ef2038c0450c7218bc027803f00ba0b5c3a9847b0d4600341cc845d00f1017631c803d009d0116006804f007e118423780450d51013e0068305007d01360068304808b24e4184403f801a00fc065804d009e190c09282710fad00fe00680450d52123c006862f0cc218e402e8931008a1aa4026804f088a117c61d897f01ee0a3401f807480bb003402286a9009a198402e804f0c82117c23080710f761f4c3f1860d0a0220743f8831d1a8601dc77e808080ef00342b680790a9239aa038c00d091e1aa202ec00d008a01c435486610c7201740268077088a25fa03bc00d1cb2013c33085db0db624b44b4803f091e) (ReplayFast.packedGroup 6 0x13b417780b48043005c136841d0fbe01c43f18bfb0bc232b200fc0e908c2221a00ec0130056023c05440118226000401f8010802f119c010800c802b118c00f401382260004008400f80f201da005c1a3011a03da004cc2311ba11f2000c001002601e408a40018026002418a830b00f209440d1801d0f6a000417582ef001601fc07e845f0ade21643d687a90dfa1acc3e880630fbe01c478f86590a1a1f3c0fa815700be0e2406a8b7d03aa0fac1f680148017002418a87b500260bfc12881a300020bac01287bb003a004c00483150596005c3f5800b0c0e0a4c028400b84a2068c175808d087e0c5433182cb001e241c4cb806b0086041c005839500fa02547b285c10d6a2f7c74a82ae801f003c4f440178f7610fc76f8cef024a27a4155800f836236a44e589fb012607540e489ad0bfa000c09486c301e1000600483150f6a00943dd801305b631cc0008edf1eb6003c00b87d100c6272c1328a02801f3a94000c0251bc20024009831518e60b6c3da80250f7600740008023001e03ac00f4023802e099417f89ca801f0bfc5014001803a02340d1800f01620002007c009062a1ed403c807f01fa15bc07a80f3002631cc16d80ed004a0074046830b0346078400780c10a56025405288d908be008c40587af0dba009c0168607052a26d404b8240805b11fc4a5808101723b140918116804f030c03d8cd50fd1007600e80790026002418a884106161ed43eb80e90fc624dc5d280870f5a1bf439987d100c6019c1e785190a160eec0fa842d068e055c26b84d2803b09440d1801d05d60bbc004830b00f2009a00ec45f0026002418a807901da007408e87b504da1f8c59587d0803b00940048315002600fc22f82db005a005c22280f518e603b423f830b00f2068c3dd87b504da03a43f1855f126e216404387ab003a1cfc01780bb184a02bc2ff8265009900be3ef85e7007e000c0ee8967043a1f4418f8063165612cc50e87f712b100b600b8c7317160a4c1508cd501761eec3da800304661f441328c888027004c00cc46100a9004e03c801308ee068c06c807900120c2c01287bb0fc60c7c2ac849f00e21f7c3ed80310a05004e2358cf28013068c5b882ef04a20bb403c8025001203d4009802d00321ed2016c1e7009201ac06c80278fc601c428187de8027002403c80250f76068c5b882ef002600643da8049142a018c3f18cc50f521acc01a80d90fa100663dd809b0fc601c42b1853d0095004e03c807f091601e43f1803f016e1ed42b7831300fe11fc00481a301b22dc401287bb04a20bb407681b100260e6408080cf126e117c1c481cf03aa322c04a80a510161ebc36e848f00e6006405c8b8b1cbe30ec08b811b0186180407f88fd00ba018c1eb8b22803301cc017816900ea06dc1ed817d0e72194c06180af0599004e03c87e3007e02dc3da83130012068c06c825105da03b466287af0dba004c05c82ff0235004e03c87e3007e02dc3da8cc50f5a1ccc0d1808d04a20bb400480010162029404a807f091e117c189847f01b22dc407a8025036205a403a81b706da0064009802701061fd469540278742335c3f287ed10fa00cc38040138b7e123c03a81b702fa05a41b68073011a06c46af8013026e020c04083a117560b34477401380261edc253815907f6021200ccc3d055a1a643038057026d002603c80370fae009c004803f0fc6122c24780b70f6a0c4c2b78cc50f5a1bf444380b7011a09440d182ed0df62dc433181b1073202fc02f847d01f2188c1f4809f056600b40b4841b012a132c0858075017a06741b68f6119ae020a004c027006e1f5c03c825103460bb401280391dbe0064443855f1d8203e4004804f007611f201cc0450925009e01b87d704a2068c1768079004a00e401f804708fa398401340478346198c3d8855f110d00e612881a305da33a437d8663011a00e43d8852b011a198c48380250346319c0fd83a903be3a1406640398346198c06b80c5014500de03c847f00fe11fc092825103460bb45b8866308ee11e401b80d700b20b1201bc0470782027c42b4035915201c2007c7190cc6023401a800f016500d60d187a3018202f401285c11d0a04146048bff11b611f40688886804b068c17c809d007e014c0778037107a3b6401c81a305f22f040028663125a009414a80a7006a022a01bc05305f2027401f8ea50cc6068c07789071db22f0406080c9011a325401b807f01ce24843b28275181202b4151808080a7027401f808d1db2198c0588061020a078c02940b59c0620f2029c1a305f22f0476c86630df6014a04ec2f9016a02740c28ec301c220f204ec2f903462f0405a80191d9a0c2c125814b01a601e404e40d3811a0422064c2931a8e20f205ac2f9015201e40d18bc10616092c0a5809d8fbe05843f183790fb10206071810d0f6a01cc245847f0796252c04e8ae9121202044f58063094902764a5848b079611fc04e812106ce00bc64580c917ad027624583cb01ca01cc23f809d01a611941e480df06ce22c2040c94b09160f2c071810d0f6a02d407e8cc50f5e1b74189847f15d216040f686eb021e046408f81e901a6118456086270101043e08789f50c4e1f7a08fc3130232047c03186051005008e3d38359004626d2091c02f024301cc458411f80e6242459584a4803b188400e411588f2))) (q (ReplayFast.packedGroup 4 0x1c45f788a8800f00fc03887bb003a1ed400888a90f421d3437c86550f6601944f682f70a3e1c1400387d909ae04ec00d8efd0f9d007608881128023007400780fd002201c2007c00f0225007608980790033016c03b40118f7617b429e865705de044c03c8077002202443e981a30c1a006402a8461007a2d8407487d1091617dc00984470abe2e9c33f87d90f5a3cb43c587b506661d8c1ef806304c212b413189c680331f4c0488113002201543ed807900ee0bbc230803d16c203a43e882f3091603d40798893098e135c26c81571dfe1f644768338800700343318003019600fc00c87b50352007423e80bf110d007606e80a08033000c07680190196012400680010f6609b407e80130f561cfc3d686fd08fe065c3ef80710fa61f4476489b71656060c0f94013998a00a2001c493004a003400086630042005c001802708c2111407a8c2b008a00740098005125a008a013c493004a0034000802100063a0400b847d004e173c01580c7110d00ae0098493004a00340008021000601b40158315008900ae67480990205009e6018493004a00343318013000a11cc49883ee804b117c207840901f611cc009402184320084006849301b60004331801d008a241c06a80a08043124c00b801300420ad4011c26d001a1f7c03887e30bc2) (q (ReplayFast.packedGroup 3 0x1e22980070fa900263f180170fae0054037400580e2003c00680790fc6004430680ab0a7a1954007800d00f2198c002801f00320bbc12884370f6a01b4000855f0dce185c3dd80550e9611846c783df0fa2010400488e500c60ccc3ec8261139500662f584ec80231f4c007c05500e2001e22f80aa800b001c002800f00f2003401f814700d2003e038800700321f4c03b80fd1e561ea4359803f001a198c29e80550bd619941778d8f0ba5001e038801b0f6a044c00380790cc6003c4a2807708c2081a007c11300f2006400787bb002222a43cc8b63115e03f200dc11300f2006c23f8076803700443dd87d701fa) (ReplayFast.packedGroup 2 0xe201540008007001a002417784590fae2d8407a8005011202840808e3300050006003800d08b200043eb40098016001c006800900261ea43598c148017002c3d98007001a000600280890001002e003800d001219d4002800b0f65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20258 : (runProg 6 (evenMask 217) (s20258,get4 s20258 0) p20258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h104 h106 h111
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have good : Claims4 f s20258 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4855 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1162,(R Z6981 u64 64),Z1162,Z1162⟩,Z2198,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z353 4),(R (R Z5592 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z7251 u104 104),Z1330,Z1330⟩,(R u46 Z2465 46),(R u111 Z3243 111)⟩,⟨⟨(R Z651 u79 79),Z6174,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7567,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2715,Z3547⟩,⟨⟨(R u68 Z999 68),(R Z6578 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u53 Z1885 53),(R u117 Z2846 117),Z3830⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4883 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1198,Z7038,Z1198,Z1198⟩,(R u42 Z2245 42),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5636 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1384 91),Z7302,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3304⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z6298,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u1 Z1663 1),(R Z7696 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2739 117),Z3633⟩,⟨⟨(R u117 Z1056 117),(R (R Z6672 u64 64) u104 104),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u46 Z1939 46),(R Z2906 u104 104),Z3877⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5075 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1233 u96 96),Z7140,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2321 u47 47),Z3096⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5748,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u91 Z1429 91),Z7418,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2613,Z3359⟩,⟨⟨(R Z887 u2 2),(R Z6378 u104 104),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7803 u104 104),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u53 Z2757 53),Z3716⟩,⟨⟨Z1104,Z6884,Z1104,Z1104⟩,(R u111 Z2018 111),(R u121 Z2931 121),(R (R Z4790 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u15 Z295 15),(R (R Z5343 u32 32) u96 96),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1294,(R Z7187 u64 64),Z1294,Z1294⟩,(R u111 Z2429 111),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z583 68),Z6042,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R Z7460 u64 64),Z1485,Z1485⟩,Z2677,Z3470⟩,⟨⟨(R u91 Z945 91),Z6502,(R u91 Z945 91),(R u91 Z945 91)⟩,(R u4 Z1827 4),Z2806,Z3778⟩,⟨⟨Z1126,Z6923,Z1126,Z1126⟩,(R u57 (R u42 Z2089 42) 57),(R u57 Z2947 57),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4870 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R Z7000 u64 64),Z1172,Z1172⟩,(R u111 Z2216 111),(R u57 Z3002 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5597 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,Z7260,Z1338,Z1338⟩,(R (R Z2479 u47 47) u64 64),(R u111 Z3247 111)⟩,⟨⟨(R u15 Z710 15),Z6214,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7587 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2721 53),Z3583⟩,⟨⟨(R u68 Z1008 68),(R Z6606 u104 104),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u117 Z1905 117),Z2859,Z3841⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4887 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R Z7052 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2274,(R Z3073 u64 64)⟩,⟨⟨Z436,(R (R Z5643 u32 32) u96 96),Z436,Z436⟩,⟨(R u91 Z1388 91),Z7353,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2581,(R Z3314 u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6318,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R Z7740 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2743 117),Z3649⟩,⟨⟨(R u117 Z1064 117),(R Z6710 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z1972 u104 104) u110 110),(R Z2911 u104 104),Z3882⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5124 u32 32) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z7162 u64 64) u104 104),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R Z2346 u110 110),Z3100⟩,⟨⟨(R u4 Z554 4),Z5838,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1446 u96 96),(R Z7428 u104 104),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2646,Z3380⟩,⟨⟨Z899,Z6409,Z899,Z899⟩,⟨Z1782,(R Z7811 u64 64),Z1782,Z1782⟩,(R u53 Z2761 53),Z3727⟩,⟨⟨Z1113,Z6892,Z1113,Z1113⟩,(R Z2026 u104 104),(R u121 Z2935 121),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z5510 u32 32) u96 96),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1304,Z7192,Z1304,Z1304⟩,(R u111 Z2435 111),Z3199⟩,⟨⟨(R u68 Z590 68),Z6082,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z7477 u104 104),Z1497,Z1497⟩,Z2689,Z3489⟩,⟨⟨(R Z966 u67 67),(R Z6532 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,(R u4 Z1834 4),(R u53 Z2817 53),Z3787⟩,⟨⟨Z1135,(R Z6931 u64 64),Z1135,Z1135⟩,(R u121 Z2125 121),(R u57 Z2951 57),(R (R Z4842 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4874 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z7004,Z1178,Z1178⟩,(R u111 Z2222 111),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5619 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),(R (R Z7282 u64 64) u104 104),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2499,Z3291⟩,⟨⟨(R u15 Z717 15),Z6234,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1569 15),(R Z7642 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2728 53),Z3589⟩,⟨⟨(R u68 Z1015 68),(R Z6628 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u117 Z1913 117),(R Z2883 u64 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4892 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1215,Z7077,Z1215,Z1215⟩,Z2287,Z3086⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z5680,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u91 Z1392 91),Z7368,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2600,Z3319⟩,⟨⟨(R u65 Z840 65),Z6330,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z7754 u104 104),Z1706,Z1706⟩,(R u117 Z2748 117),Z3683⟩,⟨⟨Z1076,Z6784,Z1076,Z1076⟩,(R (R Z1976 u104 104) u110 110),(R u57 Z2920 57),Z3886⟩⟩,⟨⟨⟨Z264,(R (R Z5236 u32 32) u96 96),Z264,Z264⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7173,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u46 (R u42 Z2353 42) 46),Z3104⟩,⟨⟨(R u4 Z561 4),Z5989,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,Z7444,Z1470,Z1470⟩,Z2661,Z3418⟩,⟨⟨(R Z914 u66 66),Z6453,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1808,Z7825,Z1808,Z1808⟩,(R u117 Z2782 117),Z3737⟩,⟨⟨Z1117,Z6905,Z1117,Z1117⟩,Z2044,(R u121 Z2939 121),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5517 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,Z7197,Z1317,Z1317⟩,(R u111 Z2444 111),(R Z3208 u110 110)⟩,⟨⟨(R Z624 u14 14),Z6110,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1505,(R Z7488 u64 64),Z1505,Z1505⟩,Z2694,Z3500⟩,⟨⟨(R u4 Z978 4),Z6541,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u68 Z1848 68),(R u53 Z2822 53),Z3800⟩,⟨⟨Z1151,Z6938,Z1151,Z1151⟩,(R u46 (R u42 Z2137 42) 46),(R u57 Z2955 57),(R (R Z4846 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R Z4878 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,(R (R Z7026 u64 64) u104 104),Z1182,Z1182⟩,(R u111 Z2233 111),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5626 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1376 91),Z7297,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u57 (R u53 Z2524 53) 57),Z3296⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z6270 u104 104),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1594,(R Z7672 u64 64),Z1594,Z1594⟩,(R u53 Z2735 53),Z3596⟩,⟨⟨(R u53 Z1032 53),(R Z6652 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1924,Z2896,Z3873⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4898 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1229 u96 96),(R Z7117 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2292 u106 106),Z3091⟩,⟨⟨Z493,Z5695,Z493,Z493⟩,⟨(R Z1418 u27 27),(R Z7391 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2606,Z3352⟩,⟨⟨Z859,Z6350,Z859,Z859⟩,⟨Z1744,(R Z7768 u64 64),Z1744,Z1744⟩,Z2753,Z3691⟩,⟨⟨Z1093,(R Z6828 u64 64),Z1093,Z1093⟩,(R Z2001 u47 47),(R u57 Z2927 57),(R (R Z4785 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5282,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u121 Z1280 121),Z7180,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u46 (R u42 Z2360 42) 46),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z574 68),Z6010,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z7453,Z1475,Z1475⟩,Z2667,Z3428⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z6490 u64 64),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R Z1816 u67 67),(R Z7848 u64 64),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2786 117),Z3760⟩,⟨⟨Z1122,Z6915,Z1122,Z1122⟩,Z2055,(R u121 Z2943 121),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5562,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R Z7237 u64 64),Z1326,Z1326⟩,(R u111 (R Z2451 u79 79) 111),(R Z3233 u64 64)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z6146 u104 104),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1531,Z7513,Z1531,Z1531⟩,Z2709,Z3531⟩,⟨⟨(R u4 Z986 4),Z6561,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u68 Z1860 68),(R u117 Z2836 117),Z3826⟩,⟨⟨Z1157,(R Z6945 u64 64),Z1157,Z1157⟩,(R u42 Z2151 42),(R u121 Z2976 121),(R (R Z4851 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4856 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1163,(R Z6991 u64 64),Z1163,Z1163⟩,(R Z2210 u47 47),Z2999⟩,⟨⟨(R u68 Z361 68),(R (R Z5593 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R Z7256 u64 64),Z1331,Z1331⟩,(R u46 Z2467 46),Z3244⟩,⟨⟨(R u15 Z706 15),Z6193,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1548 u96 96),Z7576,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2716,Z3548⟩,⟨⟨(R u68 Z1002 68),Z6581,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1893,(R u117 Z2847 117),Z3833⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4884 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1205,Z7042,Z1205,Z1205⟩,Z2248,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5638 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1385 91),(R Z7306 u64 64),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3307⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6302,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1666 1),(R Z7699 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2740 117),Z3635⟩,⟨⟨(R u117 Z1058 117),Z6682,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u46 Z1942 46),(R Z2908 u104 104),Z3879⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5102 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1234 u96 96),Z7143,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u111 Z2332 111),Z3097⟩,⟨⟨Z546,Z5792,Z546,Z546⟩,⟨(R u91 Z1430 91),Z7421,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2623,Z3372⟩,⟨⟨(R Z888 u2 2),Z6394,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7806 u104 104),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u53 Z2758 53),Z3719⟩,⟨⟨Z1105,Z6885,Z1105,Z1105⟩,(R u111 Z2020 111),(R u121 Z2932 121),(R (R Z4791 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R (R Z5348 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1299,Z7189,Z1299,Z1299⟩,(R u111 Z2430 111),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),Z6061,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R Z7462 u104 104),Z1487,Z1487⟩,Z2681,Z3471⟩,⟨⟨(R u91 Z954 91),(R Z6510 u104 104),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u4 Z1828 4),(R u53 Z2808 53),Z3780⟩,⟨⟨Z1127,Z6924,Z1127,Z1127⟩,(R u57 Z2095 57),(R u57 Z2948 57),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4871 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,Z7001,Z1175,Z1175⟩,Z2219,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5602 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,Z7263,Z1339,Z1339⟩,(R u111 Z2486 111),(R u111 Z3256 111)⟩,⟨⟨(R u15 Z711 15),Z6226,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1553,(R Z7596 u64 64),Z1553,Z1553⟩,(R u53 Z2724 53),Z3585⟩,⟨⟨(R u68 Z1010 68),Z6610,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u117 Z1907 117),Z2878,Z3854⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z4889 u14 14) u78 78),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1209,Z7053,Z1209,Z1209⟩,Z2276,(R Z3074 u64 64)⟩,⟨⟨Z440,(R (R Z5647 u32 32) u96 96),Z440,Z440⟩,⟨(R u91 Z1389 91),(R Z7356 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2582,(R Z3315 u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6322,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),Z7743,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2744 117),Z3651⟩,⟨⟨(R u117 Z1065 117),Z6722,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z1973 u104 104),(R u57 Z2914 57),Z3883⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5125 u32 32) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u121 Z1268 121),Z7165,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u46 (R u42 Z2349 42) 46),Z3101⟩,⟨⟨(R u4 Z555 4),Z5864,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R Z7433 u64 64),Z1447,Z1447⟩,Z2649,Z3412⟩,⟨⟨Z908,Z6418,Z908,Z908⟩,⟨(R Z1788 u3 3),(R Z7817 u64 64),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2762 53),Z3729⟩,⟨⟨Z1114,(R Z6900 u64 64),Z1114,Z1114⟩,Z2032,(R u121 Z2936 121),(R (R Z4820 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z5512 u32 32) u96 96),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1305,Z7193,Z1305,Z1305⟩,(R u111 Z2438 111),(R Z3205 u110 110)⟩,⟨⟨(R u68 Z592 68),Z6094,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R (R Z7478 u64 64) u104 104),Z1498,Z1498⟩,Z2690,Z3491⟩,⟨⟨Z970,Z6533,Z970,Z970⟩,(R u4 Z1836 4),(R u53 Z2818 53),Z3789⟩,⟨⟨Z1137,Z6934,Z1137,Z1137⟩,(R u121 Z2126 121),(R u57 (R u42 Z2952 42) 57),(R (R Z4843 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4875 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1179,Z7007,Z1179,Z1179⟩,Z2224,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5620 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),(R Z7286 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2506 u104 104) u110 110),Z3292⟩,⟨⟨(R u15 Z719 15),Z6238,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1573 15),(R Z7651 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2729 53),Z3591⟩,⟨⟨(R u68 Z1016 68),(R Z6630 u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u117 Z1914 117),Z2890,Z3862⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4894 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1218,(R Z7081 u64 64),Z1218,Z1218⟩,(R Z2289 u106 106),Z3087⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5683,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u91 Z1393 91),(R Z7369 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2601,Z3331⟩,⟨⟨(R u65 Z843 65),Z6342,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R Z7758 u64 64) u104 104),Z1712,Z1712⟩,(R u117 Z2749 117),Z3684⟩,⟨⟨Z1087,Z6785,Z1087,Z1087⟩,Z1977,(R u57 Z2921 57),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5239 u32 32) u96 96),Z270,Z270⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7176,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u46 (R u42 Z2354 42) 46),Z3105⟩,⟨⟨(R u4 Z563 4),Z5998,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R Z7447 u104 104),Z1471,Z1471⟩,Z2663,Z3422⟩,⟨⟨(R Z915 u66 66),Z6462,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1813 u67 67),(R Z7835 u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2783 117),Z3738⟩,⟨⟨Z1118,Z6908,Z1118,Z1118⟩,Z2046,(R u121 Z2940 121),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5518 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,Z7200,Z1319,Z1319⟩,(R u111 Z2448 111),(R Z3209 u110 110)⟩,⟨⟨Z644,Z6129,Z644,Z644⟩,⟨Z1507,Z7503,Z1507,Z1507⟩,Z2697,Z3505⟩,⟨⟨(R u4 Z980 4),(R Z6545 u104 104),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u68 Z1853 68),(R u117 Z2833 117),Z3801⟩,⟨⟨Z1153,(R Z6940 u104 104),Z1153,Z1153⟩,(R u42 Z2138 42),(R u57 (R u42 Z2956 42) 57),(R (R Z4847 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z4879 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1186,(R Z7030 u64 64),Z1186,Z1186⟩,Z2239,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5629 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1377 91),Z7298,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u57 (R u53 Z2525 53) 57),Z3298⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z6274,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u91 Z1597 91),(R (R Z7677 u64 64) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2736 53),Z3613⟩,⟨⟨(R u53 Z1038 53),(R Z6654 u104 104),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1928,Z2898,Z3874⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4899 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1230 u96 96),Z7129,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2293,Z3092⟩,⟨⟨(R u15 Z506 15),Z5699,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z7397 u64 64),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2607,Z3353⟩,⟨⟨Z864,Z6361,Z864,Z864⟩,⟨Z1750,(R Z7782 u104 104),Z1750,Z1750⟩,(R u53 Z2754 53),Z3692⟩,⟨⟨Z1098,(R Z6847 u64 64),Z1098,Z1098⟩,(R Z2002 u47 47),(R u57 Z2928 57),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z5288,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1288,(R Z7182 u104 104),Z1288,Z1288⟩,(R u46 Z2362 46),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z577 68),Z6022,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R Z7455 u104 104),Z1476,Z1476⟩,Z2668,Z3441⟩,⟨⟨(R Z940 u3 3),(R Z6491 u64 64),(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z1817 u67 67),(R u117 Z2787 117),Z3763⟩,⟨⟨Z1123,(R Z6916 u64 64),Z1123,Z1123⟩,Z2056,(R u121 Z2944 121),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5582,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1327,Z7243,Z1327,Z1327⟩,(R u111 (R Z2452 u79 79) 111),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6150,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1533,(R Z7530 u64 64),Z1533,Z1533⟩,Z2710,Z3534⟩,⟨⟨(R u4 Z987 4),(R Z6565 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u68 Z1864 68),(R u117 Z2843 117),Z3827⟩,⟨⟨Z1158,(R Z6958 u64 64),Z1158,Z1158⟩,(R u46 (R u42 Z2154 42) 46),(R u121 Z2977 121),(R (R Z4852 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4857 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1164,Z6992,Z1164,Z1164⟩,(R Z2212 u47 47),(R u57 Z3000 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5595 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,Z7257,Z1336,Z1336⟩,(R u46 Z2469 46),(R u111 Z3245 111)⟩,⟨⟨(R u15 Z707 15),Z6202,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7577 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2717,Z3550⟩,⟨⟨(R u68 Z1004 68),(R Z6600 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u117 Z1900 117),(R u117 Z2848 117),Z3835⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4885 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1206 u32 32),Z7044,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u42 Z2254 42),Z3052⟩,⟨⟨(R u65 Z430 65),(R (R Z5639 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1386 91),Z7334,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2560,(R Z3312 u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z6306,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z7703,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2741 117),Z3641⟩,⟨⟨(R u117 Z1059 117),(R Z6685 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1957,(R Z2909 u104 104),Z3880⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5119 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,Z7150,Z1235,Z1235⟩,(R u111 Z2334 111),Z3098⟩,⟨⟨(R u4 Z548 4),Z5812,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1435,Z7423,Z1435,Z1435⟩,Z2634,Z3373⟩,⟨⟨Z895,(R Z6398 u64 64),Z895,Z895⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7807 u64 64) u104 104),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u53 Z2759 53),Z3721⟩,⟨⟨Z1107,Z6886,Z1107,Z1107⟩,(R u111 Z2021 111),(R u121 Z2933 121),(R (R Z4793 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5349 u32 32) u96 96),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1300,Z7190,Z1300,Z1300⟩,(R u111 Z2432 111),(R Z3180 u64 64)⟩,⟨⟨(R u68 Z587 68),Z6070,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z7473 u64 64),Z1495,Z1495⟩,Z2683,Z3472⟩,⟨⟨(R u91 Z958 91),Z6526,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u4 Z1831 4),(R u53 Z2809 53),Z3784⟩,⟨⟨Z1128,(R Z6926 u104 104),Z1128,Z1128⟩,(R u121 Z2121 121),(R u57 (R u42 Z2949 42) 57),(R (R Z4838 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4872 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1176,Z7002,Z1176,Z1176⟩,(R u111 Z2220 111),(R u57 Z3011 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z5605 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z7264 u64 64),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u111 Z2487 111),(R u111 Z3257 111)⟩,⟨⟨(R u15 Z713 15),(R Z6230 u64 64),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1567 15),Z7634,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u53 Z2725 53),Z3586⟩,⟨⟨(R u68 Z1012 68),Z6622,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1909 117),(R Z2880 u64 64),Z3858⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4890 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1211,Z7071,Z1211,Z1211⟩,Z2278,(R Z3075 u64 64)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5648 u32 32) u96 96),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u91 Z1390 91),(R Z7361 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2585,(R Z3316 u96 96)⟩,⟨⟨Z811,(R Z6326 u104 104),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z7747 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2745 117),Z3661⟩,⟨⟨(R u117 Z1067 117),(R Z6730 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z1974 u104 104) u110 110),(R u57 Z2916 57),Z3884⟩⟩,⟨⟨⟨(R Z251 u2 2),Z5176,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1270 121),(R Z7166 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 Z2350 46),Z3102⟩,⟨⟨(R u4 Z557 4),Z5914,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z7439,Z1450,Z1450⟩,Z2658,Z3413⟩,⟨⟨(R Z911 u66 66),(R Z6426 u104 104),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1789 u3 3),(R Z7818 u104 104),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2780 117),Z3732⟩,⟨⟨Z1115,Z6901,Z1115,Z1115⟩,Z2033,(R u121 Z2937 121),(R (R Z4822 u14 14) u78 78)⟩⟩,⟨⟨⟨Z334,(R (R Z5513 u32 32) u96 96),Z334,Z334⟩,⟨Z1315,Z7194,Z1315,Z1315⟩,(R u111 Z2439 111),Z3206⟩,⟨⟨Z599,(R Z6098 u64 64),Z599,Z599⟩,⟨Z1499,Z7481,Z1499,Z1499⟩,Z2691,Z3493⟩,⟨⟨(R u4 Z973 4),Z6537,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u4 Z1837 4),(R u53 Z2820 53),Z3791⟩,⟨⟨Z1143,Z6935,Z1143,Z1143⟩,(R u121 Z2128 121),(R u57 Z2953 57),(R (R Z4844 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4876 u14 14) u78 78),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1180,(R Z7008 u64 64),Z1180,Z1180⟩,(R u111 Z2228 111),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5621 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),(R Z7292 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3293⟩,⟨⟨(R u15 Z722 15),Z6253,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u91 Z1590 91),(R Z7659 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2731 53),Z3593⟩,⟨⟨Z1023,Z6634,Z1023,Z1023⟩,(R u117 Z1917 117),Z2892,Z3866⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4895 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1221,(R Z7106 u64 64),Z1221,Z1221⟩,(R Z2290 u106 106),Z3088⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z5687,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1394,(R Z7383 u104 104),Z1394,Z1394⟩,Z2602,Z3341⟩,⟨⟨(R u65 Z845 65),(R Z6346 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1729 42),Z7761,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2751 117),Z3686⟩,⟨⟨Z1088,(R Z6787 u104 104),Z1088,Z1088⟩,Z1984,(R u57 Z2922 57),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5246 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7178,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u46 Z2356 46),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z564 4),Z6002,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,Z7448,Z1473,Z1473⟩,Z2665,Z3424⟩,⟨⟨(R Z916 u66 66),(R Z6470 u104 104),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1814 u67 67),(R (R Z7836 u64 64) u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2784 117),Z3741⟩,⟨⟨Z1119,Z6909,Z1119,Z1119⟩,Z2052,(R u121 Z2941 121),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5519 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,(R Z7201 u64 64),Z1322,Z1322⟩,(R u111 (R Z2449 u79 79) 111),Z3211⟩,⟨⟨Z645,Z6138,Z645,Z645⟩,⟨Z1509,Z7510,Z1509,Z1509⟩,Z2703,Z3506⟩,⟨⟨(R u4 Z982 4),(R Z6546 u104 104),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u68 Z1854 68),(R u117 Z2834 117),Z3806⟩,⟨⟨Z1155,Z6941,Z1155,Z1155⟩,(R u46 (R u42 Z2147 42) 46),(R u121 Z2973 121),(R (R Z4848 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4880 u14 14) u78 78),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1189,(R Z7036 u64 64),Z1189,Z1189⟩,Z2242,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5630 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1379 91),Z7299,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3301⟩,⟨⟨Z758,Z6286,Z758,Z758⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7681 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u117 Z2737 117),Z3620⟩,⟨⟨(R u53 Z1039 53),(R Z6666 u104 104),(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R u46 Z1935 46),Z2900,Z3875⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4901 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1231,Z7132,Z1231,Z1231⟩,(R Z2294 u106 106),Z3094⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z5728,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R Z1420 u32 32),Z7412,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2608,Z3355⟩,⟨⟨Z882,Z6364,Z882,Z882⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7786 u64 64) u104 104),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2755 53),Z3696⟩,⟨⟨Z1100,(R Z6862 u64 64),Z1100,Z1100⟩,(R Z2003 u47 47),(R u57 Z2929 57),(R (R Z4787 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,Z5308,Z281,Z281⟩,⟨Z1289,Z7183,Z1289,Z1289⟩,(R u46 (R u42 Z2365 42) 46),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z6028 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z7456,Z1479,Z1479⟩,Z2670,Z3465⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z6492 u64 64),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,Z1818,(R u117 Z2788 117),Z3775⟩,⟨⟨Z1124,Z6917,Z1124,Z1124⟩,Z2083,(R u121 Z2945 121),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5589 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z7247 u64 64),Z1328,Z1328⟩,(R u111 (R Z2453 u79 79) 111),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6162,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1535,Z7537,Z1535,Z1535⟩,Z2713,Z3540⟩,⟨⟨(R u4 Z989 4),(R Z6568 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u53 Z1874 53),(R u117 Z2844 117),Z3828⟩,⟨⟨Z1160,Z6973,Z1160,Z1160⟩,(R u42 Z2160 42),(R u121 Z2979 121),(R (R Z4853 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4869 u14 14) u78 78),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1165,(R Z6995 u104 104),Z1165,Z1165⟩,(R Z2215 u47 47),(R u57 Z3001 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5596 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z7259 u104 104),Z1337,Z1337⟩,Z2472,Z3246⟩,⟨⟨(R u15 Z708 15),(R Z6210 u104 104),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z7586,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2718,Z3582⟩,⟨⟨(R u68 Z1006 68),Z6602,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u117 Z1903 117),Z2857,Z3837⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4886 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),Z7048,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2267,Z3072⟩,⟨⟨(R u65 Z431 65),(R (R Z5640 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1387 91),(R Z7342 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2576,(R Z3313 u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z6309,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R Z7732 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2742 117),Z3642⟩,⟨⟨(R u117 Z1062 117),(R Z6688 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z1971 u104 104) u110 110),(R Z2910 u104 104),Z3881⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5121 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z7151 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u111 Z2336 111),Z3099⟩,⟨⟨(R u4 Z551 4),Z5828,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1436,Z7425,Z1436,Z1436⟩,Z2639,Z3375⟩,⟨⟨Z897,(R Z6400 u64 64),Z897,Z897⟩,⟨Z1765,Z7810,Z1765,Z1765⟩,(R u53 Z2760 53),Z3722⟩,⟨⟨Z1110,Z6890,Z1110,Z1110⟩,(R u111 Z2023 111),(R u121 Z2934 121),(R (R Z4794 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z5350 u32 32) u96 96),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1302,Z7191,Z1302,Z1302⟩,(R u111 Z2433 111),Z3197⟩,⟨⟨(R u68 Z589 68),(R Z6078 u104 104),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z7474 u104 104),Z1496,Z1496⟩,Z2684,Z3488⟩,⟨⟨(R u91 Z961 91),(R Z6530 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u4 Z1833 4),(R u53 Z2810 53),Z3786⟩,⟨⟨Z1129,Z6927,Z1129,Z1129⟩,(R u121 Z2123 121),(R u57 Z2950 57),(R (R Z4841 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4873 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1177,(R Z7003 u104 104),Z1177,Z1177⟩,(R u111 Z2221 111),(R u57 Z3013 57)⟩,⟨⟨Z387,(R (R Z5617 u32 32) u96 96),Z387,Z387⟩,⟨(R u91 Z1370 91),(R Z7266 u104 104),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u111 Z2490 111),Z3259⟩,⟨⟨(R u15 Z716 15),(R Z6232 u64 64),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1568,Z7641,Z1568,Z1568⟩,(R u53 Z2726 53),Z3587⟩,⟨⟨(R u68 Z1013 68),(R Z6626 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1911 117),(R Z2881 u64 64),Z3860⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4891 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1212,Z7073,Z1212,Z1212⟩,Z2285,Z3085⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z5657,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u91 Z1391 91),Z7365,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2599,Z3317⟩,⟨⟨(R u1 Z814 1),Z6329,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z7753 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2747 117),Z3680⟩,⟨⟨(R u117 Z1069 117),Z6755,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z1975 u110 110),(R u57 Z2918 57),Z3885⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5222 u32 32) u96 96),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u121 Z1271 121),(R Z7172 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u46 Z2351 46),Z3103⟩,⟨⟨(R u4 Z560 4),Z5970,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R Z7443 u64 64),Z1469,Z1469⟩,Z2660,Z3417⟩,⟨⟨(R Z913 u66 66),Z6442,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1793,(R Z7821 u104 104),Z1793,Z1793⟩,(R u117 Z2781 117),Z3735⟩,⟨⟨Z1116,Z6902,Z1116,Z1116⟩,Z2038,(R u121 Z2938 121),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5516 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R Z7196 u104 104),Z1316,Z1316⟩,(R u111 Z2441 111),(R Z3207 u110 110)⟩,⟨⟨(R u15 Z615 15),(R Z6100 u64 64),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1500,(R Z7482 u64 64),Z1500,Z1500⟩,Z2693,Z3498⟩,⟨⟨(R u4 Z976 4),Z6538,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u4 Z1838 4),(R u53 Z2821 53),Z3797⟩,⟨⟨Z1146,Z6937,Z1146,Z1146⟩,(R Z2131 u106 106),(R u57 (R u42 Z2954 42) 57),(R (R Z4845 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z4877 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1181,(R Z7021 u64 64),Z1181,Z1181⟩,Z2230,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5622 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z7295,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3295⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z6262,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u91 Z1592 91),(R Z7666 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2732 53),Z3594⟩,⟨⟨(R u53 Z1027 53),Z6646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1919,Z2894,Z3868⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4896 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1224,Z7109,Z1224,Z1224⟩,(R Z2291 u106 106),Z3090⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z5693,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z7387 u64 64) u104 104),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2605,Z3351⟩,⟨⟨(R u65 Z849 65),(R Z6348 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u2 2),(R Z7762 u64 64),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2752 117),Z3690⟩,⟨⟨Z1090,(R Z6805 u64 64),Z1090,Z1090⟩,(R Z1998 u47 47),(R u57 Z2926 57),(R (R Z4780 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5267,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u121 Z1279 121),Z7179,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u46 (R u42 Z2359 42) 46),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z6006 u104 104),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R Z7452 u64 64),Z1474,Z1474⟩,Z2666,Z3427⟩,⟨⟨Z917,(R Z6489 u64 64),Z917,Z917⟩,⟨(R Z1815 u67 67),(R (R Z7842 u64 64) u104 104),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2785 117),Z3756⟩,⟨⟨Z1120,(R Z6911 u104 104),Z1120,Z1120⟩,Z2053,(R u121 Z2942 121),(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5520 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,Z7229,Z1325,Z1325⟩,(R u111 (R Z2450 u79 79) 111),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6142,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,(R Z7511 u64 64),Z1518,Z1518⟩,Z2704,Z3530⟩,⟨⟨(R u4 Z984 4),Z6549,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u68 Z1859 68),(R u117 Z2835 117),Z3823⟩,⟨⟨Z1156,Z6944,Z1156,Z1156⟩,(R u46 (R u42 Z2149 42) 46),(R u121 Z2974 121),(R (R Z4850 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z4881 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1192,Z7037,Z1192,Z1192⟩,(R u42 Z2243 42),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5635 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1381 91),(R Z7301 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3302⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6294,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1659,(R Z7687 u64 64),Z1659,Z1659⟩,(R u117 Z2738 117),Z3632⟩,⟨⟨(R u117 Z1053 117),(R (R Z6670 u64 64) u104 104),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1937,Z2903,Z3876⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4902 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1232 u96 96),(R Z7136 u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2295,Z3095⟩,⟨⟨(R u91 Z535 91),Z5732,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1424 91),(R Z7417 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2611,Z3357⟩,⟨⟨(R Z885 u2 2),Z6370,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1761 u66 66),(R Z7790 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2756 53),Z3710⟩,⟨⟨Z1103,(R (R Z6873 u64 64) u104 104),Z1103,Z1103⟩,(R u111 Z2014 111),(R u121 Z2930 121),(R (R Z4788 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R (R Z5327 u32 32) u96 96),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1290,Z7186,Z1290,Z1290⟩,(R u111 Z2428 111),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z581 68),Z6034,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,Z7459,Z1481,Z1481⟩,Z2671,Z3469⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z6493,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,(R u4 Z1825 4),(R u117 Z2789 117),Z3776⟩,⟨⟨Z1125,Z6920,Z1125,Z1125⟩,(R u57 (R u42 Z2086 42) 57),Z2946,(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z5591 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,Z7248,Z1329,Z1329⟩,Z2454,(R Z3237 u47 47)⟩,⟨⟨(R Z650 u78 78),(R Z6168 u64 64),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1544,(R Z7566 u64 64),Z1544,Z1544⟩,Z2714,Z3545⟩,⟨⟨(R u4 Z990 4),Z6570,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u53 Z1879 53),(R u117 Z2845 117),Z3829⟩,⟨⟨Z1161,(R Z6976 u104 104),Z1161,Z1161⟩,Z2189,(R u121 Z2981 121),(R (R Z4854 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20258 ok20258)
