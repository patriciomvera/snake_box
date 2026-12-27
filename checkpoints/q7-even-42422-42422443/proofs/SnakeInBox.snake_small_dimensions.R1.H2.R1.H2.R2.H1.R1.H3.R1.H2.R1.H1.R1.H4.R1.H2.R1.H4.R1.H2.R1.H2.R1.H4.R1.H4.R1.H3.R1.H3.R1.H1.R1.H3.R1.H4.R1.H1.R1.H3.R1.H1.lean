import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s34790 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3514795) (lf 936853188714823742) (lf 155655)) (node (lf 3825541159) (lf 963864884028997660) (lf 3825541159) (lf 3825541159)) (node (lf 1679563) (lf 9371909855430677545006) (lf 1679563) (lf 1679563)) (node (lf 8523735119) (lf 1044959919126413348) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 125353386082332) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1035945568885194780) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502292552) (lf 1116994970222854202) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549861) (lf 936836692819181580) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 1144009971790233646) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270054) (lf 1026907583170478110) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14765605018) (lf 1144052852273938496) (lf 14765605018) (lf 14765605018)) (node (lf 141304358953151) (lf 855787293226024980) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 52228882915343) (lf 1035941173053407310) (lf 52228882915343) (lf 52228882915343)) (node (lf 1441187619047669808) (lf 918828888426643500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 135805189808295) (lf 124807187365900) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 104466222415934) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1044956072446328924) (lf 1597579)) (node (lf 15637815465) (lf 1116988373152940060) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 1135009369000722484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 124807187726392) (lf 17248936145) (lf 17248936145))) (node (node (lf 81000834017453136196747268) (lf 918821194328277022) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015105904783) (lf 1144050653250650140) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564237461) (lf 9371873833230728282170) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 8117459182130410602508) (lf 2089207) (lf 2089207))) (node (node (lf 10256777031044749778950) (lf 138547391594548) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 136351858360472) (lf 9298086841542593069086) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332689936415) (lf 9150621000632472748108) (lf 53332689936415) (lf 53332689936415)) (node (lf 3514795) (lf 846766899965755414) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 125353251864672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15369543875) (lf 1144008871808598060) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 1022425976594284558) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 990900780410830918) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 927843783054671900) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 1144026463994478644) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153052362329948336) (lf 1022425980218163268) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 96217938927759) (lf 1134993976576671774) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 6862972508620426952734) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 9372062984415078187066) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283577) (lf 990879888481943566) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 855786745484361882) (lf 9150620975343705309214) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843875) (lf 1035945568885276758) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 103364831690778) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 1144039658604183652) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 7527109347266800336942) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 124807187447830) (lf 1958125) (lf 1958125)) (node (lf 3162439) (lf 1153018272636338212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 95666437472284) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 139646432968732) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 136347495694388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 140752723837016) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 1135001673023848492) (lf 9731956877) (lf 9731956877)) (node (lf 12819308723) (lf 1134993975837884446) (lf 12819308723) (lf 12819308723)) (node (lf 53332287348809) (lf 1026938369496236096) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756268) (lf 1153030365788028942) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550660251) (lf 963882479503720524) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 1116987273641361452) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 1144052852273938528) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162395) (lf 103365234393126) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284114751620) (lf 837756396002066460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094345) (lf 1135002771931004974) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 124807321747518) (lf 8389500973) (lf 8389500973)) (node (lf 3342673) (lf 855787295105073200) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 1044939579771912254) (lf 286739)) (node (lf 7046766629) (lf 1116987273641295900) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1135002771931267118) (lf 13893197963) (lf 13893197963)) (node (lf 2089199) (lf 1022424878693253158) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 136348502523932) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 125351037239324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502259728) (lf 7896125300132025040954) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 846766899294666764) (lf 8523817079) (lf 8523817079))) (node (node (lf 801725406134829203) (lf 9060220980) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1107989973884518550) (lf 1144001175226941470) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332555702301) (lf 9298086866831360507980) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754603131070) (lf 1153049057888632852) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 52231030431759) (lf 1144027563506122759) (lf 52231030431759) (lf 52231030431759)) (node (lf 1597507) (lf 7896134299634698403884) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1022431474018287628) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 118759873577048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 1153029269497610302) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 4295393308) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 117653516058676) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709713) (lf 124807321976894) (lf 15906709713) (lf 15906709713))) (node (node (lf 918813498284261508) (lf 963857190736281630) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 6862963501421172195358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482261) (lf 9298122885732774887482) (lf 16443482261) (lf 16443482261)) (node (lf 2039929) (lf 720658413281001486) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 102263641604154) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104751532957843482) (lf 8486466131094915432478) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418591) (lf 8412679181188222074958) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 846777895082197014) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802154638) (lf 136348502524000) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412634141899923931268) (lf 9371972904725949218860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 140752723230734) (lf 16712016073) (lf 16712016073)) (node (lf 3440955) (lf 114359947477072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1035930175722176540) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1035941170838618164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 1044959921273897028) (lf 958563) (lf 958563))) (node (node (lf 6420178585566483398790) (lf 94566925893676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 112156629106752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 1153011674090078222) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563877013) (lf 113258757996608) (lf 14563877013) (lf 14563877013)) (node (lf 16912982202) (lf 9372062969021915398174) (lf 16912982202) (lf 16912982202)) (node (lf 1859779) (lf 9371972927815693402198) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 87971265757210) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 1135033558861054054) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 8412553062806469427246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 1022435872735952918) (lf 1958115) (lf 1958115)) (node (lf 3342663) (lf 140750106165284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 102263507337244) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 1035940071326973980) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 1144039658134208564) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 17181728862) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 95666437521454) (lf 10805715085) (lf 10805715085)) (node (lf 12819308695) (lf 7600896314765679738910) (lf 12819308695) (lf 12819308695)) (node (lf 12691900403601495359512) (lf 1144031961552699456) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719037) (lf 846759203250028564) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15944730714125) (lf 1035940073407561804) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 7896044227642150830124) (lf 12819325087) (lf 12819325087)) (node (lf 9003056068993060733092) (lf 9372063008604333998182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490077) (lf 855780696961564720) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 963857187447488540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 9150503890549486485550) (lf 14564270279) (lf 14564270279)) (node (lf 1941709) (lf 124809066578008) (lf 1941709) (lf 1941709)) (node (lf 3211609) (lf 1153025970023153712) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 990900782289879110) (lf 1204357)) (node (lf 11342766245) (lf 837765192095219740) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 9372080992216517935150) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 1044959919260631078) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 774706006252159006) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 139646433230876) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 9150503897146556252218) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 855787292689154060) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 117656670355508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023605) (lf 9150503881753393463326) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810637) (lf 8486466156383682871372) (lf 1810637) (lf 1810637)) (node (lf 17249067257) (lf 828750302433181718) (lf 17249067257) (lf 17249067257))) (node (node (lf 88521357615247) (lf 1026938371710943318) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624729795) (lf 963864884700430380) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 140752723214348) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 17181409440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 6442876956) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 138546787123252) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906513073) (lf 124809066807384) (lf 15906513073) (lf 15906513073))) (node (node (lf 1171471) (lf 1026907585385365534) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7895981169550786134046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184308372) (lf 1116994970223116346) (lf 134155184308372) (lf 134155184308372)) (node (lf 13872496543863466164280) (lf 1153006176531857422) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910037) (lf 963872583764852794) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 1035914782559698974) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018385) (lf 9371909873022863589454) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 936852086653059094) (lf 3326217) (lf 3326217))) (node (node (lf 10805821592) (lf 139646433230855) (lf 10805821592) (lf 10805821592)) (node (lf 98530627489893313900199942) (lf 95661807009838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 1022425976996937748) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 140751985180760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 3473791) (lf 335889) (lf 335889)) (node (lf 11068532857727317475340) (lf 112155286831132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784583) (lf 117654187327540) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 124807858077766) (lf 974947) (lf 974947))) (node (node (lf 7600842271574514024582) (lf 927836090164428844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466515) (lf 9297942726354516951070) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1144026463994478656) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360888) (lf 1153018271159943182) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 126452763508800) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 783720899605282860) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 9372081014206750490710) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277077) (lf 140750106083354) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 1135043454599921784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 9371783754641110941742) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 124805308432410) (lf 1859755) (lf 1859755)) (node (lf 3539277) (lf 1153018272770555942) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1646737) (lf 9060220956) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 113256140750876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936862535504150670) (lf 1144050653250650164) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131109) (lf 720657313635139596) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 927837189676056622) (lf 14027071633) (lf 14027071633)) (node (lf 16577405079) (lf 8486340030305348829214) (lf 16577405079) (lf 16577405079)) (node (lf 14564384921) (lf 138546787385408) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204125884) (lf 103364831641620) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1279072873654468628) (lf 1144026463994478599) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200551866527) (lf 9297996777246626889772) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 1022398488668962828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 855785095008075832) (lf 3227941) (lf 3227941))) (node (node (lf 15503532199) (lf 1116979577059786780) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 927837187193028654) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 17181728928) (lf 15906676909) (lf 15906676909)) (node (lf 3342681) (lf 1153040263674527792) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 140751448539216) (lf 1204359)) (node (lf 11879653541) (lf 963865983540641820) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 963872580610506804) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 1022424879364341808) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217805837) (lf 86870478716958) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 1117019159478976540) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 927843784262795322) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 140750105968652) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 126452763508788) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 927828391100006430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690001999) (lf 1026932871938179148) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326211) (lf 972865490509299734) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282383) (lf 1135024762768031830) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953832472922519257092) (lf 1026915279752134700) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196222757233557544) (lf 124805308334094) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424565) (lf 1044939577892864062) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 138546787024924) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 112156629106740) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248690353) (lf 1022424880303865918) (lf 17248690353) (lf 17248690353))) (node (node (lf 81605370651179753903570950) (lf 1116979578067157022) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215908654132681310224) (lf 9150359766565317345310) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721043) (lf 9150620990736868098106) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303956299993) (lf 855771899660582926) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 8486529181489698734110) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348688) (lf 1144027563506270286) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260685) (lf 1044938477710147606) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1117018060839911524) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 95663954493486) (lf 113812943986883) (lf 113812943986883)) (node (lf 909355) (lf 124805308399638) (lf 909355) (lf 909355)) (node (lf 3522881) (lf 17181179998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594503) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 125351036977180) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 1135024762163740724) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 1044959922079203408) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 1026915282100977708) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 918821190502875166) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135254427492502) (lf 1117005965339246656) (lf 135254427492502) (lf 135254427492502)) (node (lf 1040507) (lf 103363623239694) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 139646903238720) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356146207) (lf 94562295382060) (lf 35738356146207) (lf 35738356146207)) (node (lf 107598678076771388835266596) (lf 1135033558256894048) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 103365100175396) (lf 3227927) (lf 3227927))) (node (node (lf 125905692598437) (lf 1144052852877934716) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 95663954591790) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 124805711134758) (lf 8389501029) (lf 8389501029)) (node (lf 3490127) (lf 103365233852454) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1135020364117164060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 963872580610555962) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564533) (lf 720660612170072076) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 1026916381478387758) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 918821190502973470) (lf 12819161239) (lf 12819161239)) (node (lf 14832722075) (lf 1135033558256894016) (lf 14832722075) (lf 14832722075)) (node (lf 14093884496544902529086) (lf 87970863104020) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 17044242358287) (lf 113258623926350) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551768223) (lf 1026915279751872556) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805324288199) (lf 1022407284762116108) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211559) (lf 990893083829436472) (lf 3211559) (lf 3211559))) (node (node (lf 8486285992611741450374) (lf 94561490010140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9371873826633658515502) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1022421580024102948) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 855787295641944120) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155659) (lf 3375461) (lf 972881985733853246) (lf 155659)) (node (lf 7046766631) (lf 94564442800156) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1026916379263762478) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 140752723410980) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 126452763508764) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1117010363385823260) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 1135009369000771642) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072821) (lf 990879888347725836) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 1144009971924451374) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270038) (lf 1035914782559436830) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1654938) (lf 7896134317226884448332) (lf 1654938) (lf 1654938)) (node (lf 141304358887615) (lf 972880883537870868) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636696838159) (lf 1117005966212005966) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926223028280) (lf 8412634126500250615852) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076870068535266394310) (lf 1022421578413490188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 107764757299268) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3424627) (lf 140752253845596) (lf 1335443)) (node (lf 15637881001) (lf 1135002771930857500) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 1144016568389681204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248936113) (lf 1022424879901212728) (lf 17248936113) (lf 17248936113))) (node (node (lf 81000834017453136398098436) (lf 927828393583034398) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015105872015) (lf 1144052852273938460) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449493) (lf 963872581281824826) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 8560280119092047478796) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 139646903238708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 9372062994310682837068) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 846767999477399574) (lf 3547567) (lf 3547567))) (node (node (lf 720663361889681550) (lf 126452763508832) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13758963909) (lf 8486529189186280128556) (lf 13758963909) (lf 13758963909)) (node (lf 16712016101) (lf 1022431474152505358) (lf 16712016101) (lf 16712016101)) (node (lf 3309881) (lf 108862389338182) (lf 3309881) (lf 3309881)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 963872580610506780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 963883575726948404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362061512880) (lf 1022431477776384068) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 113810124972175) (lf 1144001175697211422) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 783713200876404766) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470535) (lf 9372080998813587701818) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641238745) (lf 87970460450830) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877015) (lf 1144016568860000314) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 9298194927933650157598) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 1117010363385905238) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 855771900465889306) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 1144039658134208519) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 7600896323561772761134) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731)) (node (lf 3211591) (lf 855787294299766820) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 95666571690012) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 963882476215304220) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 138546787385396) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 1044959922884509788) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 1135001672419213319) (lf 10805715087) (lf 10805715087)) (node (lf 12416606375) (lf 1144001175226843166) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769431) (lf 1035945568885194816) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756252) (lf 1153040261392826382) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12550627475) (lf 112159112298572) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 1135001672419278892) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229124) (lf 9371981942711529554020) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244315) (lf 91270203293734) (lf 3244315) (lf 3244315))) (node (node (lf 1026915284316102788) (lf 86865713807388) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047159881) (lf 1144009971319963694) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 124807724400708) (lf 7315497005) (lf 7315497005)) (node (lf 3342675) (lf 972880885416919088) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 140750240579646) (lf 548899)) (node (lf 3825606697) (lf 1135001672419213340) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 1144009971320225838) (lf 1663171) (lf 1663171)) (node (lf 1958095) (lf 1022425978204897318) (lf 1958095) (lf 1958095))) (node (node (lf 10403045515) (lf 138547525812252) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 126450683084828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 918836585008037946) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 7969732107153134878732) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 112159112134708) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7600977379558972555294) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 9371873843126332932172) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204243271870) (lf 720660612841160726) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10551960982613777399822) (lf 1144027564110495822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4765294659) (lf 927836087681400876) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1022435872064864268) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408175) (lf 120958896832604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1153049060707205182) (lf 1089541)) (node (lf 3959791659) (lf 112155286732828) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 6442975284) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906709681) (lf 124807724630084) (lf 15906709681) (lf 15906709681))) (node (node (lf 7527046280383705464964) (lf 86870344859678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 774706001621647390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 9371909862027747311674) (lf 16443285653) (lf 16443285653)) (node (lf 66528440295481) (lf 846759202847375374) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642899) (lf 918836587491065914) (lf 14429642899) (lf 14429642899)) (node (lf 11585104749883086422042) (lf 9298122870339612098590) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364353055) (lf 8486466157483194499150) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227913) (lf 855787293360242710) (lf 3227913) (lf 3227913))) (node (node (lf 855771350710796430) (lf 138547391594592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 124805308383252) (lf 16712016041) (lf 16712016041)) (node (lf 3473723) (lf 140751448309840) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1116994970222805020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 1117005965339246644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 140752723673156) (lf 958547) (lf 958547))) (node (node (lf 7600770206283894702214) (lf 837764097616855084) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 783713203023888414) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1035940071326974016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956054201) (lf 846767998940528654) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416458905) (lf 117656804573248) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198956) (lf 9372080983420424912926) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 9298194958719975735382) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 140748227035162) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 1144040758115811430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 8486340039101441851438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 124804636852246) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 1153025969217847332) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646725) (lf 102263641554972) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 1117004865827602460) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 1117019159478976564) (lf 131405666967695) (lf 131405666967695)) (node (lf 135256306630834) (lf 140753059471464) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 11879456909) (lf 837765197128482862) (lf 11879456909) (lf 11879456909)) (node (lf 16577454265) (lf 7896044219945569435678) (lf 16577454265) (lf 16577454265)) (node (lf 12691900407449987383320) (lf 125351037239360) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304224522429) (lf 7010438369321756573716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237069845) (lf 1117004866700378188) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 837764095133827116) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 9372081023002843512934) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359007) (lf 96767761432624) (lf 3359007) (lf 3359007))) (node (node (lf 10847144904496058220550) (lf 86867861291036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 9298077843139431333934) (lf 15638012103) (lf 15638012103)) (node (lf 1941677) (lf 124809335013468) (lf 1941677) (lf 1941677)) (node (lf 3227993) (lf 1153029268558086192) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 108864268386374) (lf 1335429)) (node (lf 11879653543) (lf 95661806960668) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688581) (lf 102258876825652) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 140752723427366) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 783713205506916382) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 1035953265466703900) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 9298077849736501100602) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 936852085981970444) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931263069331460) (lf 8926265396) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279119913) (lf 9298077834343338311710) (lf 66524279119913) (lf 66524279119913)) (node (lf 2072797) (lf 9150548943038434689100) (lf 2072797) (lf 2072797)) (node (lf 17249050873) (lf 103364831658006) (lf 17249050873) (lf 17249050873))) (node (node (lf 105014166282395) (lf 1035945570965700694) (lf 105014166282395) (lf 105014166282395)) (node (lf 1017924579749298371) (lf 8412679162496524402732) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 66527500754985) (lf 1022398488803180558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 882809991307231294) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 125351036878876) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 139646432968756) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248886993) (lf 127558584074344) (lf 17248886993) (lf 17248886993))) (node (node (lf 43433863553039) (lf 1035914784640122910) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 774706003769131038) (lf 1450033) (lf 1450033)) (node (lf 134154915709076) (lf 1135009369001033786) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466033208) (lf 792721504877281294) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 1116979577060327454) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 1035941170838765646) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 972880883672088598) (lf 3178765) (lf 3178765))) (node (node (lf 10805821584) (lf 139647037456480) (lf 10805821584) (lf 10805821584)) (node (lf 98531217785703672605851654) (lf 918829986595897390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 1022431474555158548) (lf 893003) (lf 893003)) (node (lf 3375425) (lf 120957017243740) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598033) (lf 3506559) (lf 598033) (lf 598033)) (node (lf 11068532859376786243596) (lf 113254932676636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523106831) (lf 1026938369496236084) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 1044959921408114758) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 963864887183458348) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371729702649489375262) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 963883575726948416) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 1153022669206519822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 136348368306240) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244527) (lf 8412499018511429255212) (lf 35738356244527) (lf 35738356244527)) (node (lf 64328208785445) (lf 1117018059967332448) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293461) (lf 747687708834709540) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 1144050653720461432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 918829986595995694) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 1022424877887946778) (lf 1663147) (lf 1663147)) (node (lf 3359055) (lf 1153022670817132582) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384601) (lf 112155286536197) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1026933971449659420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1144052852273938484) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131061) (lf 846758103201513484) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 963865986695086126) (lf 14027202705) (lf 14027202705)) (node (lf 12819259559) (lf 9150422816960100646942) (lf 12819259559) (lf 12819259559)) (node (lf 16711885001) (lf 139646433230912) (lf 16711885001) (lf 16711885001)) (node (lf 1139544861982818492) (lf 855771900063236116) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1279072873654468620) (lf 1144026464598868044) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819226783) (lf 918828887084367916) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1022399588180606988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 882806692772347960) (lf 3260709) (lf 3260709))) (node (node (lf 11745419427) (lf 1134993975837704220) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 8486430111093989425198) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 1022408385884373028) (lf 16980484301) (lf 16980484301)) (node (lf 3342685) (lf 1153042462697816112) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 118759873036376) (lf 1597575)) (node (lf 12416524453) (lf 95663954444316) (lf 12416524453) (lf 12416524453)) (node (lf 59929625501773) (lf 102261024309300) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248936169) (lf 1022425978875985968) (lf 17248936169) (lf 17248936169))) (node (node (lf 80999653353768227677749252) (lf 837756401169678366) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 1135033558256893980) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482329) (lf 8486430117691059191866) (lf 16443482329) (lf 16443482329)) (node (lf 2040055) (lf 7231979437793722482700) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 136348368306228) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11511308769138242289688) (lf 8412643126002923978782) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 69825498701911) (lf 1117004865827766348) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 990879889018814486) (lf 3416479) (lf 3416479))) (node (node (lf 87421577519247) (lf 1135024762902249558) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940561512800755716) (lf 1035922479141093420) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257893) (lf 1022413881966198798) (lf 15638257893) (lf 15638257893)) (node (lf 3473717) (lf 140750240350270) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 139646432870428) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1035940071326974004) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362330144976) (lf 1022431477373730878) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 81605370723237347941498886) (lf 1134993975837704197) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215908654132547092496) (lf 9297933719155262193694) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232775721031) (lf 9298194943326812946490) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 891800696679612430) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5973155865) (lf 1035930177802911802) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844221098) (lf 9150611968144450551838) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401457315920) (lf 9371972923417646891086) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 140750106050582) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 1117018059967332359) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 1116988373152989230) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 1022407285433204758) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 6789194542823244169252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 86870478536732) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 126450682822684) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1144031961552699444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 140752723771472) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1035922481221517356) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 927828389891833886) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270018969750) (lf 1135020364117164096) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007675) (lf 140750105985038) (lf 1007675) (lf 1007675))) (node (node (lf 10671579283) (lf 139647037456448) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 918828887084269612) (lf 69823350956079) (lf 69823350956079)) (node (lf 130307766132933) (lf 1144040757645852768) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 90170691665956) (lf 3277079) (lf 3277079))) (node (node (lf 774711505958748292) (lf 774706000279355420) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 1026916379263500334) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 124806382223408) (lf 7315693645) (lf 7315693645)) (node (lf 3178833) (lf 140750106181670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 117656804573212) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1144027563506122780) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 102261024358458) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 828750301762093068) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127763) (lf 1035923580733145134) (lf 1812127763) (lf 1812127763)) (node (lf 16577454231) (lf 927828389891932190) (lf 16577454231) (lf 16577454231)) (node (lf 1802442) (lf 1144040757645852736) (lf 1802442) (lf 1802442)) (node (lf 14093884496544902398014) (lf 1044923084413141012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 34636696870935) (lf 113258758144078) (lf 34636696870935) (lf 34636696870935)) (node (lf 1144019321196232862) (lf 1135001672419377196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288167) (lf 1022408384273760268) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 101165807943736) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 837764092583575580) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 963865984212058158) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 1022424878559035428) (lf 8523735143) (lf 8523735143)) (node (lf 3440993) (lf 1044938479991849016) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286731) (lf 3391845) (lf 990896384243367998) (lf 286731)) (node (lf 3288670245) (lf 1026915279751708700) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1035923578652721198) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 1022413883576811558) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 126452897726492) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 1135024762163740700) (lf 34637770743823) (lf 34637770743823)) (node (lf 12396576851988690042896) (lf 1144016568389730362) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 87970326233100) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 102263507337268) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 1116979577060065310) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810525) (lf 927853679867445324) (lf 1810525) (lf 1810525)) (node (lf 140754603131118) (lf 140750106034196) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 52228882882575) (lf 1135020364721520718) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926223028272) (lf 9298077842039919706156) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 1022424876948422668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 108864268927046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3539315) (lf 17181409374) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1144009971319816220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 112155286831156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040730801) (lf 1022431476971077688) (lf 16040730801) (lf 16040730801))) (node (node (lf 112711552835723) (lf 927828393717252126) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458745999) (lf 6420241643651337650206) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482309) (lf 8486466146488078221370) (lf 16443482309) (lf 16443482309)) (node (lf 2023655) (lf 720657313769357326) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 139647037456436) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 963857188119035934) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 9372081008709192351820) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 846773497035620374) (lf 3383707) (lf 3383707))) (node (node (lf 855771900802187414) (lf 126452897726560) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15369576645) (lf 9150611975841031946284) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 1022438071222370318) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 972891879459455056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 102261024309276) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 113256140750900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153051262549885104) (lf 1022435875822960708) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 113810124955787) (lf 1144001175831429150) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 7527055295275178770462) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 927853678659469376) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 1044923084010487822) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805780629) (lf 112159112134720) (lf 10805780629) (lf 10805780629)) (node (lf 12685099180) (lf 9371981904228622581790) (lf 12685099180) (lf 12685099180)) (node (lf 1876195) (lf 1135024762163822678) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 891800697484918810) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1144039658738401380) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 7896044228741662457902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941707) (lf 1022425977131155478) (lf 1941707) (lf 1941707)) (node (lf 3260743) (lf 972880884611612708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187973) (lf 8925904924) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 112156629106716) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 139646433230900) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 140752723869788) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 11879456911) (lf 11879456911)) (node (lf 12416606359) (lf 837756396404949022) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348761) (lf 1117010363385823296) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065690716) (lf 1153049057485979662) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550627467) (lf 112159246516300) (lf 12550627467) (lf 12550627467)) (node (lf 69823216607263) (lf 1144008871808237612) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041039229092) (lf 9372063007504822370404) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 140748629737510) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 918821190502694940) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 7896125293534955274286) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 124807858618438) (lf 1941733) (lf 1941733)) (node (lf 3424599) (lf 103365904941104) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 140750643232836) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1144008871808172060) (lf 7046832169) (lf 7046832169)) (node (lf 1663115) (lf 9371972905825460846638) (lf 1663115) (lf 1663115)) (node (lf 1958063) (lf 1022431475763118118) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 139646903238684) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 136347495694364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 8412634134196832010298) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 8117315066942334484492) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 113258623778868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542185) (lf 7896125284738862252062) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718491165) (lf 963882476886474828) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304359002361) (lf 846761402407534614) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10551960982613777367054) (lf 117656670437462) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5570617411) (lf 8412643133699505373228) (lf 5570617411) (lf 5570617411)) (node (lf 57731273498697) (lf 124803965763596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457327) (lf 12617777246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3424633) (lf 1153030369411907652) (lf 106501)) (node (lf 3959808043) (lf 113254932578332) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 125351036977204) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919761) (lf 124807858847814) (lf 17248919761) (lf 17248919761))) (node (node (lf 918828891447050372) (lf 86867861291015) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 7527046288075924013086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134155184308420) (lf 1026922976333529146) (lf 134155184308420) (lf 134155184308420)) (node (lf 66527500640313) (lf 1153003977508569102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429708439) (lf 927843786745823290) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124557991190806554) (lf 9371909846634584522782) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051161) (lf 9150548944137946316878) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260681) (lf 882808891124514838) (lf 3260681) (lf 3260681))) (node (node (lf 88521290481808) (lf 138547525812320) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687899719) (lf 9372080991117006307372) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150634525732254580904) (lf 124807187431444) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 990910676015480920) (lf 3506491) (lf 3506491)))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 11068532859376786292772) (lf 1135009369000722460) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 1135020364117164084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 1022431477910601798) (lf 958515) (lf 958515))) (node (node (lf 7600842263877932630150) (lf 94566925991980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1532083) (lf 8486285987109820284958) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215052822) (lf 1117004865827602496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136904835801273) (lf 1153012773601722382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942553) (lf 9060483136) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198956) (lf 783720896652492844) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 9298276023513268551766) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 1153018271965249562) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 1144040758250029158) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9150422825756193669166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 1044959918186889238) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 140748494979108) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253521) (lf 8926003228) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 1144026463994478620) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 1144040757645852724) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 720654015100207116) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 95666437619758) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 837756398552432670) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 126450683084864) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204256988) (lf 720660612706942996) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237069837) (lf 1135019265209892940) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911243935) (lf 8412553061706957799468) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 9372081032898448162936) (lf 1892455) (lf 1892455)) (node (lf 3391779) (lf 140749300826160) (lf 3391779) (lf 3391779))) (node (node (lf 10847144907794660253702) (lf 1026907583170199580) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399365) (lf 9371864819434403758126) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 15235022942) (lf 16980484325) (lf 16980484325)) (node (lf 3277145) (lf 1153030368069730352) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 140750777450566) (lf 1597573)) (node (lf 12416524455) (lf 918829986595848220) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 918836583665713204) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 1022418282294476848) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 783713205641134110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1135032458745249820) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 9371864826031473524794) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114800375) (lf 972880883000999948) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876947) (lf 125353251864628) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 9371864810638310735902) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353229) (lf 9298122895628379537484) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885304) (lf 855771900197453846) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88521357582479) (lf 1035945571099918422) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1022399588314824718) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326257) (lf 990896382364319806) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 126450682724380) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 927853678659469364) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248886961) (lf 17181409379) (lf 17248886961) (lf 17248886961))) (node (node (lf 43433863667727) (lf 1035914784774340638) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 8412490003615593103390) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184144532) (lf 1144016568389992506) (lf 134155184144532) (lf 134155184144532)) (node (lf 13872496542763149099064) (lf 828750301896310798) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972893719) (lf 102263507648570) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 1134993975838244894) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 1117005965339394126) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 990895282181603350) (lf 3195149) (lf 3195149))) (node (node (lf 88521290481808) (lf 1035953267547095140) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 927837185984856110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 1044959918052671508) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 140752253616220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598041) (lf 3539327) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 117653516058652) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1035945568885194804) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 140752723689542) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 94566926254124) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 837756396002246686) (lf 12550824083) (lf 12550824083)) (node (lf 135254427492550) (lf 113256140750912) (lf 135254427492550) (lf 135254427492550)) (node (lf 9187586568371679461560) (lf 855787292823371790) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10404098780955983101962) (lf 138547391594560) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356244511) (lf 9150368781461153497132) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076773038304280644) (lf 1144039658134208608) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 792723705108496420) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 1144050653854679160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 927837185984954414) (lf 5973286983) (lf 5973286983)) (node (lf 1071986468854513834) (lf 140752723329050) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3408207) (lf 855787294433984550) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646745) (lf 112155286536199) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1035941170838618140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 918836583665762362) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566565) (lf 720658413146783756) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 963865986829303854) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 9297996769550045495326) (lf 12819259543) (lf 12819259543)) (node (lf 16711884953) (lf 1144039658134208576) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 972865490375082004) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873654419468) (lf 963883578881130574) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114325167) (lf 963864884029161516) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1022401787203895308) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 936849888300892216) (lf 3309861) (lf 3309861))) (node (node (lf 15503515811) (lf 1144001175226662940) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 9150512897748741242926) (lf 15638077641) (lf 15638077641)) (node (lf 16980484269) (lf 1022413883442593828) (lf 16980484269) (lf 16980484269)) (node (lf 3318163) (lf 140749300285488) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 140751985410136) (lf 1204363)) (node (lf 15637749925) (lf 1026916379263352860) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1035930175722176564) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040927441) (lf 1022431476434206768) (lf 16040927441) (lf 16040927441))) (node (node (lf 81000833945388945089052676) (lf 86870344597534) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 1144040757645852700) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832836757) (lf 9150512904345811009594) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 855760901323079692) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 136347495333895) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622825) (lf 8486430102297896402974) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 1144026463994642508) (lf 53332690001951) (lf 53332690001951)) (node (lf 3449251) (lf 87970997321750) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031895) (lf 1144031962022789206) (lf 105014032031895) (lf 105014032031895)) (node (lf 13758931139) (lf 1116987273641721900) (lf 13758931139) (lf 13758931139)) (node (lf 136904835916005) (lf 124807187382286) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 140750643003460) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 102258876825628) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1117004865827602484) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144944) (lf 104460249186366) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 81605370723245044590043142) (lf 1134993976442454046) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702701) (lf 9371720695450234617886) (lf 11879702701) (lf 11879702701)) (node (lf 65427317923927) (lf 9371981919621785370682) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905775456473) (lf 936836692953399310) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268893333) (lf 1035930177937129530) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221082) (lf 9298185920734395400222) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401323098192) (lf 9372062995410194464846) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326221) (lf 792721505682587674) (lf 3326221) (lf 3326221))) (node (node (lf 87650737709102135901454371) (lf 1135032459349426276) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118211393151171) (lf 1144009971319865390) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 1022408384944848918) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 846773497975144484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 94566925828124) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 136347495432220) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364581849158054887438) (lf 125351037239348) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111830139851395718072385586) (lf 124809066037336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1116987274514333740) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 86867861471262) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254360244374) (lf 1144027563506122816) (lf 135254360244374) (lf 135254360244374)) (node (lf 2072701) (lf 1153025967741452302) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 927853682350473292) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823350956063) (lf 963864884029063212) (lf 69823350956063) (lf 69823350956063)) (node (lf 134705812644005) (lf 1135043453861691488) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 140748495519780) (lf 3293463) (lf 3293463))) (node (node (lf 8412490009117514285188) (lf 783713199668314140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1035923578652459054) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 124806919094328) (lf 7315693613) (lf 7315693613)) (node (lf 3211601) (lf 1153029267886997542) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006739467) (lf 9060483100) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 117654187327516) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 1026922976333267002) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114405) (lf 103364831576076) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 1116988374025961518) (lf 5570256915) (lf 5570256915)) (node (lf 16577257623) (lf 963857187447767070) (lf 16577257623) (lf 16577257623)) (node (lf 1802394) (lf 1135043453861691456) (lf 1802394) (lf 1802394)) (node (lf 14093884496544365527102) (lf 140748226986004) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 52228882915351) (lf 1026933973664432206) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738356228145) (lf 1144008871808335916) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108608413863) (lf 1022413881831981068) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 1044936279357980728) (lf 3260711) (lf 3260711))) (node (node (lf 2751782949) (lf 94562295316508) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 9150548926545760272430) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 1022425978070679588) (lf 7449927759) (lf 7449927759)) (node (lf 3473761) (lf 140750106329144) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548875) (lf 3424613) (lf 104466221875262) (lf 548875)) (node (lf 3825541157) (lf 1035922479140667420) (lf 3825541157) (lf 3825541157)) (node (lf 1695947) (lf 1116988373153349678) (lf 1695947) (lf 1695947)) (node (lf 1958119) (lf 1022418281623388198) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 136348368306204) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1144031961552699420) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502292496) (lf 7600977394952135344186) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 140748226920460) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 8926003252) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 1134993975837982750) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725987057741) (lf 9150512914241415659596) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153061708850118846) (lf 1153029266679037972) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 52231030431767) (lf 1144027563976278094) (lf 52231030431767) (lf 52231030431767)) (node (lf 175926222979120) (lf 9371864818334892130348) (lf 175926222979120) (lf 175926222979120)) (node (lf 9076870067985174806694) (lf 1022425976460066828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 114361827065936) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3252619) (lf 140753059151976) (lf 1597603)) (node (lf 1400875) (lf 102258474123292) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 113254932676660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919785) (lf 140752723574840) (lf 17248919785) (lf 17248919785))) (node (node (lf 774698310208405636) (lf 963857190602063902) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 774706000816341022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 9150548933142830039098) (lf 14832672917) (lf 14832672917)) (node (lf 2023639) (lf 1153002877996924942) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 102263507386426) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 8412679154799943008286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232641437727) (lf 963883576398102606) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178761) (lf 1153018271696814102) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802187406) (lf 136348368306272) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15369609413) (lf 9298185928430976794668) (lf 15369609413) (lf 15369609413)) (node (lf 136904835899561) (lf 124804099981326) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 990906277968969808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1026922976333217820) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 1026933971449659444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 124807723860036) (lf 974965) (lf 974965))) (node (node (lf 113811198828687) (lf 783720902088310828) (lf 113811198828687) (lf 113811198828687)) (node (lf 797232803100295312) (lf 7600842271570151194654) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151174) (lf 963882476215304256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185305) (lf 140748226936846) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416393365) (lf 113258623778880) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198956) (lf 9298275992726942973982) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 1144031961552781398) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 990879889287249946) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 1117019160351539302) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 837765194645454894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 1022431474689376278) (lf 1941675) (lf 1941675)) (node (lf 3293511) (lf 103365099634724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253509) (lf 9060122652) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 1026932871938015260) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 1117018059967332404) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023603) (lf 127558583386206) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 1144008872412823596) (lf 14026940559) (lf 14026940559)) (node (lf 12819308711) (lf 7527109338470707314718) (lf 12819308711) (lf 12819308711)) (node (lf 12691792317210438467608) (lf 1135024762163740736) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347548) (lf 720658413683654676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 837756402512576650) (lf 1026932874152804428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325103) (lf 837764092986343468) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 9372081021903331885156) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391773) (lf 103365905481776) (lf 3391773) (lf 3391773))) (node (node (lf 10846892702916925472774) (lf 927828389891653660) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 918829987938271278) (lf 14027399367) (lf 14027399367)) (node (lf 2072813) (lf 124808529707088) (lf 2072813) (lf 2072813)) (node (lf 3178841) (lf 140750106263600) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 972886383780364358) (lf 1138821)) (node (lf 7046897705) (lf 95661001654300) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1022435873809694758) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 139647037456412) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 138546787385372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448465) (lf 8486421110491804434490) (lf 14027448465) (lf 14027448465)) (node (lf 8523800679) (lf 1153018271025725452) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182728842672787832836) (lf 113258757996596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953542169) (lf 918821191845249054) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567320846287601692) (lf 8412679180088710447180) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 17249067261) (lf 792721505414152214) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357615255) (lf 117656804655190) (lf 88521357615255) (lf 88521357615255)) (node (lf 13356277955) (lf 9371873825534146887724) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 1044959917515800588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178801) (lf 127555966599272) (lf 3178801) (lf 3178801)))) (node (node (node (lf 172037) (lf 3449251) (lf 972886377472131142) (lf 172037)) (node (lf 3959775267) (lf 117653515960348) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 136347495432244) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919729) (lf 124808529936464) (lf 17248919729) (lf 17248919729))) (node (node (lf 918828891648401540) (lf 86870479077406) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 7600833264370896437278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960776175764) (lf 1035930175722487866) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466164312) (lf 720660612304289806) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7895918115861830975622) (lf 927843786880041018) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559979) (lf 1026907583170740254) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690051153) (lf 9298122896727891165262) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293449) (lf 891816090379272214) (lf 3293449) (lf 3293449))) (node (node (lf 88521290481808) (lf 139646903238752) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 837765192095268910) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 1022424877485293588) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 118757993988184) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204817) (lf 3441023) (lf 204817) (lf 204817)) (node (lf 11068532859376786292748) (lf 1144016568389681180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 1144027563506122804) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 1022435875957178438) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581174406) (lf 918828890909671468) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466531) (lf 9150368773764572102686) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 1135019264605519936) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 846773496498749454) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139161) (lf 125353251864640) (lf 14564139161) (lf 14564139161)) (node (lf 16912982188) (lf 783720897457799212) (lf 16912982188) (lf 16912982188)) (node (lf 57731139018789) (lf 9372062999808240975958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 972880883940524058) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 1135043454465704056) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 140752723296278) (lf 1859787) (lf 1859787)) (node (lf 3490125) (lf 846773498109362214) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384593) (lf 4295196679) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 963883575726948380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656582) (lf 1135043453861691444) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389599349) (lf 1152999579327774732) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 918829990421299246) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 8412553054010376405022) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 136347495694400) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609204256956) (lf 828750302298963988) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237020685) (lf 1144026464464650316) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866543) (lf 9150422824656682041388) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 1022395190134030348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 103366442352696) (lf 3195173) (lf 3195173))) (node (node (lf 11745435815) (lf 1035914782559158300) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 7896134300734210031662) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 127558583844968) (lf 15906676941) (lf 15906676941)) (node (lf 3293529) (lf 1153035865627951152) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 972891881338503248) (lf 1138823)) (node (lf 15637749927) (lf 927837185984806940) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 927843783054671924) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718383) (lf 124807187660848) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 86870344499230) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1144039658134208540) (lf 105015240155303) (lf 105015240155303)) (node (lf 1522263958621798418) (lf 7896134307331279798330) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 16712130791) (lf 103363489021964) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 125351036878855) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511056563710483300376) (lf 7896134291938117009438) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 16980353229) (lf 9371909871923351961676) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 891800697216483350) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282391) (lf 1117010364258517078) (lf 105014166282391) (lf 105014166282391)) (node (lf 55530505183301) (lf 9371909854331165917228) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757367775272) (lf 1022401787338113038) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375413) (lf 104464342827070) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 136347495333916) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 963882476215304244) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 17181728956) (lf 15638077617) (lf 15638077617))) (node (node (lf 81604190059559036492267526) (lf 1116979577932939294) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 8486276979910565527582) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 9371972912422530613306) (lf 1761367) (lf 1761367)) (node (lf 141303956300009) (lf 103364831592462) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3825410069) (lf 102263641866298) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 1144001175227203614) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348696) (lf 1135020364117311566) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 103364160110614) (lf 3244301) (lf 3244301))) (node (node (lf 10805772432) (lf 1035953267681312868) (lf 10805772432) (lf 10805772432)) (node (lf 98531217821735768226848774) (lf 963865983540690990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 140752723279892) (lf 909411) (lf 909411)) (node (lf 3440961) (lf 127554087092318) (lf 3440961) (lf 3440961)))) (node (node (node (lf 598057) (lf 95666437472263) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 6442975260) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104534031) (lf 1117010363385823284) (lf 52232104534031) (lf 52232104534031)) (node (lf 811091) (lf 124808529166416) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 1026915281966759980) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 86865713987614) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761685827734) (lf 1035941170838618176) (lf 118761685827734) (lf 118761685827734)) (node (lf 1024123) (lf 972880883135217678) (lf 1024123) (lf 1024123))) (node (node (lf 10404224881745549475850) (lf 138547525812288) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823350956091) (lf 837764092583641132) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076773038304280612) (lf 1117019159478976608) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 828752502127525924) (lf 3211543) (lf 3211543))) (node (node (lf 125905692565667) (lf 1144052852743716988) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 963865983540789294) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 124805576917028) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 990895283255345190) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646761) (lf 112159246352412) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1117005965339246620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 927843783054721082) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566517) (lf 846759202713157644) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675923) (lf 95666572099630) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 9371783745845017919518) (lf 12013854871) (lf 12013854871)) (node (lf 1117012018962432152) (lf 1117019159478976576) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529118) (lf 990879888884596756) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 963883579015348302) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 94564442964012) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 124805308317708) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 972878685319921720) (lf 3162407) (lf 3162407))) (node (node (lf 15503581351) (lf 783720896249823260) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 9298086850338686091310) (lf 15638143177) (lf 15638143177)) (node (lf 15906480301) (lf 124807187562532) (lf 15906480301) (lf 15906480301)) (node (lf 3375457) (lf 1153049059767681072) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 120958896291932) (lf 1335435)) (node (lf 12416589993) (lf 1035923578652311580) (lf 12416589993) (lf 12416589993)) (node (lf 59928820162573) (lf 1116994970222805044) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927409) (lf 1022435874480783408) (lf 16040927409) (lf 16040927409))) (node (node (lf 81000834017446539126980612) (lf 86870478815262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1135043453861691420) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 9298086856935755857978) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 7969876222341210996748) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777027746147745798) (lf 136348502523956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 9150512888952648220702) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 9371972922318135263308) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 140748227002390) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031887) (lf 1144031962157006934) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840311491) (lf 1135001672419639340) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016103) (lf 1022424877082640398) (lf 16712016103) (lf 16712016103)) (node (lf 3227961) (lf 936857584882286662) (lf 3227961) (lf 3227961)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 918836583665713180) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1135019264605519924) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469257216176) (lf 140752723623998) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 81605370723245044522893318) (lf 1134993975837704199) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702697) (lf 783713200071098398) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 9298276008120105762874) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956283609) (lf 972865489972428814) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805780631) (lf 1116994971095728186) (lf 10805780631) (lf 10805780631)) (node (lf 846779546229620890) (lf 9371972897029367824414) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 827491) (lf 9372081009808703979598) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 828750302701617178) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1144039658134208517) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 837765192497971246) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1022413882503069718) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293509) (lf 7010555471708161441828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 94567060045852) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 138546787123228) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 126450683084852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 1044959922616074328) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 1135001672419213317) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741415444) (lf 1116979577059967006) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777753) (lf 117654187327552) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 1153029266276384782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 963882479369502796) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 1026915279751774252) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 1144050653250650208) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 792724804620124198) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 86864908501020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 1116988373153087534) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 15235252384) (lf 8389501005) (lf 8389501005)) (node (lf 3260753) (lf 1153022671488221232) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1812045835) (lf 125353251864604) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 1026938369496236060) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412361) (lf 1035930175722225722) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 855771899526365196) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1135002772535476270) (lf 10134659219) (lf 10134659219)) (node (lf 855785096216887446) (lf 86867861569566) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14765605018) (lf 1144050653250650176) (lf 14765605018) (lf 14765605018)) (node (lf 115457101795695841518534718) (lf 1153018271562596372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636696870927) (lf 1035941172919189582) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441187619047669808) (lf 7896125292435443646508) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 131407143297191) (lf 1022418279878557708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 140749837697080) (lf 3309863) (lf 3309863))) (node (node (lf 3288670247) (lf 918828887084204060) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 9298122879135705120814) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 1022431475628900388) (lf 7449927727) (lf 7449927727)) (node (lf 3490145) (lf 882809993186279486) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ba38ed12f22721c748995143878606ca89dc6010df944e627f8c61146e142461e9137880240ca27fc4ff225e1c7448fc1b11f7113fe27f8351227513fe6308c6f226e13fc8978adf0e3a247c89c8c2f0e2a0dbc3818bbb22822d8411a85eb036237b42ea8407081a312c06880b51d85450636b85e1056a1b9489fc385227b20f441f87b4a263182c86144ff8a0a44c427f5137a26e44ee38a87ff8c1240d2390c7210ffd44e6897871d03623e5a89bc331225e1c7489ac1b11f1944ce0d88fb2a263141c2008c3ca25f449c1b485d3101943de1b490f6a25b1a0c25850e3859a438a895c2cd06d20cf2886c5e1221a1bda88ec6a709b91c7688e8c710e3a174c28181612235447638e85cd21d91c7638e911d18e243b61b590348e3b1c7462b911d18e2172c30a8c4b0a4e449c56f471da23a31c438e8adf225618548768c4aa257447463891298d3e44a287fd0ff187944a61b5870a8e3b0b3438e512782c2140a38ed11d18e21a7c1b8870b0e3a4496353812d0611447688d911d1019448e30585d4a24320bc427511f88121014014511d86d2446e56f852318c1446636c86df222f4394889511587861a8c2c3847908de0a8c07380c8a2271b6434785fb0df115d62a08574a22314ac8268c4aa21f151c30883c30d46161a886d0e50dc9442e1ba8706a213085c1088564a20f151c2a581f8902b1c9440a85bea20b1b9c881c5bf1076212c40a4403881a100a880c09302c6100e205802887ff100c1ff8028a1ff143451b50fda1fa213a877c5490a9600a2633c5f30bde31bc8778c66a1ef0b341a050f58d22149437b47cd903e1f32877c6750dc143a62fb90c2a1b71b6437c504f8a8a1a042f685648e3f1a9c09683028e3b1c7c3048c710e3a4404617471d8b82172438f821704221c7463790db0bb2413c63350e5a1be212286dc5c10b921c7c10b82110e3a31bc86d860918e243dc36b85f90df22124870c72510761b8286dc66d0cea1594633480d859a438238ed0f50b82173438f90ef16c243fc60f8c2f0422085c8748c670a7e079488090f7220631ac0f78bbb0e3a182c625471d8db617e487290db0dfe02d44278adf0e3a20342ba83ab075e43cc62b510383e21c7a877c71f21de182463890f78d1e07c463550efa1ea43bc87b510186b6440287bc71f0bf2079461790f7220307bc5dd50f78db208a487b50ff8686431287ec82f101943ee1168288902f205c2df50f9875e15d287bc35b056a1bfc86c8288a1e3207c40c50e386d20cea38fd0e30e3e07d4635471f8e3e1a3c87a50ed8a42318238fc56d21c6009c48f871f0c12182c6388c4b0a4a14ac62b8adf0d4e04b487984d907d20f1a827c6850ac91c7e8768c6f0dae150487181c70bf217240f2860d0c12182c5dd8c71189643c437f8849109e2144392871d0e3e20ec406878d0aea0eac1d78c570d4e43cc3358adf0cda02d4827828ea1eb182463850e98b92170487450f38d4e04b426e50f18b9a0d441b2836115be438460f50ef8c16312c30490e518e143b62e590328def1b6437b50e38c1a438a875c6830dd943a63408564a1cf053c19050e58a3e3182871c91f0c0e07e2870c1610681437e425883aa1bb207c3c650db8db208b41b0828f0dfe43663c6881f10a1435e06880cf003a01b409750d5863601643d0872d903a1cb2869c38f078d434601c8211037e077a867c0ef036d029e01a8263014d040e081866aa19b00dc168811683671a940d950cb806e051c03c457f8a8e15fc2ea50c9837e0772863c04b07220ff41e250c58426084413850c3846a1752860c61107fa17527a9c1ff040a3d4a85fc049042a01e285ec101028e045a85dd0a9015242e611885f7216f10042ea50b580960fac03c50b38a8e1a7433550b18202045a857d0a9015217dc13850ad8662059a855c0e9035942a601a80a68edf20e43b750a7829606d23e0c8370f8142961fa80788b6316c4373883b0e4a1e9441083250b7619722d8c5b10b6a428e32e8325104620bc3d44427a0ba16f421350a189be14da84fc61908f142760ad815f0051426e20583c6a133212c3d25097a0ea14d284ac12d0355424e23e83fb08494246284908f88fa14e2846c5150a01422e15a8384a0bb178c82e50898db20d84301822d0dfa418c19450578a7e19e42ee9056a10f04b426c50858a8a158a841c6a70cd542060e682b3049941fe1ab905aa0fb1004280507b8db20d8c0a9907984560ca23dcc855070a1c8e39187b8a0ef0fbc3675075a0821fda839c2cd0cd541c637285b5064941be20384faa0db15141d3856aa0d719dc2f086e0a0d30b3419d50678db2419a82fc6d920be1c9441d90510f4e1c6c42690678df61bf432385af0dc14146193864d20a1419629186d902a6142c82f872510761b8c323864d0df60c9c831c84d20c320fc3d3505f8db21e9442483270caa1bea82ec09904a1416e1658324a0b30b3411d833aa0af073c2ac505586220e0a829c47d0a694146194904f8b6a1b823edc73f106e1f6a826c4070a05205e41f8816a09719bc2ef86e0a093138c34690478ce60c443595045856a180c1ad83810df2410e3d990419096212281fc6830de540f604c8e7ca07702640b9503982a214020d9c5470c2607dc2c341b1836201b40d9503787220f3281ac6a10e1540ce28984faa06314641fd83af08b5) (ReplayFast.packedGroup 6 0x47e4470803b23ce26f40e78920a3f300d401c82bd046209ca22bc4571ebb00e47ae51ef8cf214fc2ee82b50452155c8f5c24d1f3b201c41787828aa70ad48f74457a42600ec8f389bd1f3a154c2a88035007219fc49081cf11c2115c8fc89550cfe115c47f920b0dfa167c4e485ff0076479c4de853f006a187c90b82c9059a250436d822d064a1eac40f88191d2716fc1fc84470baa25b412a841508223a4a851c6cd0965115e490869b016223fc4aa920b0dfa167c4e485ff0b1200ec8f389bd0a7e00d401c861d0c6e482413987ab044e174c11a881f1282203c40c86db0b7e485c851870713ae1a3c8f591e108ae0eac23c8984a14708d447f82f5214645a41bd52138076479c4de8035007224840e788e1242648548fcd1f90c81485633f88ff12aa482c37e859f139217fc1599215242f1a6c335521585920b344a086db045a0c9414590dd0f55484e01d91e7137a24840e788e10dfa00d401c863704e609e411a8348a147089c2ff83772146275c32991eb23c2130c1d584dd1331484634d853f006a00e401d866b05920b344a086db045a0c943d2884b100615542ed896d088e174c907c34904ed4836170866aa1470da41bb894113ae1b6c165868f21453e7601d8f9ca4170d6c8ff869513ad1e264258788a41300d401c8273044e08d44a086db064a481e16589209c2307f470846fd8cfe1bf2902c29505360d028e9c05923a6028a1bfc2d706fd480e306823b06ce0ac2900c06500d20b1a8ffc35106b6275c8fec6090e0d47ee01a80390c7a47e62e68272a3ef181c2c251f5807200ec7ab8f7d9efa153c7b946fd8dfa275c34a86090da218f438382b312aa0d44185836b06ea250447f892123e71b6c11682cb06fe0c948f6d0990f651bf637e89850c1618ec23d89ab23da1a1c34b8699139226642fd851b0dee212442587f723e300dc01d84b3096a137c2828534a3df08a414451ed8d9e47b40338065036e3ee28f6c9ab0a3613bc4cc46fd8dfa147c4d546fd889e47b4306863b0dfa25528f6c8ff089e1b6434d86d112aa0c2c1ad913b1092212c3d986fd0c8a0acc1c046fd80ca01ac37e8494a3cf15148f351eb8db2089c11a894106c21bfc165884d20c20c928f4c2cd06011bf64d5848b130a11ec20086fca3cf19f42d185628dfb147c30086d9006a00ec22591e7230e1bf437b89c906b61a1c2a3859f0c0e161447f863d052217528f3c50523172124425918aa3cb13bc26a51e3903e20228f0c5fb0ae11cae413872b00b1477e561836115c946e602c91b903a14776403882f1081476e14b81f8a3b3471c8e286d2a3af1f9c3aac8370ea947160a591c4a3ab0c7c03c47e98fd21d3641c874ca3a71cd439451d181ee04723cfc79f0f21473e1e48478a39b47341b0835717c1473660883531a01472e02380490611472633c8823905e208c32e47eb904e1faa39fc8370e7d1f763ee873590721cd28e3c14d238b03bc03c51c386a20c028e0c04700920c128dfc3f30d9d46f60788078a37713d436951b98ede1ca2396c0590e5a1fb28dbc14b036d46d61628078a367011415851b18e861dc64138770a35f27044e28078a35b039c03c51aba0860e028d4c14f00f1469e27784d8a34b0af48cfc60d055946761848301020a050409751958a1614e28c7c5e10dc943ae28990ea98cf03bc0da47e5905e1f9227fcc6709fe307a633cc67231d1f6640087d8a323053c10f80f300f144463dd87ae98cf319c8cf50ff903e203a633d111109620ec36d85d72322319c87f50f18b7e43c43d5511184561b6c3d28849234a31c48ca8adf06c60ca419281510caa444437d5195a34a31c48ce91a518e2469c12286dd064646541a6900aa34f08ac1b98bbb0c06468a8d2d1950b8245ba8d0c2b5051546562f38c6f232a467e2f58b60a3330f0c2c15195a32a31c427f8c1f2332464441d884b0f4a1b642e285c3045646848cf8c5723460d8c56f86a70a0604b427d815109b20cac24d82c90cd5468e42487a50df31b6437c8655064946863d2919518e213fc60f85c50b82180c3008bbb189618b423a80c7146e41ec56f519f9076212c424919518e213fc60f86d90d221be48cec357185d466663085e90bce30f42838c6ea32b46543878c6ea32b13fc60f919515be1b6c2eb85c50b8240d41a88375177608b48cc87a5109620ec372919b8a0a13ea8ccc6db0652054c51b5197a13220ea8cac5c123270ddc81a51918db6175c372518f8bce31ba8c6c83f0ff1462e3fb8538a31320ec3e9c84b0fa543e62a090f8a30f1a3c2fd86f6a30b039406551838b9e14028c0c3af0ae145fe28485e30132424a406c36d047620328bec21f064145ee2458472a2f30fc403c5177880214442804761906e1d828bac72d00b145ce2e985008f3f209c3cf517182c244aa3d1c7f50f4545be3508704838b07142ea47258e4a1e028b6c60d0c8145ae40c85bea2d3182438251678bd6101c89151658c1a0aa28b1c69f0e09458636b86910df5457e2e98502a2bb0d04201c2d305aa100c281515b880213ea38dc71b10794566166871ea2af08ec2ea515584760dbc30b870b0cce0d028a9c0c708e945461d38442a24344843f2514f846a438a8a6c5f5207d452e3d98384a2930c2c1c3471d82ca103428144ff89fe144c38e51478db21bf28a2c24102ca0cfa89cc07100ea)) (q (ReplayFast.packedGroup 6 0xd6c2f0907e9033176440c81cf00720d3c7e444178d3645a401d91e713821a6c8b4841712b1468e12a85d4882f10441bf84170bb219dc36b8901128608b416583532411105e34d8065007201a4209895912023bf416384169dfb0b340338065046a484c1a0816103590dfe34d84110cee1b5c01d91e700ca01a41bf894f11f245a44e0835b21be24e477e82c711ae1b14878c5e120fe26d286fc6030076479c11682cb064a1eac3d7881f0f761e3442a9113136a167c8fb86c52057079415982889dfb00d401c823504ee21fc7cd8037006a0cc474dcefd1d0e05a47a5437f8d361044032803900d217641bf82c70d8a15fc1a38e9b1032073c7ac4e9b8bb214fc01c8e9b1e0f073c7e44e9b8026003c12186d711ca232c46688c711b6182411682cb06a617fc2ea832507f243c22bfc5d9082615fc40c81cf1eb9206633b88cd118e236c407c35b20fd1b162cf86070c7915fe0328069058e00e44ac8901082f239415a81cf1f81104e1b591fc86ff3d7420885d90a7e1a6c33b86d7006a00ec1bf91fd0afe256447686030d8a249c11682cb06c20c943d287ab1096207c41d88190dce16fc28283f90896251420b84131d351b1634d805b002601a41668235101e167c0fc86c50601203e166834111da203c3c1c36502c222722bfc69b23fa176433b86d70f063c1c2bf859f139623ec49d835b2053180c1168fff8dc2437c8d1457f8dae00ec2bf9211205115fe8fd82b323fa00ec480894306a615fc12a8f939ffe4022783c69b23fa3c1c2cf89cb11f60d6c7cd4f07846a0b341a0803b1e0e3e4c814d02b0a9e40a2783c235059a0d048fe8f068faf207c3eb47838d3647f42ec867723fe487448089430f060d4c8fd85890dbd487683f921186b60d5c47547838bb214fc36b803b1202250c1a987830dbe09547ffc54f1ffd47fe034805b002615b40fc85d90d360b3411a8341060247bc78386c58d8a19aa8f7d07f1f270d6c1ae816111253c1e480880f128f0d640b088c2901f203c2a78f98901f00ec7c9437f8822176433b86d706a23c1c2cf837f11f62544407920b1275203e1a886770dae00d401c823504e60acc89f86e086ff3c1c2c483510822176429f86770dae00d401d837f11da17fc30f8927045a0b2c8f783248c3f23b42ff858906a2176429f86d700ca00d4007805b007208d41b5836904e62564064889d0c3e18dc347886d23fe1b9c421883b103e212c407884923c21bfc1d5852b08ee251a8ffc03500761414286844d12890dfe1a884110bb219dc83f837f1f970d247c846fd9cfa05a47a046df8bb214fc33b86d7006a00ec4a186fd120208b4165832507f21e9442588031076155437385050826112c4b7437f86a219dc36b8065006a003c02d8039046a0dac1b4827304ee032446182b3066222347e5837f0f6a26bc41f850b107a1b7a7e5c0371e133bb475281811df13c1e34d84111f964844783854f23f60acc1a885d9006e19dc36b91ff1e113c1e34d8f07242325448fb82e70cfe1b42905c22d0596482619290e1a1c21e92783d1fb05660d442ec8037007619dc36b8f0723ff1b8416b9117908e1c8c1c0457f9286272c480822d05960c94303858323ee15fc3d5863b08c6079440f89870f1a18141444fcb9f9640b488b51ef8f4a1eac425881f100620ec40c85550dce16fc282841307f2112c4a251178692409a83fc6d7222e1b823c1c03500761bf41fc85d50c1618944c384470f0540b634d82cd1fbb19fc3354fcb80d2016c009856d03f2115a3c1c3fb12dd1bf64a18901045a0b2c19285ff21e1115e2a7856d0d36016c00a803b00d619fc36784ef07923f742b7902c8823115c01d91e7137a10448fc88e1007224840e7834f1bed10464aa84570cca1bf42cf89c90b1200ec8f389bd00b6004c03488ff03f247fc490841111c215460e791ee882323fc2ff86650b9e17442c48065006a00e401d82730c6e111c4b684111282154490992188aa315446f044118bb619e429f86db045a0b2c19287a50f56212c40f8803103215542df8415082236222a8c8ff0b92173c032800f00b60da445e80c908ea261405a8d9888af00ec8f389bd08ae47e430686fd0b3e27242a8892112aa23842ee85890a7e19e42ab88030d36442c3c1884b13ae0acc3d2880b10921b6434785fb0ae607947e582a9044e08ec83f89409f970d448894e9385960b622a8d20908af23fc22b803912aa482c2a88fcb0076479c4de86fd0b1223fc4aa892123de238401a803924263a4c03390ce8aa300ec8f389bd0dfa167c4e488ff12aa482c49081cf11c24844034805b002607e422b8065006a00e434d92191282154436d822d059609cc19285cd0f5e1c1c3dd89d7243721548895219859a08d418483410602063c85352118076479c4de8921039e238422b80350072484c2a88e93869209e22a8c8ff12aa482c4a086db045a248416583250f56207c40c803b23ce26f40e788e10cf21bf42cf89c90bfe162429f80350c3e18dc33f92110aa23a4a909c06700ca0da40d6480985b2202440f879a88af484c22b91f90c1a1bf401d91e7137a0194007805b0f060acc3209219059a08ec1b383410baa0ab423281610195486601c9217868e3f223c1c8e10bba162429f89210cf2155c403882f0f060934113822b128248561668367069e0cea909c4572413) (ReplayFast.packedGroup 6 0x162006c71900191c5e38b800ca43b215437f513b8db244ea192c6db06490cb636d832c864f1b6c193432b8db60caa373c6d70dcd1b9636b86e4a0971b5c82546ff8db21bfa2abc53f0aad156629f8558a137012c84d5209809648228ffc04523fd21262f58848a30b01148c251f78a8e47da71fc48b1c7d469611891a4814f03ac05351098a8a4422869c04b21a543d630090f4a193084486450bd806e42f2858c037216107e602481f88793012c1e443cd80960f321e3c04b078d0f1602583c48797012c1e55037809640da0eec03903b9486e28a907c815b00d405640a9806a02a20e5c54b03950e4e2a48392822f00dc08b40cd808a0332068c04501a1161e2a38586825f011c09740cf808a033a064c0450191032e02280ca815700d405540af806a02ba2b2c5450ac915a62a285688b0b151c2c245838a8e160a0edc03903b5078e01c81e283bf00e40ef41e1807207821d4c03b075141ae36b906a8acf15142b3456b8a8a15aa905c0452415479e2f291e6a3f317ac8fc51078092441a90cc0c9011a023c2ea52178792152433552158cd60424808c5d10b9e02548774fd7a02215bc7eb52138bf615ca905c0e708ca47fa904c463213547fe04780caa3df08ec1b382aca39f011402482aa882f151c0fb8416a37719f42d186cea33317740e7824ca31b0b341b49124a1e31a6430585470b3e4662870c04b09ad437e2a585d103be09ca851c3fb08fa117a83bc67f2375212616288489a971a3c3488d4a9bf30c7c6fc4d379a6e147c28d8d2e9a6f34dc2928d448ac719f483b8562a0b71a6433f8fff89de1b4a204c0210812473a7b2c69909b13d6e0a681b69e0f050c0a086d29c7f182c1fe84749bf30c7403c4dcf99f20ebc6734dad8d3616ac18e86d092a33d6c77c82d71ef52126305848f0c811ebe3d787bb243520f636b90e0903308b43d2c3610f491e9e8c6883c8f4b180c3cdc6d71ffd1e3609b90d48e4b1c943d247858a7e200c3cb855705b2162418586d08dc319d42ec84578dae1b82208c547082d0a5e11a827280b7115c02d8906851b1a548fe405b88ae00ec8f3891508221b5c2ec86750dc220ec42588490f0a016c8fc828d08ae24141a3835720161a6c14b478580b6115c30689230d2a442a14bc351222624642a382968aff0264741445780b647e401d91e70072115c4a788cd039e0a3490b445780b647e422b828d068e38da22bc41100b647e4146834723f2183401d91e70d36442c22b857f138224e43c1c357201515fe01c857f1f92402c0e7835711951b7e3cd861f903e1e1222bc67723f200ec8f38351052e115c33b80390bb215fc83f8fc9039e236a2bfc0391e0e239222bc9c121e2235a14bc60d0b3e161414b86c486ff3f2478282d71ff90a3602d823b23f2485202dc4110076479c146805b06fe241c332854700ce019448a88e9120a1e342ec867506a6248c8fe8377036a3d921bfc05b051a104401d91e706fe19dc33286d7129e23b449385d908ae1b9c41d884b0f4a3bf41a8836123fa256222bc661006e00ec209c50509690dfe208867700b60a3433285470076479c033806506fe23e447d85d9243a24048fe8377036a37c21bfc41100b60a3433285470076479c01c837f23fa104c4e5894306a637e471c89c10a9e1b7a209c35b1c7d0dfe14685d1007200d402d841106fe0d1c13982b30cee1b5c01d91e7006e0d446db8e0305ae0e043da883f107a1e9c3708efd0bb224e21bfc5c90ba219840328037006a00e401d806904ee36b416390a30c79016e1bf89070076479c1bf894f00b601a414691070cca151c20880650826256422b857f243220622bfc5d10cd20d04332841312b223b43c18de088af484c1bf805b082200ec8f3894f0cea0a342a3895100d2441c332857f0c3e3d7422b8dee86ff0a34332854708220dfc6e74e219b5635dc6fac1691ba1373e01d91e70826245447489191246203e2ec8675101d36b601b8039128f36b46fb82d71c410dfe2088677051a19942e886690a8e00ec8f3841306fe251c1a8835b068223e447d85d923dd251e01c8e03006e36dc16b8e271c6e19dc2a38065001e016c71f836906620ba40648dd51b9e36a40bc88b120b622ca1bfc05b00d2441c33285d10cd2019448089c106fe37d490c8341128e3782814c3af1ca137d69098df086ff2404032803900d20b1c47281cf056a37d2146c4110076479c1bf90df051a241c3c6d2110dae245447489050bb219d4814428d920e437c36b803b23ce019402d801500d201ac34d82cd122a23a42ec867506b6180c8ff89190b3e181c2c286c50b0618ec0f282b3058e430c23183c5121a1b84421883d103e20fc3c687b5051a0e0405a830b112e0da438f51ffa1be23a41ad803b23ce24548fdc67520b5437e34d916912453d96007806500b6032447486d7002601a40fc86e11d8e20f441f87b51eca0a041c25043a0860e0a82dc5d920fd1b8e36b86e29dfb08b482d44178b3e1a5c8fb437f88221b5c01d91e70d36105c1bf8efd129e23e449c921121bd3bf6208806500d217648fd8efd058e1b1440c51fb8bb219dc36b88ed124e0d849054efd8cee1b5c01a803924224874370883b107a212c41f87a50f6a0e1415982730d8a089c82d893a86ff105c1bf84110cee00ec8f3806500d23bf416386c51032253c47c88d7136a))) (q (q (ReplayFast.packedGroup 6 0x77a9a3c55d03bd1cee02a805300ae07443ba87530e760434001809aa59b0154029800500124b32178c2f105ca19aa9a2c2f70cd54b3604d92cd021d4d0e35384d8a68303e40b4810ea67f014c02b828100fa07a404f87350ef14cf604280a8a67701f405c809d26731cd43a040ab815617c42ea825b0ac94cde6798cd10a0e340299accef199a141c67e533380da1252998c2d100514cbe03e80baa6134c243a1532d95962b1c28f8ad28ec703ec0aa811d0eb21d8a995c07f01360554994c7610e654c9e04180e101951be682090990df14c96334866506094c8e36d93210fe61eac42886f8a643194432c931fa1b64c768318324a63708640ef53198436077298bc0ef214d45e601d9178a62b16bc86d5313a3ba1552988c65506494c3e17582e723ed4c360a38320a617020405c53098eb2046a243c1ff03d912062408053090d4c1e3528586a60b180c116879aa60737bc980cdd90ade379297fc06d06414bf6190837700da032297dc68f222643f440d52f9821200a285dc3e521754bde13081dca5eb0d3c6ef52f3807600d4223518ba316451a978c2cd21054bbe331833ea5db439437252eb816a39b2964c2cd25914ba634d8fdca5cf43943715181a3020ab2972c61103ea161a971c74d0ead4b86159809704e94b7e30885d4a5bb038405752db8c061bfa96cc1791d714b5e3cc82daa5ab0d64969c0b51d714b4633786e2a59f026c966c7390ea14b2e1658326a5930d9c11d8340a58f1a2437d52c58bea0d0c37752c383ee0c223eec7dd013d4b062ef86e4a57f041409752bd8d420dac38352bb8c221a8c1e18582a573073c33c8556a56f0d9437d432d86c6451c37d85b90caa0cb295ac36525614ace32a86fea563180c8a3510b8d42185c88552af859e07e2956c23104e94aae11882aca55308c42ea52a7839e0b62952c3ab09b54a8e1a78f8086670ccc33552a1a23e1752931c61124c54a7e33b85e10dcd4a760418028a53719dc37350d78c0a435a94cc6770dc50a2e05a860505151cbe397883aa52f1cac3a15295871e12ca949c0b50c0a428a948c66f24454a3e2e98274a51b01bc03981aea5170724014528980e20ea2943c7010cd54a1603881b490671c84419479f8f3e0aea941c153064d4a0623d853884d709ac2ea527f8a46423a93ec2cb065549ee30c85d4a4f31fc43d452778df649d683a8536a0cb0d8c8325273846a0cea938c7a70a6d49be1ae86faa4db176433a86e6a4d702340685269810e42a2933c84524cb1da40b95263878611ba930d0330b8a43aa92fc5e108ad497687286f6a4b7138c29b52598ff21fdc38d90410dce16bc37b525783623e6a92ac4df0d5d494e8728456a4a30b247ee524f8386076a926c0e70559492e1c783c4a433144491a9219074e0fdc27b814909694676283922308fa4674422524988ae491e8cb83268b4b1f7c41445638b4a158a918c5ed2461491604580c8a48719fc27986d2a4831c6c415510587f6441291fc6710b161ac291ec147022d48ee04580d0a43317bc90c52398206045a91bc7290efe0ae291ac511074e12b2919c7550e3148c63409084a2a317bc8a8522f81164612916c08b019548ae08281668e0b1a5438252278802489a914c4072065489e28884faa44b0b2c19652238a0e48862ef86e6a43f17bc3429219874e4212412c47d1049484e11686e723c3465c19451db81ce033a8e9c61522c547462f985170dd9471607881aea33b1c8429a51058dae08b4882518f8cf61b428c0c0e300f145ae2ef85072231445627186aea21b185438250df81ca033a86bc2290fe511c62e58470a1770e3c1e450af8b161aba3c2c6790f0941e63089114a0e300b48e950518dae44322d8c6d70b61411636b9070a063011490c4efd8a8a437a204c0170811212e8e5919c907f00d485d4839806a42ba41bc6d720a120be36c90448ac715142b1482d8d264602413c50b1f1520962fe903090431504909481f8db63bf240ec03f23a1206e2a091e0902701248ed480b843e4712403c6db20f1201636b918e9003011c86b43298db60ca22aac53f0aa90436017810c8ae315042b841d38062074a0eac03103a9074601881d0873300cc1cc409f805a027a050c02d0141026e016809a813b00b404e40a3805a028a08fc03f023d047601f811c824700fc0914121807e048208dc03f023504460178110816f00f405b40bb807a02ea05cc03d017102fe01e80be817b00f405e41e9808207a20f5c04103d5079e02081e6822700bc089439b80660e6a0f6c04103d9043e017810e8767010c1d943b580860ed21d8c04307610ede02183b68df71b6437d45738a8215ca0dec83f03791d9e41f87668feb20fc402472f90961cba3efc84b10151dae425876a8efb20743be4773903a1dca39cc81d0e711d1640e87448f8b20743ef47bb903a1f123bdc8270ef51d6641387588e9f209c3a7479d8f761e723c3c7bb0f0d1f3e40087ce8ed320043b447f3903e45aa3f8c82f10591e6641787988f6320bc40344978f62125a3f1c7b10fe51f863d887f08f931ec43f047bd8f621f223c9c7f510251dfe3fa87928eef1fd43bf47758fea1dd238bc8390e2d1db641c87bc8e6320dc3bb465d904a1972397c8210cb916fe40d85be892f1f8c24b41bd8eda06f202cc73100b11ca639780588e4f1ca402c47198e4e) (ReplayFast.packedGroup 6 0x152c10e81dea8630b143204efd80ca01bc07680f31df91e4e3c98728a85f03b4320542d85024de2432c86510ce01e2a15c43328530fb41d454278b9e140a8e0c6650cd24702a12c5cf0a023b8e01b8ee2a847173c27d54218cca19a42a3854b06060c141b981f8a83f019403381b6a83b00ec01b84b4a83721348308326a83342f4258541786c21ebc40f5415832a0c0aa09cdeb1aee05b40b78dd127da36aaa08c14f00f2087c10d8272a81b0b9c368540b81da1252a03c1f9060946fe332866107ea46fa921c52516313ab60af9242934b14ac693498f8cca17242e78547008e011402589a509ba11e44c78ead12f54eae34793aaa68b086c0ef524382b643ba82dc6790a9e0b6272ecddd1bae0b5c6d54dcb9ca239742608dcaa0530af431e4ee58cc212c2771c101010a43ba770c1b7028a12c276fc06f01de03a477e4ed380de06da766c5f521d53ab6292902893771c3c8b4491d8dd613ea48bc35106a60d5c6038d5f0c2e40d2396c6810de5160630a903485ef00fc17b8eac89a71cb427342fd8b82171c15642f780823b346d480431dc20bdc2c0934500863b840208ecd05ee15f477285811b52198c34282ed21a23b4c764891d1dc6127c2518edf280e3a9a17bc0411d9a010c77080471b520bf417b82ed1da6245c26884d320b63b8c34290d124863b2448e8ee4922f3b4c0208ecd00863b8485d8edf137619fc34290d11d92490c772891d0a9e3b8c48b84a32815490e10b940c9377010c77090bb1da60104766921700ee0fa41f592431dc626ec8689401281f17c484249bb9dca3b7c7648569137550361f585ac923b1a1433f89bb0d5a3b7c48e84ab28170b5c753540981fe045a4ddc6ad0a9e26eaa03c2d70a9e245aa02c40708e9134e269866aa8073a9c16b8ed2a80306fc0ed51d18d0647429ffc0eb21513f3e1438fcea7fb077c868821d0b094fee0a28116a7f315ac10e9084a7ef17dc13b53ed829242c27e3ce971f8e09247f253e18d761b0433553d98bd24ece24980e9089143a67618f1d03063e5a50ec0e3248927de02380450355187630e8a128c8b058420193d88c3b187450c8fcd144a1a4489789dd0a520d7437d884f0fe227dc51181b10c8a3ee24fbd3b11f9a289489789dd06ba187450c86910a521bec426871b24be27dc42890ff27da16bc2ec85df143a28542a2840121d2181c3058a1f142e4ecc41653dba2be0cfa9ebc2cd27b144a60778f5a9f9b1824876461d943644a45128fcd14464f5c30e8841107621143f890410e42461c50f9227142a141c9ed8a1722764f8493f83510cc64f644ee53dba76243c495d93e31442162426f86890d5d18765078fcd0c3a288a894c60922513f367e68a2527a31c3c9e14fcd94364f5c9e88a210d321c4c33d92c51f9a13bc3674fcd941e27dc2d193c1143a073c7e653d18d064fd41a189f70d524f6c50f93d1143a151497853f58bce4f3a9e6c4110d8a4e7410993cca58b19ec962539d8c0e167c31d461da0d627dc2f58235276221844319223142a4fd4282840122ee058c0b290ef0baa18743708a1c8c3b153490f861d27394fd69d886e2a7e712cc21e84b0a7e31d143b253ef8d360c0a9e3d2530ded19163898a1314361a449d88a2109c64f1c35946438c8a170432153ed909a1c6c9d88456905b150441652bd8e1e4af29f5c60925794fa637392410d5d4f9e92086b2a7cb1c8429c53e387861a8c26a53e1a30e43d450f93db14314f7e34d9072a7bb0fec22d53db8a8e4bc29ecd12702c2174c1a045f38be6145c81f53d78a3e148c50b93d313b94f5633f92f0a183151c860506d8d0a41b29e9c16120994f4650993b114421a2c2c58a0f2753177418881cf2751169635785a50ae14f3e289903ea79b03cc16353cba1b616e419253c986223a4a9e3c311141d4f163509168a78718248b153c1843a078a9dfc3f107514ef62ce86d4a7770ebc87a852510a21f5c22d53b7a3da0e029d8d3b1276e287433c8a0ea76f4edc51185ed21d64edc3898a22a77308ac19253b78cee283a9d8d3b114414ed61d391e6a767162490f53b18ce6283a9d7c6a50cd54eb620583a8a7570d743dc90daa753155c35887f510554e9e82090daa74b142c37253a38a8a3f729d0c67708ad4e7e0b09176a73b17dc22183a714394e6e16492e8a7330e9c25a53978b56016c03c46c38d861af4335539582da05e499d539385ae07429c8c3c9078a431c96f538f8106038485480a9264e03249c6c3fd0c324d923a4c7bd0e914e2e30982a8a70b4e1438c444d81ee0442222c44d0b8a1112220c441086217523dfc7750f7d4e262b781e8a70f17c42b253858eaa1cc408d81e702ee09ec06453838ab610d41d4446d8aee11b41e353818af2133c1e4537f8b8e174c224537d8e6a1db404f839b048a15340f144778f7a1d7a238c47108ed4dee307870aa6f31ca43bf82b6a6ef01cc27b537580da13da9b9c11b0012079a9b8c6a10e114dbe32f84b0a6db05349b0936b80e206da9b4c5c10b9611229b3c5311fdd4d962fb92a8a6c710cc2585361829a13da9afc075036d4d7684c935b8f660e0a9acc0e91eb54d5e352861303ee16129aac5c50ba609c2183c42d0876175217fc3070cce0bfa9a9c13901ee130408f449f893e19aa9a8d23909694d3e083866aa69b03dc087534b821e4b8c40e53498386)) (q (ReplayFast.packedGroup 6 0x370424f83a909423ba424c8f351e1a05ac167805501f2043c3a5873f0ab6012c01d805305a200a4a6180830aee3aac1e3844f1e6e06049854087871e0f3c79883df1e660f8479c93810076370421a842f087e127c168804b08da1204043928a890317542bb8e3f078d10d679883df1e66126421a446d809611b42ea81c9011a00a221ac0ab26fe4fdc79a8e77081e3cc41f08f3907be3ccc790838f00960f3c6e084a11dd205bc2f4844927220ff42be84f11e463cdc0dd8435044608847948f2505ae092439d44359e6a14bc73b8ee902de45e421a8eab00fa543422a873d0f92120221acf351cee3ba40b780e51e4a092450140ab871e012c01d83cf1b8202ac21a8f3107be0f847998f392982157c10e9381093e12640e194f926d24dfc0ee83ff0bee175221ac561091610d22b0c38f079e53049679536886b54ec1e7924b21a61a8c1c784351b8210a41d3856121a247da2b0c21d0aee17540e081de886b10d42b083a8a59f0e3c79b80ab1cee012c01d805500a60f3c6e083a9094212642b08ee91e6a54ec227846708d2118c75585d500fa4b3c0e0953d2a7e1d2c048873f1e1a060405c52cf82de0154029824504664b3ca9e553f809601540298dc1089e119c23484630baa3aac0e0807d2a7a1d2c39f80bb017209ec0c4818104863cac19c8f0c81570e3c1e78dc12a7e3cc40768437075253043428561092a119c23194c3015554fe1c7804b00760f3c6e083df07c23ccc79c94c10abe08749c094f9093e070c0ee80a5005154f60b79341021e3c3407a8091005154ee1e784952a7303c478955379e660f8c79c553581e61252a99c60b07fa54c62f485d4a88b0b2ca55944505b554be281952d82c600a28dec13f237954ae3889168aa530c443709241247d549e14a937581ca40c2327c3fb0841132e0a281ac855f01c49ba42a7855e173415344c7898e05f426545bf8ca2193c2df5525981606cc6ad472d8bda1cb2a91c855228d10ee21d80852306530aa90c0e32459547e010802502ce1402a8ec0e92a37021485455198cde4f1aa8bcd371ac154563038582aa27410487a476182aa1d843a5548381ee520a906c3d907161144906534d82624d32a88c5e50ac9543e03e950ca0db17bc83641ed850e07b2769c0731da5543606a809caa1706ec0f35509860e02a2a83c3f300f1541608a94caaa070fa403c54bd810252f29cac41d2729540621b80a8a9ff05dc0d8546d81da51b20f6c56f03d953f622a80b884f3124c1d4426f84de171c13c54fb896e047aa7cc02329ef157c0ef4477823e11dc1da54f5829a1f72a79c191271d53c60a794cca9c305a4a7054ef87d60f22a76c3f709ed53ae0ed940f03bd53a621e80a8a9cf03a405454e5886e1252a71c0dd08320272a70c07f0139537e34f94aca9bb088c03c54db829a526e07181b4a90704c4a4d9482a9b3035420c845526754afe0c792bea9af01f406a80b8a9ab168c2f2863c85eb0bd417d866a851b1c4414654d387d20f12a68c08301c202a2906c4c507610bae175920ca99f23144618078a99b088c1904839810a20e2a65c011003201e2a64c00f002e01e2966c3f301e21252081c1170cfe040a3b8c05704924b340e987710ee61cdc3a8809b0006043aa63c2230b5953163088584a987021c04485d4a983157c1d454bf850e02daa00c211280152f622980b8a97705e414080b6a97305e49855481805e5202a5bc195271d0ece1c5856f076552d60cf9244813f01f420c809ea86317aca1854b38d061bc2a58c143257d52be07090a88fbb00d407480788edb0f6406c841900fa1f74242446588ca11ac2ea47658eca1ce404e439987a20e2c1d883990eda1f0aa56c6150e1552ae1a9881e853f19bc22b4295852a0a7c2ea509b89820472129c0f905ae0432125c24b0b6a094a2bec3eb0afa426a2aec55d21a152a60dd87770f461dd40e881e7056a0c5aa53c04107ae15bc39494a58eee07aa3f4c139021e1fa427354a38dd61c52942c14d250a4d82a50c1fd03760752a4fc22304361592a4ec4ef0cfe12ca9a5c13101ee05f40b5934aa9374b8c0875499892a525e2f4844aa92b023414a80cca14b03cc852549393ea27841b089dca92309c413b80eb0151523e2e885450a965224054806f01d6077c138548da18a204c181548b811643baa44c5d104ee4c6c13a54878cc20e5425954858262520e07b811aa8d719943348199032a0c22a34d4691c920f6472c4e11a8d638447005481a2ea1d44087547f807200d413b547d80fe026a98dc5450a964c6a9b5c07526d551ee06f80d71b4551e628b83a8a8ef19a43328300a8eb03bca39c145036d51c609f9324a8df051407481b6a8db10e4054546b8412080c6f9546987c20f7472151b9837646e2a33c01700ba02a2a32c6610965518e04180cca8c30aac1548373264d517e6f48ded0a62379aa2ec75b02394bfe03792fea8b701d403b8320a8b304fca2bc19703593b7e0328edea8ab064c0c78302a8a71da43d65451823a475c273544f81aa45d2a26d0b100be3b8aa04c13d2811512e39f80b6a893152c86881df00e6502499254478a8a151c11185ad00ea0c829a2c5450a964d12a22d0990f2d510e33084aca883153c6f1543fa1a24c92a1ec1412877199426c54399cd650de73086ad1c4d030e0618474a86b144ca1154338a8a) (q (ReplayFast.packedGroup 6 0x58487b558b8d2e160aac4c3fb0fe544162ef86052209561e2c49356ab0b012402585868efb079c3be875aab070544964558186b20a2aabfd0bb08dd55f60df81f8a0d30dac834557b86a240d2852c235214955e6058845caaef4d3c0b35575880e454a961c373258555ce1a99571845a0ca2ab7c5410bfa1fcaab6c5fd10290e7e013839f27f155ae30c84070ba955a60fb8300aacf1a940fb8304aacb064c0d6424f8c3e093a9dbd3b727ed558e0f291a8aac307941858300aabf183c34e8584aabb00e401a826eaab7185c1ba9034aab300840128166aaaf0ff422450b78bd242daaaac3590709554e04c85e3049d3bce1ac8f431de605a473f55518bc61fca78cc21f058d3afe78c81851d7d553e75b8f13030a3e3278dc16f1f153b9e7608f1b030a3eca752cee71df206147524e759d0a39b40c28e74887f1854876442f885e10fc2ea554da98602a2a48d491010a09daaa5c343229d552607580aea0b30d9c82c554796920c4457155458b1207342b2554380960f0401455418b96140a817c3af205d54fe0a1812ea71707dc9c552c38d4a4b0aa9ec27529a24aaaa9dc047008a06a2a9cc127005154de945922d01ce4da28c2c2a9230a0ac2884d10903f141a683485cd206945768af915ca7f315ac9fc81daaa570d742949160a2a718648a9551f84760db41a05519810a02b2a86c5eb0c8140ae303863f205647daa80c1f70d4a4d5c180858906161ac29edc16127b553e607f812ea9ef1b8441d9099208219d42ec9249065219542dc90daa9c3176433a8556a62b1a2433787b50f661c6c820931508ad53062068028a97b102c27d54bb856a08a48cc54af8bb614fc0e78229102a1e0482e54a98c1a08c415e85eb055243441384f25907616e479254a7846a41a2a4ac2310bd617521e2c3eb078944c62f5840722613a2604c8e88a91f1e1c4235489a4a6436aa31d3a1232e207aa25c2cb25054fde16593b8a72f16a49cb50798a8e41e29e4c20729514eee10194a6a75319e49d453958a1240ea90bc04b242d15de1f1857683db080c0f653938d1254629c8c0d927294e2604094baa707170ca4753218c024eea2dbc5b72641486634292189cef04d473b44ab87c612aa21ac1370869006e1f6801aa37b011c8de4253826e094a21dc43908754e0606c94bc87670f741d9509b826a426a04fc0d9013d4dee205951ea677035499d534784064e22949c207272548fe345923e8a87148494941bd8a8606f299fc21d29ed4cbe10e9346a5ef0fc4a604edf8b863b7a77ec5c31df94b962e19488905b17f441652cf8d4a4b9295ec0d5265d48d610c92f690431a1491a481d8d1e208240dc1311039204e347881a8f1f084c40942b981ae0ae4a25878e94231874508528b810652ba925c0e529290bde01e82f6a4130384a31458186ee16028f9c69d26f546c61f2924aa1a70f9486950c9807243228d4c619018e0ac2852c36b20d13ce633993c89e6b0d4c8f94f31857a4ab2796d111108e1b8a794c6952a553c9684c83249e470dac1464f218c124af2786c71325891c1e35087069dd316bc2da931e9d570a3c2de84608f7f087c8d4473d81da02ba2b4c6850ad10e6e1ee854f015242a4207824507361efc39e4e778982370607d811e8ee300fc09a872a8e7b080c2a781d38376074a35bc67d0ac915ee10b857b0d6e16b239dc60b0c7e171423a457d8c3211ca2bcc0f9027205ac0874577841e156e09d872a89e317ac31f44ab82761ab4275449f81d6546a240c0e5248911b62e685d308f110d616b811280ab015479683db1e6610d40a68f12886b10d40db8f1288cf03c40db446381da10e499e443580aa3cb41ec95391e61015602a8f2f07ae3ce41e9846d1e6110a62e085cd04e1006e01d80ed086e01e400d83a8838b1a6426e40ab81e23d6a02ac05509023ce41f18f33093213f2043c22121490156043838f009600ec1e78dc1086a39dc02a8ee90202128479983e31e72119c9c18429015600a40dcc09301221752055c38f079e0ea42a68685010e3ccc1f18f392706119c0558f211b8206e433581c90baa118c26c924a837306e41e784671b8215e424f9209038a3c8a214c3cf071e021c6e084a11e660f8c79c938308ce0404025803b085217540488029039212ac335857909160f1a02ac4811e720f8c799805509323cd202ac4351cee120479c83e31e6613c404380ab1e42012c01d805500a6015c1e7816f1e2605342ad87790aee103c2be87370e9e043c089800905ae3ca440590bf1e4a3c8c12487710b1a4cfc0f48eab04f6022c0c880c88afb543c04e8eab00f611a40c880ca8aef0e3c1d485618d0a54422adc05500a60f3c39a874d021e044c00182d701363ca4124880b1e4913c6a9c8086893f014c02b83cf0af20f1c31b844f08d23c9475582490502074c8d8932e88cf15dc23383c68903021c236c6331e7510d6043808501da5402043c0ab071e012c01d83cf1b823cc41ef83e11e663ce49c080870752127c2ad8435020e11b473b808500520724a4880ac88db3cc41ef8f33071e0f3c1f08f39010e126479a84a11dd20ea42a680ab1e42012c01d805500a605bc3b88f250442471c78944359e620f7c79984991e6a1284774805500a63c340b580f9021e1d4439c84351cee1074a7044359e620f7c79983e11e72021c1c783cf2702) (ReplayFast.packedGroup 6 0x24f664d893b127a1604353812d197a44945e58c7f195e489c64784d909de32e434495f7109a1c6c94892291975449609686a7018e0dcc0d49629224a07bc26c814d00f20fa41f98470a24b0dcc879912523520ef411e9330ac53031c30c80f101de58a284ac71b0dc911b6283871b253230721ddc5f907762f2c301919319790eee1bc8cbd0c02326caba8379197a180464d893d1276031c236812d06e606a4b5883bb0d4e123c03c814d09b111b684a8379197a180464d82bf08da07bcb32446d86f232f43008c9b018e24ec49e823908da0ef484e509586f232f43008c9b018e4252b58c4d708e20fcc0a6848f00f15abe31f86430bce1c52b56c35d149d46e60fe91b8a6e71d643bd9372ad5701f405b56a984c6127ab53c67b0dd95a961f7803b008a03943df514d86864532b51c14521615a862f4969f8e2a18f2ae6d5cd0dc13bbe73d816f1ddd5a761fe848b08855a6e00e806d022d592694f81cf2c92210293dc23b24f55a662de8424a3bb53848ee926cac83183411882bd2c8159663068231057a596413a5641ac820aaab2ec0f72901584e92086e08bdf1774b09437186e219121cfc5ef073d4e2606b9388ab8f1794ae3559d8d2259722bac68f0ae9111e2f48446a70b1744ace52b98bba4ae23eac0412709116e3ea845a9013177495c81cf10115a5e7d98ef902de3a12b4ac151064d5a4e1f98494ab7f1a74adf55b78bda56da2b3c59b0acd5a46063909ead1f11f4327568d8a424672b2fc22d0649491e92386e28d471a8cb2f503f8b8a40fab45d1dd0dcd5a2615e84f0ad0f162423d84f0ad0b0e3c1d456838b1240a62f5860d205155463009550ad03147c84753dd88fa4f72ae3c6072b8d299e2ef85d914cd59fe342921f074e162492a84acab3f172cacf52a18c164a82a28c13528a159f6a688474acf706fc99f55898bbe5622b3cc53f0bb659d2b3bc3a9096959d636d8603045a1fcab39d6490f5159c63f895dcacdf0fbc25a553d846254f22abc6710bb6155ab36c23104e1599630c9664acd708c430682bd055159a626c86a321a5599e30682aaaccb031c15556638a2613f241fd4c3107d59860a884fca0a7147c829565f87861372b2ec6010a4a1bfab2ac6032ca9596e11882aaa4cb49943d65659a9a20aaab2bc40d015159563008bf6aca72ba495d8af0aca33ba4a44564d845a5932b27c5eb0c79593619291970dcd588e3039622ac97171428056498f320b62aa1d5430b0d591e02380450341591601d803508954b5e96b8840ac87008c0b35641a9a209cab11c5e52c4558fe1fa8494ac7b08b4b1047978f2e0b6ab1dc6db04565542b1cc51509f555461fd95509f3b3e748cc55958d4a5652b1bc08529cd58d616582dcac670d9486d56318c02054c1b1852b28361bfab17c36327ed58b61658689263f0d84301822d263d58ae0dc8166ac53454c2e982acac4f02c41585625a132200a95bd5fb0b9613ea86cc65f06090a2e14590d9256d588e2cd863cac4318141fd8814ac3f173413a50858bca4212b0ec5eb04e5586e99896198816140aa60d4bd298213eab0bd04121324f2ab0ac5eb04e955b62a0956cac27162c95c45758bf615d23d2c22b0bc21e928f0d1e10dc55846116832a8e5f0b2c39793a0ac1f0d7ca3150878d4e421a998c2cf2661417e1ab905eac1b054cab9516389f6172c8b1547f8ba6102c206947f0051582e056951901121402b04c16109f9581e34f866aac0b1a7c27d84fd0b9e1034abb56038bce1c3c3765601abb25222417c3110d1220baaffc5e3264557f6304870aa64718041fd9322a76f0c449db46178c2e57ee34f870aabf3054482654f9827a53e2afbc35b2bd157d62f386f2a12b0dcc84a55f3818e0a9aaf8c373295157be11885eb057a54f2af6c1612a3d197636c865ca11b10040b0908cab2f56340b09596abd7031c71f55e98c06436aaf3c3732a01490e35291f6934b26942949242934b269459255d98c065762af2c5450d0241caaf1ca8f24da2a22af0c60d2171577e1648324abbb1ea4aee465d8b6e197441191112bbb213c9e545b78b7616daaedc35b178d06960d481a501160332aecc60117e13cb6796881ea5cf180c1ad92e721b5455e3069156abaf1784a4454958c1a5252aeac35706a6302aae9c16502c643baae8c81f1811573e1889444ab9b44f41c155cb86ee1c1a8fec6a106ee47f2ae4d0251db6061479d55c78b3618faae2d4ab15b9570e1aa8328aaaf17a42459556888f122c1fe84469a33177c68c54a78686529a41ac8350e460e0a939c2cd06d60d0c93955c1829a06d2adfc60f0b054aa62fa9435255156f61a983112b774d74a5543798d3e0de2adcc6810bda15aaadbc03b007215aa1bcc61706f21c2aadac40d015956ce02e8028ab6339f47c384191f0556be3568f8eab5b182ca689404ab570d4c56955a784624aac8c293272b4d44068c281f3220156a611d860d057a473c8fc836725920aa40b2816303e643bc8809494ab4f06fc13955a588021122210c7cd0841093e2f0925f056a08a41278842ab4704ac084538b86e64e2aad0c59b26ad42062f2863f21021592acfc5890c7d1e763ce8846ab3b1994166836921ee05748e5815921dd566e2e7866aab3343dcacbd12b046a0d3aacac6110b05564e2dd8659064956462c4830b0da9563e0b48e82ab1b))))) (q (q (q (ReplayFast.packedGroup 6 0x35742f38e7f0802145485b953322ae54dc69a92d3180d39fe0b08a8d036232bc19d8b9d1a36546404c8e7eadaf06c478a4f2182c232bc19d8f21254706c495156d5856a3d9c24f84811cfa3adc04c80b51a3654cc69a56d18d064bc2ab3c3a10969494e92992e1a276451c37d91871a6a180c3488d57180e450c6a14cafa5c2301c1668cef195e357c1ae95ed166532be657833b1e420d3a87cc5fd21f132be65792e199de0d64599835b1abe26a4939c9a706e11d9e205839286772a3419d8d532ace35741a1872d0a0a17c42a2823519de438c93982cd20b22ccc6af833f180e0544b68884d10aa1d9c391817325c25552ab3ccef228a2cccab3835d06b2357cb69d55b180d559e8a281b12ace5b343ff8d5ead9b1b7437a87151f35559e36e836b06ce357c38a8c07228a2ccc6778a8d03620cec6a9854518c244c4b688d35109a02d438d8ec7229e4a64067920923b6346c28293692861453e28685df2535451611a958c86770cec1a191451f9a1c528a2c33b068608d48a2958d166545166778177036241e48a2836b1f3545161ac96cca0f335746af835d0dc23e6c41d833120825ac48268d348677318433c89a90676346c2ed90a51abe33bc8a78b3306ba416460386032ace357438a907f20161b84a448d5710761a4416690411a865ac469a9145080e41e2b68d6b1226234d219dd0a51abe31842f98d5d0bb217dc33c823519de1b8441d9041059a0cec1a8907f1aae430469a96b127b62ccab1dc17703623bc2ab3c5f5279d550e0428028995f416460345bf8c060d6c37f43c187821a446a1868f1aae450c69a86010c264d5c2a386f50456195467787150b360d5c2f393b91aa6175488885dd07f216fa1e0c68f1aae1a446a186870caa191c4d489a70b9a32bc6039357036607dc11c823d0b120f04aa193310256559c630830b0b3620246a94caf8ba61a3c6ab86911a861954328864706c2180c9dc87ab195e34d4b1d87a51a3644dc6ae56cf8cb6192c2dc85af107a0c92329c65b0ca6192cb28c3571e4b3ba4b288f2508ad5b368858c06824b1a94308958503ee0dcc063957525860a9c0928086ad97465c1954eab8c0a02d42908eaaad93162c41645a58d1a0ebc2fe85a4a27b497c89e908aa22b1a3488a56c787d60f1ab62c5ff0ae13cc62f58f30ac7b1b6cb1e55358c7654d431e44438ba6110ab61cfeb0a9e3f02b60c51914f554860c89520ad7f0d5ca4445a58b16169264dc60723ee5a840f28c9aac67180cb1956bd8c1611ba83ec16120f95ae612880db04995ade10394e0abcf19b433195e6aad30ef423752b186b64ac2ab0c523256955063488a82a9ef43948a352cf86be0ca2931c3c30d46498c967812b223d535634895f6a623451c37d85b926214f961b594dea5db16b432152b3856a092a214c5eb085219027c9cf931f8549de9f287aca32b1b6430083fb0fe61eac42892b3064944161ab8ceea1f70d5ca7b508f8a1a441265ed541232532eeab99197053d15ce42087f1108643fc345866d0cc6197c2b995610d6132e630690b6995f4aec3199262994b198c32f956899370acc87d47938a46326a2bac3ab03ca15d234ac67f0da5158e33e86090d2a158a2cbc7930b2d326e1ae9276991f022c9154c7f88de30761f483c895e314848474a498a423eca1ddccaf07762bc48ca8511191e326ca6a8cbb232a14446478caf1492142c1dd8af10c164bb4652904d183a32f429196b90a6e14e426f847b280a022c0b38105268530769768ca50c16535465d91950a22323c65795fb1e520d4465c8c7f2522211c391838306223072976d1950a22323c6578a4929aa32ec28583bb15e214749768cbd1e5232e494884e324e14bb665783bb15e2535465d91950a22323c2ef8a490a1631fc976952aa32b32bc52494d519760eec0d88349104d326e64d8521195e11f4a6a8cbb14925adc8ca56bb8116059ab5cccaf29aa32ecb5bc5df1492142cb5ad0950ff15356b5a85e721d631fca6a8c1cad6b32bc1dd8af10a4240cc2038c9aa9ab0eec578870f0e2632f465c83112d6546ee1ca84aca32348dc105820d0d61158e2f285a329aa46ec2b1863b23221b42b59c35d20864b1ab58c35d2ccb14ac89d56298bbe143437254dd87ea53721ddc3bb195d449618886730d614246203969087770eec64d922921212f2e2719046877742442898bcb0776329428c90910d0640cc2e290eb14921424b018713197a32e487a84e324e92f2e63f91252082323c84883bb194a1a0c28b9603197a1a4487a95f7193657ac5e553d18e1e47f2892cc7f2122323c8e883bb194a4494271871319714a0634d86d4a24b424464785170d064494b018cbca24b424464791d110520eec65286910e2632e48238c1ca12332ec9138c8f0bbe32ec8488caf08da32f41dd8ca50a361b9441d8845224a49763909280a24b32bc2368cbd07763294348851b208243d437b8c9b0c0655d45e55091a24a32ba22dc6890ded0eee657845b19764f441dd8cbc927b042c16f43bb927a147c1dd925d19721a2437b88530e42116c65d9137191e4244524525d927a116c65d844f09de19ec34c851309aa434c25651258a16292222dc45b244e323a22dc45b197a11b6304919288b724f41dd851f08b632e4344925d2521116e34c893d0a3e11f41fd83bb09de135423683ab08b5) (ReplayFast.packedGroup 6 0xc040cb83048dbf0b2c33c822b039e466436f82d8a79719849dcc3ef09614eae082948aa30317242e89181220d4e9e2e485d103de0aaa977c54525dd0fd61fa8c9aa71731c4634858b18d94dd65508a970b162a729a8c60d23dd4c767a5816d1d0d4bbe34292f0a5d703bc78c51ad87e646b2970c66f25cd4b5e2f0829ea31b0d3c82c515986d246348ac821500ce0c8401b803b29393e567ca86eb1f014b4e96b86e6a1074cc484152cf8b5216ac03c527382ce007ca60526796ce026451e52658e2649821e0c4070781494e02f80631e5213dc8bdc69f1ab90ff6305804b008a0ff48bd51a187f64c82857c68b215d116e300845aa20b183c34e9584a207454c83c9690a0f73edc2b78fa28723184c0fb839125513bcea5e909d09f93ba62cf958a9cff0d6c73f4d5f8cf64f7a6aec047009613726abc6991aa534d635382cf0cd5346e05480af0bd6530a658c41d08aa4cea630c04b2a05301e2e985c72c891bce2fa86f2973b02649328806951b140c2e595fa93530794b1349a7a5fe46da2acc84d20c2213c3cc88510c3e478c2ee822b05964fdc33c81cf2572093416c96b905ba0d5c2ac83dd041a1e32392d4ab0e4a52ea48bc22b06c220fe301879a8f9f17d41a1823525de1bca32cc331060515ee1ab8658833b0c040ce83048783185423c428b8a3e148c58f4125922e0a2c20081252c723572145c28b1962318416583c1024a3574a1a8d1b1de6357c4d489a70d06144c9149033297a34d420693231dd21a1c998866a878331840928d5d173a50d42f38d1b1de6357c54683c10f9e0a2c65889a9134e089c2da85b90b7a08b4603860d25520af4ab58d350d0643ac289907b2c8209cc0f2883f00e201b4076863f0b1215ecae38d57222643f440e457ba75a15ec9a8507b8a261a0c30692a9081a102c15e907b21a259ac15591032d5e482c0cf9662a207087497b81df096a12b40118149022d41ee28985e721d61a0c0eb81d9005241ec31f933f096a04548589662a0f70734165847b0c6653ac1ca864f084605b40b783270f5244443cc885505ba191c86d4b9d9a363bcc6af828b19622e7411585e3264634d409292291ab941e61f383c89ed31c3c8854ef3824a3574766c6a1137533be3268456922f245c6774b338d2643e2092c1252da60494766846d16653b36766828b1962583c6304ecd8bbe346c28885df22b6346a6a9d59b0a05245e1458917196120f634786fe8cb34fdc831959c8caf14fc2ec91030dc1192641e832a8b63195c32486510cb216c26a1c22d259d326e2a385450b590496630828b196204942da85af1abe33bc1ab86530bb2354c2ef8d1b0dba0b2c33b865d064a1a1c34787ab1aae4374ad0859b1936301a092cd5f051632c488281248fb3478c95c41259abe1f643008d350bf6355c3018c07051632c4b6789a72b424d5c8a18d531a8619d434892530cba14a416481248fb3357c36e828b19621e6c11385bd045a08ac6038b9d0bd60af4766883b1abe410486d86911a86444c6ab860d07821f6438a864108f606cc0fb914307560aacabc8d349d9b4e846304eb986ae1e6e3cd8eb90c9a4c7275cd0db0c8e1e6a2bad6910aea46a22c3c35528950f066308cef051632c454685871aba0f0442987ad2956301c11882bd1d721c3c6af83572896444c599938b1aad3ae667785871aba3b341e04caf85964f2a2c3ca8d18c20a2c6588cef108a1b846a9854507821eb4a55914f180e578468d43c190a621145ce8eb9195e301c63083c120d6161a75ccb9d0f5a0a2c65888531d72301c1a9965f2ae61954afb8d5f23fa2ccc0a98a8c9d731eb41458cb110a6269c8858d5f06ae444c9dc8d57059219549ab90db0c0234d4546907b024b049459943c1851632c41ab83c125c2444c86d8d570c0206cc9ab8d350c660f0c6a185292aea2cca657c28b1962214c3d6884506a6597c326865524be57dc2c3cd5d0e1e357a1e2c35726210e462c3858507220f1238fc1512c210e7e165881f0cee59ca19dc21d03b90ce6169823f06810a2e145833925910a2e145836906762e746778c07056a32bc1cf92ff1e3246dc7b4439f9de635746308a8d180e3ae46af860306762e7467782b504520a2c19c8caf1352269c16690f70e3e090411f8d430d2257dc428861f21ba52ecaa982891aa6346c0f28681073e54e417f4ef3980e3ae46af833b173a33bc6578e7e9d7326a4939828a9cff180c845913d0f66191c9d3428b99de2ccc19d8b9d03620ce49648c07056a32bc14585471bc2355c1b585ff2756357a145ce7f19de2ccc546833b173a06c419c92c9180e0ad411482cd195e3ae41a0836b1abe180c14590b71a36554c3c090790f123bcc05891a0a0f333bc2f285e71aa61c5483c4ef3a16e2a3419d85d52b6a3bca145c6070c16355c69a868f0a560a2a779c33b173a175485b84071a3634d404c92ea9d7333bc5998a8d03620cec5ce8c07056a0ce465785c70b9a09041978f691e864ffc9ba8ef31d7250240bc96d69cff33bc5998a8d06762e740d883392592301c15a82cd067e377c7a08f670b8e173412093ff26ea1bf475b963b02f25024789433986762e744d489a702c205940b18b3321de2a3473f8339066233bc0d883672daa301a790d267253d39fe7908d5f134e26a40b1816521de05845998caf067606c47c096cd066a)) (q (ReplayFast.packedGroup 6 0x1b942ef84ef1a3e352424585191a7513262c884df099214d22c8c5450b21132626f85450ff61fe43f290610e3613bc6a485930a8e15146b1869313824e1465b86650cd2192c32684c902320c0c1a883732cbe3032394c545027a074c4a387290cee31a249ec5df0eeb141c37247298cca162433086d50a8a355459f847b0e5214742778d488e53151426f853b0ff21c6c2c9c5910dc504f62c4813d0c9d16462858a96827b074c2a2813d1aca16242c88715287116462a2813d1aca151c2c481d319ea43146b185930b22251c3328669028624f43ba91af05820b1488391c30e511dd62e485c307e61c5431d47298a8e15146b18c0d0bfe33d4159866f138626fc5d482c70bc2497c11480d3237e210c18a83110c3e4374394824d0aa61dd4a50493d8a8a19bc332866905860afc1098ba9181a0c041a8913c827b074c4a386650cd2151c2ec893d0566380c6b489d5053e211c391813d042636de1808351070904f62a38e031ad216240e989c5127a47048628e130b92170c38a863b1b6e50dc079813d2a0d384ea9c87151c6d380e2c581d3127a431438a8e031692384c09f8df09c0716242e185c90c76162c2a385450a9204b46a78e372a72380c2a78e4b07da0ea485d848b1caa0ebc69e4e1382ee319c6f849c59396162c4e9493d8b12193e2e185c92d3d074e2c485c90b86074c31e8715138a16242e185c903a618f431f89470d96193c370848d92b6256413c8cf318664d142ec830b0ba2170c42187cd127a2df477e82731bf2025c246849119ba4cdc8498cd0927b21043cc86750cc2073c49e464f8b12170c2e481d30c7a1b2c4a389c50c7e0c2c3308e1320b6193c01b84b2a0b700ec13c464f938a0c2c4a3864f1c27199433491cb06a25732327c64f0b12170c2e481d3268a271431f8df901e2389a327c5890b8617240e9863d0d96271431f894707da2734327926c939b198428284ac8c9f17242e1858903a618fc1f68071268a271432790a71c4d24f649e84b28c9f210c3e685c90b8616240e9863f092212341f6863d0d964d143308947138a19d42ec847b06164e14327905b139a31047098c94a0b719846278ca11c2712cc165810b25a527362ec85d10b865a3c849854f012e09cc1a38df68c9f21043cc88430f9a17646328cb51a723474165905b0c9d27162c485c30b92074c31e863f128e15144e089c5139a1b2c67a8e1304f315142a483ed04f237e2709c54518d219dc18585d10cd2198425984ad0216141485e86e31082211c3cc872305b60b2c65b834106a20e0a4e6c5890b861724b4f81d383a647547098547139a16242e185c90c7638dc079821f0a8a15243309539261a380c2a78e4b00760fb41d487bf26c5384e2c485c30b92475431d81d3043e0acc4a385450a8e152c6b18cf51aca19bc8f78e550ade384c0fc90291752497c4238723229147be2a289c5138203cc10f86650cd2151c33083e7235e1efca1e9216a3ab074c38a51bf8a8a270415982c1058a30345d4925f108e1c8c1c0835306b232dc9c28b3e93ab33ec2c58cfe939b27342c589d483a70acc18589470b8619846b381d3007600dc02d91178d9612ca6b3c6650cd215144ad89c50dbf472c1a88599a22e1b820e9c31f268a1624354821f05660c2c4a3854523de01c41e786df048a0af48838e111ace33d46348c0d0b323cd44088cb70ede4e148538dd703a637626b3c9470b124d1418f8d670c7247bc36f82bd0616176433a91d5056646fc22b51d58bb201c46198be323aa321499293a0a3ab475467953259076426433286690cc20b2c116832b02a2354a8eac6cb270a429ca2f46df85660c2c8ea932518662df40e786df190a375c9c28c66a64b46fc37051d58a8a47528f7cdf910160b1497a51d599ea31a45d4867724be46fe4238723070d36b692f948f2975359e2e485c30c7646fc0798df8928f162433285c90a8a170c2a386611ace27644eb8d6b0b1635b44a3863b0c7a36b436891bf01e647524a3c94718e5431633286690a8e152c181878f2649389ea208dd6928f15146b385471ad6162c6b685890ba2170c8f7894706164d1418f8e2704e2571c6fb4e279a02275c2a28d670566377c633938519863cd436f8c11057a2eb24a3c6610cca1b54713931b128e0524894849d2812045c5519413291a00749ff4e279a02275c4ec85451ace19942e485d10cd2170c31f83f31bbe053471380f100f206d49d393851822330c1a98725175a38a486294570609589e2e885c304e60af41619106a3df15146b385471ad6162c6b689d706924e140d88b4b2c4e1b2c8f782e9066236e46e8817d1bd947be9a289d706924e145a5834f1a0217442e18de106b2304415e91eeac4f15141a486650cd2509c1988303060250248688e5cab8f359c0e78bacab6b031423a559bad1615528ddc505237547be13985c90cc20d248f792c89c0330cc0e78e00ab17085c88354158cca19a43308197032648529c5c5470a925b1a713c14d01c6199433481b5033250526dbc5450a8e39ac7018e271b6e0b5c9c5548d8cca174433485c30a8e152ca4655798cca19a414d8299060154e62a2854b04be08640ee5537a20e06c42e485d106e650840ca82acaa0719943348301060a04fc0cb85c90ba20deca4d82aa9dbf3b7c85351efa17a47bc9f994d0a91b5234992548b835a) (q (ReplayFast.packedGroup 6 0x1b343648c330b52190413c8efd091a15f45be45a985660b141608b7d17c6073c95c822923d515f64e6929e8993132400d81d3027a151467a8b7d268a3802264c01b12b215f49c281d3027a13222bec13d069238ca264cedf1bdd006e00d8715099204f473544c98036511c0e944918b5a35941fb930d0965006e2be89d90992074c2e485c300361b246b180eb285d006e0e9831f063a132409e85c90a8a170c33084911c6631a431f863d0036445a248c1d3063e0c74264813d0b92170c719923d18d2007431f849101da532a248c071092202a22bec4c903a604f42be86df0b52239c6b3864f18d238ca6b3c3ed07e62734731946d003a48f2473c31d028e17242a285c30cc2239c6b3863f0c7a006c36584ac9acf00d418582b301d6359c6fc45a983a613242be86df063a051c01a85450a9219842d486cd11ce12b400d83a90c9e03ac63492cf216a01141fe898b1c5e38b42298d9c91cf051c91e801d299651b4075864e8dbf1b7c111930c8dbf17242e1930d043e5a7a2bec4c903a617242a285490afa36dc6b288e71be60ea436f821f2d4137ce2e485c307da18fc13183a32a911b7e0e9857d1b6e35942648035061619942e486690a8a152433083a927e65a840a782b301d61efc36f91ae9acb15142a382231ac936de2be84c903a615142a48661063a0c7c00d864f18d2239c1f886cd1ad34fcc1d4464f8b92170c31f86c90c8115f626481d30b92170c330857d11ce193c63491170c79193e2be88e70992074c3278c6981d6098cb548f1925920d2a473c13d1c6515f60e9857d0d9a51922bec1d3044615f2264c4c911ce31a22bec5450a8e19842be85ac9acb0fc42d64c6983a604f42e885c3268a511c90783471c65239e26481d3027a15142e19345063a0c7c63488e7048a0d1c7198df70b52358c8d781cf1249239e26481d30b8617449a2813d18d2483c0e9813d0b86239c1a38d631c6531a62e885c31aca09cc6344d6581de0b141a38dde98d30d1c71986c91c6d23168fc88e48993074c09e86650cd213241b392c9239642f446291b703a604f42a285c30a8e19846f782231ac631a42d64d63863e1b249cb48c58b9215142e1854700e20b049a880e301ce37bc32086c9298d13260e9813d0a8a151c2648245118a01c46b194c70d920d3c6ef85c90b864bac07886409ac717242e18def25d603c431f48c5848a0d3c46249039aee376c1248dd6918b174487190a71bbd19662a5854900ca56ca264c1d3099223149a28658918b052c33285d10cd2087c633910706d243dc394c18f061119662e885c304e623949c281b08993074c09e85d10a8a170c2a58def1bbe088c1a794470992077c13944c983a60c7c09e8def044617242e785c3058a18dc31a805b259e42d49c28045120611cc4628d99016a262a0e9c5d10b86074c26487291bbe19646a4c273069d19662648ddf0cb2509a634c3f10af9196601a91c10cca19a42a58549010a00a41a481050cb1303634595288f631ec4420906a8e5304f439490c50992074c3328669069e098cb13830106920cc4a048e5d1c4228ea4a3cdf51b55192e10991068993151c2a584c9218a03bc09f864b042607e415e894706964b244e1c18f0359251e264813d0e5338cc31a8e368c971324862813f0cca19a4325830089931ca43328669128e0c0c09f81b1283e06dc9c2807100de13224a3c2f903623b4ca1047298cca19a41808305032e06c20e9c1d3263650cc327457d87ee12ca0e9c6650cc2074ca1986d489934704a8182f92301074e0e991c10b92170c264863f218a050c2798728899300e48e086650b9215142e1854b0cc216a42d5833b0d8e50c432080791e0e43120e9c1dd181a074a0eec6650cc21b5431986d283a704f46f786331be104f633285cf0a8e19842c4894703a604f436a84df099215f423d89c303ba356c37088450e42466c29e4c0d80720fcc8e086650cd203c40a680790422522a0eec6610b12199436a83f318d2199433485450a960774864806f181931a61f986650cd215142a581df21a23bf4606c07306020c1426894572601270e332858903a6198409e86d50afa1b4431c91c10b9e17442e189c301564bd41398ee313ab127428049c3938619942c481d30cc204f436a80ab0af9270e33286610b12074c09e84c90daa270c24c8e269387377c332858903a6198409e86d50afa0fcc36886390ba215142e18549069e09cc2c989bf886e0ea22c9c661096915f64a384c9027a1994330858903a61b548e085c90b9e19a42a285c30a9218fc86281430b261344394857d007612841d484990892025c075807905860afc10983010c96375c4df8e5d16c926fe33a81cf1866093c5de47298a8a152c01c8219236a07722bec5c90b86162431f91c10b9e151c2a58729042607e415e82c12af201e42be892325e626bc4728987039e25bc23e8dfe8e53431433286690602192c71344d18a8e152426883c88c9703bca2b45938cca16240e98661027a13cc36a45919be6153c70444c9827a1994330858903a61b54279894703a6151409e86650cc216246aa859119ea1b542e486690b86132431f82b3218a050c2c98ba9100a211c3918db70a8a151c2a58213235e0b040fc459385860b148d744c9928e074c2a2813d0cca19842c48d550b221b5426f847b0e52132429e87f90e36) (ReplayFast.packedGroup 6 0x21421e928929d136de02381050911367e2a2854907da358c1d48deb086e367a6d7cdab1bd6367e0b78d769b0b19943308221091a18d48ec805f18cd35262a285490cc20fc46b449cd80021f162e784a709f51e8622a84591c99026e99c809a8edf4fc40aa4487808a4a72240d3451a910ae614182b8862f03fc877429988721cf2000c5cf09f60c5c0004279828a119a0f3c0451b6d01ee2a3854920f100066f182791c86391c0008daf0cca17242e785470a9205140d881b702ee01c4071807b1b3e11d46e98455078e079c72084dd1b86131469342799c86391c0008daf0a6209e20f3ce431c8e00046d780370b92173c02393ab031e367c23a8455163101ee0008daf1c86391c01b8151093a391414c81e70fce1cfc3aa84871b86011c07f848121de020c03d8d9f01b253f2243c0fb1dbe0472240c145006e011c07f901106330654a4d4299800236bc09a94091b8509e624e8e4483cf390c72380011b5e0f7c2738edf03ce03fc6e141e79c8e00046d780370b92173c2a38549096e3b7c25d8dc31c82011ca7c83cd2b6a43ba000c0011bc5029e26f84b2800300046c280e904f10006053800102d2374c6f181e7032606c20f3c1e7014e000414c81691ba6378ca3b86650cd254dca2a928c8533378c0eac0ef04f1029e0f38e230416081c70c931b1bf5000618b8e4303ce388c09b80011b8603dc0ea8d850532043405380df218a386214cc1e71c4615142a582d71bf638ac129c26903c107560008dc301ee0c5c72181e71c4604dc2a280dd014e043416b943f1bf5029e07b803f1c86079c7118137005e151c2a4874b0ea21d548ba83cf07a63904a7d83c880030c5c72181e71c4604dc0178547008e121c05387a10ea20a640008d9f007a1c9c3b784811bf60b5c129810d1ba603d400481d103aa12246c282491c3228d418c8e031c4d12262a58549006a550a240c3171c860a6424380011b3e079c98d8e19007a388c09b802f0a8a152c86881e11c120914a164001862e390c14c80a70ea2121c02381e71c4604dc01785450a96120470c80011bf600e49d58dd321a250cc0f08e2b1c12392412282691cc6361439a83ac8003029c3a884811c320c5c7218299090e011c0f38e23026e00bc16b8253021a374c000800927561c9c01a876f1b0a09240e8448183ce388c98d8dfb04a6374c0cd957909010a660f38e2301a6037c06c80dd1c32367c6c28de31c5e020c0ca8e0905320322053c317014e1222394c2130532441a244c3171c86121c0f38e23026e00bc2e485c322ea010c020803d1c8238246cf848900ee0fac88382990c7d122601783171c86121c0f38e23026e45d40218e410f8a151c2a483c709a2113c7228e470a621222243c3cf07be0f4c7098e44875b01fc06d809a862f378c0788278855304dc10382d7062d079e6f181e701e246da102c29b2969079e0f38de284071bac1a541e7a36e0aa470c82050406079c05387350cca19a407480e31b0a367c1d6807d013605a46e987290361080e085820300ca017407480e3282a06c2101c14b040a38241548e1903fe029c0208203005e55940d68dd3032e06646e18d9f02624a5c9c443f581c6429a1d6c5450a96091412493191bf50aa64e68de2814f390c06f80d901ba38646cf8d85014e38aa102c2031c860854883820501be036470c82991b3d080e1e78202840b08141768dc302620b9c71c8e55005e45d43ad82a8840b0854883827b05ce38e41768dc30a8a152c1d6875b0e8a081470c82991b3e060cb5580bd1b0a113c22992351c8237ec9c582091c9108162a2820521a237ea0f3c75703ce0eb617682e71b8638e4154d485030e391a111c2230d9a0fd2101c5450a8e390c1ef94691c8a1b34a6341e79c121de41d682e9055239241018e2d090e079a716ce390cca1724385801b0ba219a413d828704fe0d941ad83611b3e38640728e2d0682066c9224e2d95ca06546f142a99c8e38e433285c91c9638242e785d10a8a151c3648633298e18d472183eb07ee38641548e4108de1354722827f097611445f7448783764d146fd43ad9c1201043bc8757005e199433485470cc2370c09880f7290a047c25b8e6b1c3207fc7838efd00e2034c71692170e4e367c7208281075a121a783c13101ee047c25b86650cd2151c3308075029e485c72293531c8138b633286690a8e198403880d301ce485c71687269dfb05dc0da8de29dbf12dc2a38549097e13147228c1d1c8139ae0bb93171bc5398e02082030e4d3956020803f1c120bb46e14e2f83ca38bc077830b0cca19a4a454e2f861651c2716ce4307a63902713c58b1c91384e2688e409c0718d47254e01869206b40cc8340814f020c0534dfd8cf219dc5d34df58f72444a6f9c94f2572233236fc6df009217242e8836d23661b7e33486de9b6f00dc2a58549011604040144d9d9b7a37342b78dc49acf31a47264d638a8a1524a154c699cb215bc70649cd8296433a473ce410a9e37f236fc15d2a3d193e7138dee82bb05640ae90ee8b530664853457d8d92088c332866123b2193a264d2b92c4a4fda248d4c9215112361108c9a84f346dc0db813f036201cca1041d38b9e15142e1854928f211241d4413d86223cd200dd4350a8a151c33081d30992088c248801b1a02151467a85d912b2256c26481d3027a17242e1831f259e)))) (q (q (ReplayFast.packedGroup 6 0x361c6c2933a83a715142a480bd87da0ea42a3848b21a501b605880010b92173c2a380bd016217242e7854508e629cc2e785c9016211cc2a28549000207b41f883a90b1e074c288806c83a700041f8854510f215241d485890b9e45e43ee93d903a6141470c458f816217242e88221042e386c70582ab0502285a0f6c5c90b8607b40a2855ba19e18fa0f6ce03016207b46d88e530a8a15246e58d87005e156c1f085cf0b9202c423980d9007a15142e18547081e1124a87849914ea29cc39b8e4f0b1e04e4395455b816217242e78547017a39320f6c5c90b9e151c05ec47521a502ee04a80b1000200ec33285c90b9e15142e185470cc20eac4e681ed017a02ec2398e590ab6128453a8a7310f2162c53b86d50c7e4dac405455b817a02ec2e783ab0b9202c423985d10a8e36cc2ad8e3b0c961ccc6b38e0d05620a1c5f9473385da371c0c194828c9738ec6d9802f1cb20f5c2e783ab0b9202c4239803d1c4a083c09b864b1c3a51ec141837d246d192e7128db31cb200ec33285450a8e198498d8dff05ae3124623890f18d2162c1098c4b0daa0fbc8e3455b8b9e172405884730a8e152c05f878f1ace29d205fc5c90b8618fa05dc5450a9219841f68d6301e20ea420780bb267605dc05f95c1096102fe0a280bb0a8a15241f683a9081e4cec0bb91c4817726fc078803d0162363c1eb80bf1afa035c10680bb0ab604fc4e1455b937e35cc2ad8d710aef04c4b2e455b937e35cc1d585c90b9e12846c5943b098211e453740bb81ae0fb44df803b1aea02ec6b9817929721d0c3a787590aed02ee6ba8081041a035c1eb80f1007a02c402391bd027e404407a80ff1ae2520409b8d7f217e086c6bd8d79050206ec05d93470eee1d1a05fc9bf07da02c401d87331aea02042ad80bf009e02e43a1874f0eb215dc6b980472022202c07f8d7f026e35c205fc9bf01e202fc13d864b1af60a1c6c194591aea156c0408d731b1a13143b14733937e0eac33285c90b9e370c0c78d7309ba11e46c684c514dd02fe4df80b1007635d42ad8081017e1d0c3a787590aee35cc023901101ea03fc0878d708ab703c40bf81791b0651646b940bd875602f406a80d70e6626fc31b8d7c817b15142a483f10752103c1d5855b0e6e1d0ca8787331ac603c44df86371afa251c05e8d8582ee1dc24a3c27b0502562c6bd47338a8a15241f883a9016217242e787328ab715142a483f10752103c1d580b10b92173c2ad81772676251c399c4731b1210f403688790fba088410b87331c3a0a047064947937e18cc6c84577a69a03ec6b8909b128d156e1d580b10ab615dc6c2807d0e66370e6b180f10ee1361605883ab0aee156c2a2854907e20ea420786650a8e02ec3a08735013a1ccc0788633214e06d403990770b59251e2508d8a8ee301b40d747338a8a15241f883a90b92173c2e884731b1210f443c806d142e251c3ee457787e200ec6c2455b87e200ec13d958b0ab638341408d851c39156e13d958b137e18dc2ad802d1af60a046be455b8aee03c413d958b007a38143998e070416156cae08e0e8e6703c4853457781e200f414086370aee429c70a45778402156cae08e1e8ab70f542ad41ed8a8a15246f383ed137e0ea46bb840f005a01f406a809d0e6e1ccc39f80bb04f607b4ac58dd9050218dc6ed41ed8e9e00f46f783d703da37a42508dab269a36e42bb8ddd026e083c395457785da376414382e91bc107b61eb877b007a15dc6ee93451bae08243b88db905d20bb46f081ed1bb127361d58095016217242e7847b08e627346e180011bd612641d585450a9229cc7098e090b120fc4a3c8e199bf629e2709cde9075619946dc84db098229ba704c54714ea151453986650cc237bc981858b14ee0bb436a4dc38002370c701d4230a8a15246e9c43d1b974dac1d44dc3800202542e783ab0b9202c423d8473284e370c24c866509aa378c6e28a6e9b87173c2e184490f8a34ae2a285490cc24ee41d449cd8a0a508a4a3c2170555132e07484ca8cb303a4ae040958002173c4e680950cb214044df85c90a8a152424c84a7087a35241d480711bbe02bc13184f08cb337446bb894702da129c6f54095939a00046e19183094e000405885cf0ba2025401d86650cd219846958109242a19646e4c05f036d34ae058803b008e404409381b080db15142a4807500e601b40a68d2b0751370e4e6800101d215142a49183087a4d7c1d44d2b8cc20e8c25881452996045a4dfc5450a920fb44df49cd939a374c69580010b9e370c27d4d2b8002173c2a285c30a92198469593cb075212c405584489a5702c400085c90b9e151c6b1847521a634a43d0c7a11cae114c7284d29800212642a390d30cca13546f18dc51ac615146948d2b1a4e3724701858b1a5a1c446e5801a9c07000424c86650a8e434c26a85451a52358c28285491c060fc4a3c8d2f1bf719d46fd4e039cce39642988e5e9b97151c69585451a520004282803b0a92372c69686710b1637ec697936b28f137ee2ec959a9b97151c69585fb0d1e151469489770e2606c46698d2f02ba176433a96bf192d372672d8e690a6239826e2cdcb1b9212ec25f8dc49b93393c2628dc89bc704fc95f4dd3939a02c400086650b92173c2a38ded1b56367c23a8de721a611546f29423093237a4a2f84d50976349a6e1c5450a92) (ReplayFast.packedGroup 6 0x46a089c75b0f760ec2086c3d722e902fe0728204817b03e4a4040a383ba326a050c5c90ba2151c2a5821503f242fc17380f3249901c6023831680db17242e7846f24110006a1180a100da02fc05180010cca126433080e3236e1b542e485450a924daca3c871503620664385406d800201b405080bf017a01c42a285491ba601b400080a100e2358c6d187c51b2617242e785471ade05a46cb8da708ea34a486984511b4102f60388d630f8a364c0d88177017a04fca418d94817b17242e1855a80e31f1405e85450a9201c43b140bf814200042a2854907e20ea405f84a70e6651ca070c0fb28a102fe000806d0146028405f80e10c6a043401d86650b9217443348d4902260ab4ac58300822706c40cb8193282a163c6e440e187e204342a485450752151c25084990d8e4d846c987331b4a16b425b82170ee251dc0cb81931b2a365c9a58da6817f028c00083f10a8a15241d480a10076173c2e180e3017e03840898499029a112432581b48227000405180a1017e03841f885450a920ea4330851109610386071804507e218d42a285490752173c2e886690b8605140f384a722f21124945821d286a380413840bf8c66028a050c0a300da00043308d99014202fc31a810d01c2358c08984b0821b1b246b240e18002028c0368d99017e36ac6ee80a107e2162433080e119361b1c3898d4909620cec282810d2866375a086c5d10a8a170c0e682d704e62d8c6fd8b5e81c337746ed8de71b5604dc2a4854507e20ea4022803b0b9e170c2a58217043a37646eb8e5d01c237a424c8449010600a407a811127921d4a070c0411bb6037c6d5802f09be0f7c6a4833b237102fe2a2854901420fc41d480450076173c2e1854b0942129c6f480bf1bce11241ef80e1010600a407a80ff022a36e48bc9433026a07ec10b82211bae37646ed80310376037c3ea40bf8c66028605f863907da039c4df8d630446375c3308903021a36ac2588d9f014104366b185cf03ce140205fc0bf021a379c022803b0a96152409480dd1aee020c01480ff218a043402285490a9600ec6f3812901ba35dc041802901fe36e42508de9094e37ac299872901ca19942a3821f21960f946f2930309b613046a041298446375c3948dd90376039408684a11bd2079c6f78de707c2082401880450076152c2a481291aee020c01480f501fe36e409a87d48253376402084a11bd237bc6f383e11bae0824018812922ea1fb40e88ddd094e12ac2998dea83a337bc6eb8dd9006204a40dd821f21960f949dd8de4825312846f4813b1bba087c86583e526060e8c6e88547094e37ac20e816d14d104366f78de707c236ac0868d7701ba02fc094813702723774b528de88253088c6eb87291bb206ec0208def041200c401d87270e9a04a49a08dd082531ca46ec80e5008a152c2a4808b275600a46dc80f50fa904366d585c90b86043409b81391bba37a4b52863e821b01142a4854b0076020c01480f501c236ac6f38def0446375c10486690cc210d406f8ddb0e5237640dd812904f60a6c21e93ab1ba248142338473021a1d2c3a887310ee64d1c0e88de5048a0f9426893f325b911ce72e8ddf043e050413183210e260d1a233c16b29d237aa21ec7290cca19a418441298e5201142a4854b0076020c01480e10cca19a490480c902520424a5a8308825317242e78547025255fa21ad4d11bde088c6eb82090062379c1f084350e4e1d3402285490a9600ec041802901ea36ac21e8ee502223974b5280be886b15142a48661008600fc6f28db907ca13446b442239bde088c98d80be84474d142a2854b044609140f042239bba083c2a387471bca0f5c02185450a920fb41d4840f137e35dc11184a11b564c6c6cf81371bb6036c83842238a8a15241f683a91ac6198425881e722ed028e03684671be102862508dab0a8a15241d4840f1aee00ec11187510e721dcc05180a101b600146ed92932d4a3772111cdab008a17442e18547269a10d46dc8ddd09a2050ca0890bf2606281a089c9bf07da18dc19d8d771bb6036c2a285490752103c25082231b5637746cf813701461cdc3a781132866397219dc5450a96091419d890288cf000401d86650cc2119c246809507e211ca3b1c73307511236000848d08ce19846b184b1137e36a40f38e651b2205b46ea47338b9e170c9d9464b8a96152402280830e651236000848d08cf0534233864a8e8f11a4869464b89321284695803b0b9e170c32584488e6715f4014464b81d205342a585491b5201140418029035e15f6334819503220422246c001091a192c33087330a8a15241f883a90076199433081ed0da615f41fe88788c97025432580008e67358c13c84b08c9703c46b186611dc112362468d6328451236227803b0b9e19a42e1854b0a92123425084991a5611246d48045264e020c0ca819125f1123601d86650cc24dac04a847383da1b4c0a5857d00ba06da0f6c5c90b86123432040958b92170c31d406d800201b404a800103da11ca2c7c6650cd2198402e80e9242911ce2a3844f21a61e820f6c00104f2358c07880bd8cc23d6c25840bb9b0e11646c640958a8e113c8698de508b237b2036c095000202ec0368de5017a151c86980b103a717242e78474817b15142a480bd1bc901b600085450a9201b41f68d6301e226fc1d4840f03a6)) (q (ReplayFast.packedGroup 6 0xeca4e867f087612d44d785050a2614444eb888d12de177c46291e70132270433a86e710861f348498987080e105c88144778a7e472221dd55b007600dca4e899d118626bc28e867f0876275c01b803b096612d426f85050a2214dc4b787f90bbe425221dc67f087511ce271868d0d65119e2839094887b1a0c21dc513283910d60c081791e390f96761817d1d510f361aa8f8087671c44885439b9e864b6478a43019dee563c7a342058a3240ba0ddc69f09b1026e03e80d501365aaa084c10900f206ec180839b04090ea629f88150f024662102c0c706e60054aba909107924d5c0fb8204873706ec18080c706e604b40db81a88603042403c801503760dcc1d4812d0736421c87983c726ae0c04a6643a98752042403c83b312ea146c4bc43b38a3e14944c643a9821201e4aad89870752267428c89ae8753042403c81bb06e600dc00a803b025a1a9ca4e839b09ba0f1ca6693568747490435a439b8d4e0bfc0fb83c709b90c5e38996a686034d5c0fb86cd05fd088e7ce92b8843f0c8465242058c6e0a9a0ddc10900f2556ca6494cb0376533c1028407006e00ec9139033114222ac28188bd0a36229c0b39143293a0d9c97788b3116e22c434785fb252219bc2c588410ae61fc492a84b2840b228c0f4c51f115506ee0848079006e00ecaad94c9299606ec20381e9135e489c819851d12de140c4eb899d0a0e450ca4e81af02ce272c4e992ef25221a2c33785ad1382210449189c523ba1fc477d82d70d6107a6aad810900f206ec2038037007200eca6494cb0a52148c4c6904d228641bca4e92272066268c282812512c626ac2fd81af02ce19bc2ef836725de1b9c2d689a10b16193c2b992f0837706ec295852312f106ee4c38521135d044e34095b68213556c022804b03760424089898a8213012caad81bb0212533c879899f0a3226ca0e8c049008a174c2e582b08377012c0d98049008a06ec0e881e906e60a9c4fb82b3043e26044a48161040a24ba10fc1e90a4a26544a58161126608161ab8df483d307a44548525114907a6294852b12ed07460258047223906ee02580450227101c84f41098096011c293911d133d02ee1f296848167056416a951e814700b401e944e80db01445f1835517a101461b1835d177d0136251866a806701443428a47009a01b45278033147901b65228a270cda28f4342867f0d06291c5258a4d0bb20c4422b88410fe248fc1dd806d09be138c52193e31482291434183490c12464c4f08073836214847c6406d947a1a0c526867f1496289c1888685148e19b42ec845710821fc491f83bb10861f5c86e8609148a197c82386b50d1a162452195bf0b0a464c9ab92bb075607944f08a1114820d6475540518cfe292a026c683149900ce5138689062219b4a9486e10776210441d87f120821ac4afb858926ae2842004c051006636e4004803501a6199433091b7036e06c47ad807500e6051464d80a30c961b4c31a804c80a300cc00480d3000215142a58dcd00a2371c06c80df1b2a36fc0418729246a36f41cd8dba80a300cc6dc800900020e5433080b308c610e40368050816700cc6dc80d31eb6044a036d04d2599014613c84b2809f04240004033809e00cc0698001072a19847ad84b2809f0c04019404da8f6366c06c8e1c8067002406980010cca19a42a2854b017601b400480bb1ba203ec019801d03a100ce6e88009006a034c2a2854b009e366406b80811bb648d431b8dd7009a00cc025807b07ce087ca1d404d8a9600d42e48549009200a46ef826308761cf2019c0011bca0e2c6f7804d00a200cc6ec93030376003438b87bd0ef20ecc05981e88177002400083950a8a151c2a580bb1bce0814244804f0092012c6cc80d71bb648d431b864f260626da102c001001202ec6f38463020204261ca85928177034c06c80df1b32376c102843c80db379c06c80df1b32376c0418729009e48d46ec81091bae0e6c0368dee809f00d42a58549090d002605d83170012036c06a8d9b0cca19a433082230675002686280bb01aa034c0048729236e3662004d0c5075218dc18b943b00f602ec06a804f00a60144069800107460f346f48dd9260637941c584c1076a11dc3e3800929490f36853863928d636a21d1d0c50176035406986650cd236e41d18d94875302ec06d80d501ba034c6f38da31c3a431439486650cd20e8e2d48308862f02ec18b80dd1bce036c8948e1c862f034c7ad80bb01b6376c31c8df0822700041ca9442818b12fc07d817d28a102ee08980bb1b0e35dc33285470a920ea426c831707d20f1c0628d6f01ae44a46be40c5809635dc2a585490afa0314063802900d20e8a1d4c6650b92173c33485470a92198403d83cd242e11d48a980770747441ca3541138176361c6bb80d30cca044cae084d88227199433485470cc244e490b40bb9ae600041c583171ae203dc6c684c50176509c1d18d6f030a116408943a3898a00041c5804f00a6034c916844f07621ef43af811e81771314000838b075635dc33286690cc205dc08980bb1ade06446a9433ba90e000218bcd770603051406981b68447079c6a9406d8612088401a86650a8e152414d806d29de42d40a484d88227013c0298112843f1efc862420980020e54473856f0b2107462e7946d0a01044e089811c82530e2c1d841158efa) (q (ReplayFast.packedGroup 6 0x22443449632872f07a43a8802b006e00ec1cb871720d620ec82085930d121a444dc949d1321164eb19912f11610e5e114860308761b64033806500d201ac37086571086478c1cb8099082a415c43243978dc221143b488430c3e10ec11486030db2195c1fd85df00ce0194034806b04a2073c486891310ca41340a89394805710ec2ef802b1032232c49c853f0c06177c36c822908ae1e94421890523c6187c3f981cf20ae1054128402b8876177c36c80150056215c47488c711f223ac39c906b039e14fc11582cb1086210441191e30c3e1e643f8865320ae4ae412696b91d260b741cb820f026e464486a41e98876177c39887470ea24c143a887470c061cc421d85df08ae522441d88470d121a44347872303d224c44cb8993059a151c97441e9a08207a44938593127d07a62f58035007208d413982b303d2254c8979555116d1d4633a86770e2d1d1e398843b0bbe00544748677091223e4370907f107623ec82090990a8e1ce486d860111e232bc89888ea8e73005401b803b0d121a4447e949d11e51cc600a873106c20d5c4764731802a1cc4475823511da0d74ac688928e630d6c1b28731124d1cce348851b278d1cc611a958d113910ee00a848d11de242c21d835b128910ee24489670bb219dc00a88ef0c06518c49586e1291220ec3448691208210ec0f4895e8e53181c7744727845a20fa21dc035007610ec4b547178912245237ec51b0ded159e2f285668b27410400a92112226180cafb91470d22164c11686f88b2724ec49890f1125a147c49a41e9a2b207a434795f72c6622720f4d1590c061bf444e88b306b643c48a381e90b251bf695a85230a56268c87889788c970d8440f4567807200ec2b345db8bd217ac467456ba13241042918363262115662f4805a89bb04b417f4413928244bc45e43178bce0c5a084c037006a029e37e8ef0802b10f42098015014e47e447040a7848a0d3a00ac413002a00ec0538037293a2664084884d20c2214487f892110b219fc354802b007241644a082cb23f223841158559137a0c942b4856b0b3a0d441b185890b8e272445e882d103a558c4c2410980d2019c032806b0212029c00a9187082e2722209c64b09ba192c053867f007600dc2ed841324d9176e034806700ca01ac0848015107641048c385db23f2236a325c0a70cfe00ec01b949d00d2019c032806b0212005401a85e10bb6192c8c3899312321a4487a906b0dee25fc42188450b72479c22391e30c3e1c844da896920ae073c128841923e2268a325c03b014e213438d906b0dc2479c48a45db882e029a2c8c1e5082115f601d91e713791376053803b23ce13722bbc03f0aed15ce33a922289bb47e446b44ab869e3a2210fc35727ed029e00a8037007601a4035848d0ae615342be8689043e258c05385890b5a47e4467843d12da176c2ad895d095612bc28291dd039e242a255c06700d61642053c48d043e15cc2be8671002a1a240338065006e00ec034806b02124d5c4b4858b230e213c2ed87f112da1abc34180a6843f10f410f85890ae615f42c584ab0c96019c0328035007200ec034806b09ba47e438b88c912324aec43284f7122202642718e9f0a9e3a2a38bc57d0c964a4441d90411086187c2b9821f0b16162400a868900ce0194034806b02124d5c37b88db0b72073c82e888289bb15cc2be821f0b16162426e44ab8ae615f410f864b0b16162426e858b0b120054948883b2082156c255458f8ab64394948421f8c9600542be86890ae647e42c7821f0ab6234421e89850a0e47740e7890c8d6b073c8ee421f802a15f4344857300ce0194034806b021247e42c791870df60d4421e906f0a0a087c4e488db23ba073c48c421f80ce00dc01d806900d6450c27b821f0965163e2ed843d0b1e2382325c5730afa19c421e89ab0c9641bc28292211086478c35a8913257247e446a46b58ae615f42c4858b26ae268a325c9790d6a268cac38015087a26ac344806700ca01a4035864a8d6b005421e89ab0d12019c032806900d6162c325c5db0212116a2edc671006e00ec427884d0fe21c6c357926d09be141425745a9a0a641d422d4593a25e228a2c8d14309ed163e428884f23c61fc4338803700764ae435784df09661a0c490458584764b24166914303ee1a948d4884a8afb12344b58015024a15f423e898308f615cc21e91f911ba273c283926d108a1da4aba88b7110e419449f9583272915f62468573024a10f48fc88dd139e25ac283926d1086187c3e685db1236073c443905d01325a622b9c573091226e22b9c573091226822b9c4890b0a123400a806900d6259c8fc857311ae16b42be858f137915f60338065006a15f22c7c66f2522210441d87f1208244542ad8991228625f22c2c5890ae700ec01c8569134226e4246896700ce019401a91f911ae15cc4de857d8d06507443f81b701323a1c3758e7c8ae74a4441d904100ce0194034806b021200548c393571369156e28f845a89bb4d5c4e444d18a3e18049e344aba6ae25fa246c035007610ee2238065006a00ec0358511080252642224015aab6183400d8015087625ba244c03900761a14243c5e50ad510ee2888c07216d0056aad843d13ae556c462801513a626bc94888450ed2210c3e685070876261c8bf888c887741340a8903b11190056aad8037002a) (ReplayFast.packedGroup 6 0x415c12696b904a23a4c16e832b07ba082c0b48137017901a633c822b044620241be84c880cf4fdc188935c80cb07dc8d4839080b717dc11b80a504e500ee09a811c8073003c03c87bf04421b4201bc00f01e6021c3df86d0806b17942d186b6805704e425f818509ce475c40d40158c3e210c37240138cee5932008c5892abd003e007843d0022248436b801511d2241c01589230076004c48d91e70e22167c48a805b123219d42f485eb0c5617fc48588c904520ad41278657082a3faa009c011087a248400985d90e2d004e01a82b30022241c00a88e9002624141a9843d124244fc14f4035802610f401a83492ab900d60088907002a23a4009890506a610f4490866f227a2322009c43d00222484337800f002600ac4918609002a23a448380371086210486e87f127d60dac31a8627122600d488a88c9122208a415a919329be225cac0890c806f004421e89210dc21c5a007c43d002224844838037123607e448a85d9002600ac4918609002a23a40338065001e464c0648897036a0d647cc8ec506d63edc4828181197500de21e80110026005447489070056248c388805b0bd6480446482b51fed004e0158011124600544748907087a00e401d858903f22454009891b0e22016c2f5920111920ad4b614013887a0044490858903f224542ec802b1246182400a88e9120e162c48c955f2b7e11b40f283ab112e0d6437080131086210441d86ab0d5a43743eb87e5213243b44828cbb2cbe196c263891112264aec755890c80270044483801511d20d640fc8915087a5734490401180ce01a40088321002600ac4e980371382159c1a381f8806f10f401589d712b20c4400a8901006e1b84472883b0bd64264a558943006a44bc15988c306b21662009c0110212004c0358489129d01ae2b4858900d201ac2a685ad0ab2249c9f586350c4e00d446687b11be500d601a8039052d156634e85588ad33f3449386a103f2253c2acc5d9002a23b4a3185518c120d4438541f9807200ec2b44013807200ec2a88569002201a40338321021215642be8013002a07e447e89b90bb2164c49f835328c5164e350836b23d115f600a88fd0c12159c4dc86e110764264a5590ed127d1546008801500d2019c19081090ab223f401a80390b1212244dc85510dc2237441d85eb213252ac49f823527d618d4139455980d201ac18885590a9a1b8442387230afa16b41c1835123e515f6188855900ce019423681b523e9156601c803b0ab215a418886092326005447c806700ca06d445883591ee20e0c3da906129560dac49c4559802a156424488f88ab319dc1888609232600540338065006a003c01d80c9036a0d1c2b388b106b23dcc7bf8e7b227a3ad431980b50eda3dd21a3c06900d612242d64109887a042424489bc8213004421e89cf12aa0c44339806900ce0c8400a88ff006e23840848347128212361a995ba868f10f400a88ff12aa00dc47085eb006a00e401d823504e64fac31a941f1ef904262f5843d002a23fc0338035007204244a0823504e6433c7ab4109859659cca554037802a00e412282b5039e48047dd4011887a00ac00a803b23ce00444eb88ff137a2554388828d00b617ac470872506d62502008c03b23ce10f400a8011006e0424388828d00b617a42ed896711de1c941b5892a821300ac246896e806f10f40158959128a1c442ac40118bbe19fc01d91e7087a00ac00a869b0022240447c8711051a016c9f583510bd623ac46382cb27ee073c84c8784802300ec8f3843d00ce0194008800f006e1c448fe805b27d617ac1a381b502ce0424436886910fe1c9442e40378b2600ec01b949d23ce00ac033806500d201ac8d7899d139600ac4ac801b0cee26bc2be850711ca1b8c421883b0fae426441294ab130e44c44a145938cfe19dc01580150a8e164c4808959135e141c371883b213252ac9ef89428b2710442cf869b0e225034146457d8cee00ac6d6895888771bb42fa8344882719e4953432f8dd63de2089c1691e9900ae015832f12aa044c197894f082610ec48381cf0b2600e40338065036e3d6221dc32f120e044c197894f0826073ca0f8f5c87530b2c98f432f88760d6c209832f0d1257dc15a87b8865f10ec1ad8413056a1bbc197802b12421a3c1978413048a00542f383a90e264f3448c43a992360cbe2098245002a480421d82b506b608a4301802b0db200e441787270d1e15f408985e70e6226e44e385dd0e4a073c2a38607075224fc7de8fbf07f20cbc2ea47318bce044c1228015240200e438993cd1f82073c4da457d939e27242be8411297607943c087890aa51c9e21d84130dfb0ad41ad86ef8f7257da255c5e70cf612aa209c43b0c0600ac21e88e10bd61bbc4e789ab12aa0d6c20989210596207c98f91110d221a3c42a89991392451c878851f1309104e21d835b005600d401c8941046a09cc15983850f664104ab084128ddf17ac21d802b006a00e434486ef128208d44aa827312420d6cafb82b3062246aa377c689087600ac903931e8b271bac374941c89571c4c377443b802a00ac21e88fe872f0d8439341e98d221bf2015c48903d210ec00a802b11d2231c47c81cf002a231c36e8035007212ac430402b83d21d44015843b072e235c30185df0dc220ec820859311a61ccc46a4593806e00eca4e915911ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd741ad8ab52bda2d4a453c37117522de44638b532592229c1ae81611569229e4638b5316f22d7c188837117521a2416683830f6e1ecc3f890412a02229a463cb7916be0c441b88ba9116f1a24451c35b208657da425c37117520d5c45b8b93118e2134830871b1096228a463c3711752444c2d98ba30a3e050c5c648b18816103401448a7a2262e8a1b8cb9916f24f14387955b16a622c45b688d906e22ad41ac92a31162229a462c33d174d22c645888c5118d22c61a988b0918f556c5a98ecd174e195c5af48c5a78a0cf43878ba691874d7496548bd87060c445af48a38e36228a453c36b16d90ca61168361065116ce89d9113258e2e345d190f11749127e46c85b30d06144c24f8b930b7b1c9c3ed45b3974e11b45d485b30a0a14445c18b990bbe22dc3728b931076211482087212d022e34826814302c22e8c5b68357222516ce2368ba9174e41bc27d8b8d0b9e1004205840d0c022e0c45385b32c122db22d9c8d910ae1a1c34487c51fba2e9224fc49f0b8a40ca24fc5130d06127cb018ba8893f2e649148b8d21ea214c390884d20c2144c45e8b6d06ae16f42d9849e8b7b16f41fc9039065122f683e88bd140a14245c1449fa4522e3487a88510c020d5c2db9675093e2d4a45ed07d2d022e0a2d9c6d3156a16bc2d99229171a175c2da8683109a418442887d7093e2d4c1ad88bd0a8e1a94839866b2bbe2db245ecba3104a489c5c1449fa4522e349e785130d0643fc3eb851b0d220dcc45e8ba321f2209499083af03ca2e0c23d846122ee5694058849f054d22f62a386a520e60d1245bc6d3156a22f4426871b116e1b9245ec6d3156a146c34888d9230e43d42df8ba3171a08e45a948b78d2216bc2ef885717064e7c5b646d38d22146c1ae86fb109e1fc43698ba517962d7a369c51b06ba1a4437d885310aa1c8c34d872107060c2c45b867b062e1c4c28290a10da522de28d835d0d221bec426871b174e2d7c6fe88a291670b2c19248b1aab62d4a455d6b50a71229e2868a0485ab236416a8ab50c8b0da432248a38dc60cf62858a0485ab148c0bb92b5230e2d4c2c28ba280d30b2c034415985aa056419e45858c2608ec1b381f7259216148c2808b056107ae1158eb88017002c0f548a1859611da44ec3ab0e51225e2cd9084847307dc11c4893acde12c2448c35721b6418c965488d89de049212dc0ed04b6221ea619508910700b406d91748fab00fc73b83d5246516a628f85a8886317142e584312986539a0aac0fb02f205522c9c23b25920d9c0e88592814b44bc34780a50d222ca434487d5059a19fc6ab40a58d1e22d434487d5059a1a1c05246b78cf61e949ef40a58cfe029208ac10b096102de10796b6800b17c435b400383fe4dcc3a180b70006001408a487f880e41bc231967c8473184498383bf018e0dcc158823d04721f140148127258521b61b092da8d8b19ec2cf86c5273a56148c786cf07e6053c01b483d8bf620f23ead12f16811a8e794812484230844abe45a18c0e179c2ea40c3891e030a0f8c1f10b42490a10bc38523da207a0a1d2bb221e085c0fa83c30d4a1844ac287d509aa1a8c09581430efa206423c40158bbe143400a905c884f178c30f87cd0132109a434cfd7204100c633b803090c33a84746856f1d452176a29832a90b302140b3485786ae436c42690610e361b8c425c64d208920fe41690fd21e900c6018802f2c69150e38790ea81434a448c48542801f003c0504071801e01c240cc00f23591b7e00786de82bb003c0ae4815801e5052405c00f18c1202600790828fdb003c8ae47e5801e49ca3edc00f1de51f5600792628ac7003c2b147c7801e4a823e2c00f26611efe007909c8f73003ca604645801e19123d8c00f2c350dc600783708f4b003c9c2478f801e54ba3c4c00f1d59100e00784028f0b003c6fc4781801e202a3bec00f223d0ffe00783fe8ef3003c8774029801e00a203cc00f00f11dce6638be5056a2dfa3b8ce9904923f223b6c33106911d8e59990fd2b391d4e2da85b929ee1b9a08dc1330235120e22a852f030a120c3ed94d680570f7c01540138596004a1c8c6a50721169633885a48ea319dcb2447478bd6590239cc5eb2cb11056048841480a30d9402847318cee3a4a393c54b1a6904a61e881288b0b0d9c2c2471783fa542a377c2d12b451aae0c88a1c8d3b007cad346798dae562232dc6d92aa1195e33b8f2c8c571714a3f4221801e0fdc11091c68c4f061409880f7098a001ca2e402b8a6200aa2ffcf9b1f72062476345dd8bba2c242908cdc8bbb148c28f8afa8bb741ccabb45ad8e36418416593a10b6a0c922ccc6912ca1164e00781650b96101c880457d801e574c8c1456982a6350a2b3d0cd009915668c3884d0e364a62264c47d0a75131e2869220838b012c02381c4836b017c02e81b48913012c0228fa91d86114c7d1443d8a663ea220ac00f047e54b21a3caed15ce141c57a40cba416033c0658495011a1834a984303801e5372003c7450f7602e400383b0852f00b406a871884a31cf405482672985093e35286a70cbe088e85d83cb07d212b20fcc69923c9042617f92af060503269bf9369088a09cc2af84f0817b19fc25840a5801e574c3354087810e35842848aa2810f141c2868a9080d708ac16581cf0cf2177442188411076478c30f87992132) (ReplayFast.packedGroup 6 0x18ea033c35500cd28161b982fe93ef1a241ab82cb2ce2411a4ebd3f720c64b1a065c0e70195274eae88c62939f18b42ea49cd8bf61804aec81b31a65272e63193f7173d0fde1fb83f30c7d27261158648938f182c23c43dd87ee0fcc32143d180020f741e88e52938b0d7c32b49c3a222548a4e0c045009611c24dfc35d1f2d0b060b3839a857f0afc1608078937b43c41dd42c385860b1403c49b986ba15ac8a549b78a164a624dac5df0a0e11f445549af9992295c66a8bd918562ddc67583fb295d26ae1ab835b158126961ca91e69347183406092aa9343177c1cb499d86a6597a4ccc47d2315265e831886c932b0b2cb1848a7914e30224c9c51f05961a3c1b0886d20c6597a4c8c5d905a9263600f96428fb3210c03587d88e1318042f1822b27ee4654888865124390a568ff82948073011401c429d8d3e1c22149c293053a17524c3d2710dc9240609681b08227044c77f47b1881a1ec247ccebb1e2e05e47a240079036001c3ad48a79ac232cc63194171ab11d2e9a6874b021b1d5408648158332205243fc5d912011b1629188a68187182c06145f190fe41322d3c5e70d891136098844c821b04c408645a18d9a53c2202c40511f10cde2a385a083b3169c0ec40c9866e4a1a032c6a500c900de1f9803680db17c4064405180da01441af8359190926161aa96ac9307038c0db498194c2294c28f8a5682ab02040aa497f809600a41c784b492fb1a149cc497986b60d5c5e0497592323dea4b7c5490a8e173c2e48c7e92db37b49c78fb31e9205b4742496b9f663d240b58ef8899b1a4437b9121099922c6458850086030c044b58e7902de3bb24b5c16d02d639c20ecc1d900091e36017878c92d33d2c78f817d1f71259e073924492434c747da47e592421f924acc9591f65258e06c80df1da1220e1eb8882830b3c7c7dc81851d8d257e1b89030887710ec3418348887710ec1a4495d9dce39d40b78ea492b33e8422c8ec092ab0abc99e4917922a075c48b4013969e2dec5b3801316b1254e16980288bef2b0c5728b070cae2b5a12ec5f704ba17524a7c1691d31252e2fb82748007035c00144a38536437a217c4a3085d13de031805f09ed251e1319548928b3cf475981791e1d00e6072803892870efc3e240038266000a4a0d0ed069524fe1be8f6691e7170c2e7844a91e30ffc47988f0927714441e54939893a13f249ac2330fb524ce51e8a131452195c52f4931aab6501a132c265234524be2e4876d0e1501de03b9376925b053ca2d84f6925752f49139676924f43b41a44923a2ee595c280425784ae099c2ea4921802e059a48dc5c5251d17062e0961e879739f478d8ef084d70fa41e5425984b209aa217c149247109b612e842f04d924667b5837d1f2d245e3429567005124563429386884310844214627aab60ddc31349138d8e53b2488cdcf19b5243e4858ef092073ea475e84591f3d17b62f693f88e7f53ac9a4873e855b0b8c33585d10559193e327890305a90ab615691068887171c22146278d4204220bdc17b1e810f26238840507910e6e1cd86271d5e060c785426d872a0004134826d04ba15949d685d4921b070c0f0873f8a9619aa14bc2970e7e4af2109c049042601e2485cf6f05ae3d62483c04900f1241648280dd01b239b2482ce8101aa3af22cecf4b1d8e05e478f43f187e20e3c05d859d078d240637086752625184e309958491ff10dc97b48fd84920b522a7c2490a9d043607b811e8087010c08648fb8bd25a723a4c81b25c64d32229c45327021d24094472b81ba1c64395873f0e6e535c23e809c87473f4c0ff8fde853f19bc18883a3053d189e1cd817f02f63aa2001c2810005114622c8626886b0a8493543e588a210d41f244519d5e3c2c0c28f4887a70f4c22886268ee31dc47f3411382263a3a47cc6152ad123ce1ce80288cb7147c30085df0456414437286510cb6210a3b3c767005123c61c98028864b08ac2f08cef064923be2d9855a8ac71c442b146c58d2e1b12181c14b01e20c0a476c2310a8a17c42ea48eb8bf62242474c5e1122d2066022881891cf07040ed48e587be0382470c6630959237607683ed29c90f861f084848e5f1b5c3974599859619dc2cc421786a6085a46dc68924dd2366011801d0485235e1b1944a91ab13d427990b12ced234e03a811711252346289964b21d5233e2af93c0919b011c02482fe8387070c0f048cba93a02ec0fc454f8a9e0b52462c699234d22f61248e94914f148428e8d309097127c5918b370a322cb224fc9a50a46147c28d8b1686e30a8490585d485ab2e6424f8ba710960b54426871b25322d7a19ec60b28090b5619e8b6d06e20b545d4484b918a127e19e8b6d093e4fd4369c3312cc516ce42987212d010cf64538b9916f216cc5d29265174e0cf442545b3893e0d441b88ba917322de429186d3172616cc42a8723117923262c487798d12449224fc49f156a1de45b6837117520d8c1a281b11f01231e7e18ff905ae3c02453cab5093f127c5bc4779914e1de45d2867316bd1de646c8779059a4ba4289857c8ef30dc45d48ba7114e2de434d866d11b223243bc835b16a5229e16688a7118e2de23bcd2c9059a57b40b181650ef2176a453c8a7174a1a6c16688d911962e9c289857d1fb9232e4538ba511931b74166834f1c524ba2463c3711752)) (q (ReplayFast.packedGroup 6 0x5440b085050932479c10184f90186084c2088255057e012c848425584aa32d46568cb30776203c5e34255914e3294372883b213255cc60590fb180500e627a84f30a0a12648f382030d360b4ca8b8ca50dca20ec84c95730cfe13cc27a80391fba0b243618d6304560d441ab8ba1234a302a101c94d19e231ec67582bf194a19d45ec8d77242507264c7816102ba26bc27a81090d7207242b38349079507264c786b91fba0b240ae862f0c4618e40b08151244e13cc27a81090a0a126427c91e70baa089c0e487670d863e3412a82028ecf057c0b0957513820b0c12146c3aa2e0b4c65296cb0dc9170633287668b57337c679852519a9118eb4b84298dd63e32194d5e904b7418c194415d8212057433f84f5209a140c91385cf0c6229cc0d3c1a705ea068a0aed26502ba077e52b8a8f03be29f2112c50520dd077e5488161148a1664518415da4ca057411281091f2105760ae8d790bd608944c781df09f6172c12d8a1c83bf263c6bc85eb044a12648f384290b8209bc13a964f046616ac0ef44298932479c23180890c8610a403793490d85089608486cb0d7235ec1a784f51226489c112906f1f1a34147c54225931e3f74913816102a219fc27984f50a0a126427c91e71f1a0b244868d750186089403c880b008a271a112c22505e63e040f7893f1aed35d616995171aea20ec84c8d63065608ac5bb8357174135ee9f692271af213d448981091af60f2c27d8c7f1acd35ee35c898f1fba05846bc84f5122619fc24c84f923ce525428282c9244e17ac0a882cf1af61704137827527fa089c4538d751076410484c832b194632d463d94d5178d35ee2f58463011234cc03794eb04e135e60b0834882bb19fc084834b066254ec0ae93de931f006c4c7878888e341342384d75994a49b494d8c5c9ac7410484c8327194632d4ace8c98935f03ac04442d3994635d465a41cb847e0b4c0e547b1aa761d9c17e410982124db2044d227267a02a404485028213042436686cb225202ac32147678cd21e246a9410982124db2318ca1d1226359a084cf5b00ba01bc08481970326508417ec69b0a061ec47ee4297807a0a5a084c0ab021101ee2e4807b08f104267ad912900de038c1578631135e190c17e86bd0b3e1d9c6f181088ecf40b42e88766935f44a47ad82af0c6205344898d331af21d9e8168669068118c68948f5b01c60abc1e4805d0c62190c50e859f04d6140c3b38de31ac518c68948f5b01c60abc1e4806f26b2053448986b90e2634cc8cf8d7b1bc634cc6b38f290cfe489c27d85050932479c4d78d350c620bfca8b8fc7173d26be1a5873f2c3918c68f38ca51a6a0bfc3728631108626bc30f8cf3181631945d094bb1aa935ee4898d670a0505fe1be820b02fd35e66f182cd27dd35de63d8cf306c22f62682d51708e2021c2868d0d0a4a34126bac52519311d9e0af815b0fb612643b346318c623f8217ec2fd22d935ce6058cf31ae30d4c65a49af8db257644d7835b06ae2f1a476c51311d935be28085c50b961004aa64d299e8205f478947659d6e06047a043098402082c7e8415581020364694815508fa1d9217fd40106125004927821b05fd35a6017802d1ce534ae105820d1ff5076e10d81da91fb34ac7d8473b8cc2199436a46319f263f0c47e8e9087d701fc0408e6e8573482c31886252a4d05fe040817f05710f261e483eb0e75359e2e285cb0c7d0f2630584750e76167c1e44c61a80231826b2d1b1218e525a2aec5c104de3cc42f5964f0aba43440df96232211358e16793ee9aaf04d409c8eea9a930d8c1ae8c7485270a4c1bd40bda25a02f438a4d439fca3b641408fd89a6b17042784d338b8e173431f4d2b9f7214c47d5493f9f0224fc7b74d2981aa34660aa93f129712e0e5c18ce90a323372238cd1915210fae1f584709a3329f42928a70939319dc4e44cef82021f9265dc49f1a8e2cdc2938d38994b176468c48e98d1a351a043c0871a3922f65768b37166a2acc4748aca8e7b19dc128c2cb0c9103ce0798250860f03b4183873c84af3f1445e8fe284a3094412b8307a4d20c1a473d40111ce46a2476d03f0a01186630c88ec98ff03b499e4c6983ee0bfa630c8e70555311e2c492fa932317844c84bf38dee461c300860317e5096e12d9354980f138c2d24ba9a77e50a431f4085a70602149724b67887a2d9a450c6db114114ce2998f8a849309247ac482199d620846644ba78a1234525d2cc8b104232b25d1c1d7006924d62038935148d07ae2f081ea864b2134830871b06492e66173928096832d047c54b679f5a3ecc2988fa6887b2d9c21e4b4196823e325c9c07526652e3615e83732a792e0e28f851b19a52de620385dd1f65246e119802884b7096c48d4b6d85e24a0221ec43d1f5d1126119844896cf14b42978fa496bf1c548114b53a76a33aa5a7c1cd00692d062968f888a673e242998f8680d71c547c8406980d601a2596c9ed13e2162c4f74ab5993e11f46494a7381ce5a4a4e7c621139d117623e845c948f17ac8914a1d8b8a172c320405b80b623c2056d28b015a1cf404484748c775a5ca8d896a8c4f147c93a855a8c1f464c096860f0c4d124e5ec8c2b19e658b463d444b9a3a02645d044438c0e18ea120c5e90ba60904221844b092642a231dc3dd25d9112622486210ba907b62e485c303da) (ReplayFast.packedGroup 6 0x12b41ca8c7b000212c40858c9919461a4418b812508b6214442790ff0f321fc460d86730622449416d82df0b120b240e6866b209e1a9465696c90775021e0e18069010e049401c92270bce43ac28980bd279e1a0c2568345021633cc2f3814918ca302c33995ce83af179c3068373057a4694a9e89a3018e1baca86963f2051070e0348087024a179c34180392452144c25690eb279e02f41a29227018346c44e683950002042c25a86db02920c0406090db0b6e314461c8bb9188a2144426822d263e14941fd881705924224b3c866b02a231743528501074a0a6c2e5883f0ec646842c481e50836107c136886082930e54000860d06e60af4a4a966b1346103420581d103e607bc5d48029074a5412060c6730596124c18083112c2e1e5a043d26500d3021c0348cb3183631ec1a480c1024a1c541888ffd25fe46dc7c840c186e6183449b8cb5007219fc34d8417077617ec0a480350b46479c94083a5063e0c743c282bf0182268c63041498cfe306c33b860d196a328c3488937195a52a42ec8b6b278e073c16995eb040602b464581c31d11021e0348bc7196a328c3488cb30072306c361808682071a141d08393210a0eac2c48812810f19dc30194890bbe17645d2406980d2351404383731ac21a440818cf106921c543c1410398c6183420b8cf1069235641ab85fb22262244426815120c2272c8bb95ee810f358460483610d2257a4426906113a501a60438351020600e41b98c0b00d2049425a825518c9021e0818c65010e04940818d470292356c34981df1aaa179434281d710821e643f88cf31e72551489241d783ae04920efcc0d19e5075e82592191a39021e081803900d333cc33f8c65069219dc0eb8069006a168c9da81cd2502021c18586e30f3a1cc2034cc6513623554af886e100d22e820ebcc0b0602195ca3180870bb24ed46aa41498072040c0a481250cde12d4352856d1366075c60595250472077cad093572362198c6aa85890aaa1764221882a83af040c63282cb13660fdc6aa859b0d0a225ca88951523ee0e84a0081d703da46c21fbc22d0a7e17643248151209a45dc69c908f1a39095633785ad28c6195c41585d90a0a021cb3f8d54829310442cf848682070fdc081825506a216ac1b9825506a216c40a482cb09d6177c2ec8c39276a31721fbc10300720d441b983f7024a12d427b43f78cfe10442cf8b9883bf19bcad081f72a0259ac415871b0ae9040e08181df024a12d42be80390b560d5c1fb85df0bb220821fbc1df024a12d4081857d0b560d5c337803908ae20ec82083490e2a33b471a901d07ee461a2d5c1250cde3c9427582cb0bbe176461c921918b915f633780390d4a56840d981f70c2659ac11c91b10aea21043f885548aeb1b8422b85e105a915569ab85892bce1ac4259830b281231a20efc103082e095401c83490292077c1ab8ced0aaa177c2ec8b53199115561ab8c2b059617ec2a0894d08ae4f1c1fb88430b5638c487f82fd080e05442ba82270c91077e714939b1e49052633b814918be30ac9da85fb03be215a275cf2529120b2c2fd8c5e8207040c31881250cde095427582cb075215f45fd88f70aaa19842e046318206095434d8301069238a492885b1a63e3c9433b8bb8820700e40bb85470206049425a866f09ee0d845fd84eb059615542bec5df0bb22f9c90c8c028aab115c41d904121ea2fc482681510c92089c115916716a113de092866f1e4a0b2c275cbb9072e0ea42ef92271871040e208859f06920c04801900907c61aa435285470cfe1b5418f82ed0206355c7958f0109d6475ca4244878d4a151c33f92e908e30b8c36a44438cea1fd438d855523761b9a1fbc35719be30ac25c83dd8cee1cba101c5c11fb907b63df904c829319dc33a8c5c82135314aca81f5077e1efa035c6970cfa4ef201cc46d0072049426f84b500d62a441fb8471209a29c452b845b109e1fc48238a3080ef080c74d406b87ee00e4084807711da01aa03bc3f7007245dc03b89470212598c38a8e9b093a248203bc3f7007245dc157904d2d2613dc03b81090292121c2d887150afa0f7474d849b093207b405782690886346a2d8c10900720abc1fb9177209a5a4c0a48349090f234428989230405110e24384428abf16c48474149829212743188500896b1a2447443f782c20fdc9fa86bc87ef05841fb86e50bce00e434184f70a26056c0af90eb0c6a4fb4449892b122e0d121fbc6e500720abc2f386832452144c913903301125a4c2e985cb0c62359c1fb8149125612d42af827306890c061808d728dcb058435e44499aca17ac0ad815f0802112447846bd8d7a04247e546bd80721c522dcc5b90c9115f62be86bc8d870c046b88d768d7b35bc49046118d4a1844335894308dd159e3d2902c87fb19dc51843019aee5754aed429b877630141098c5e84b7183415e950c84ab1a443478d4084270d844cb881e84070c0437580a683bf143461c41c986861bca0d3c3572836451a0aec25b2b3900e67948038819b0ff4a33403982ba042493280cd0072077a066d22709e6413428185c50b96033435c86bd2a690336281840d0b9e413433f87b1034e039414d80cc8073489c33f84f3039200e483794bd09f617142e595350b46235201cc1c9131e05840a8815d244e042410180391f71080e27a84f3244e))) (q (q (ReplayFast.packedGroup 6 0x1494612939f182630cc48485f322ee0d140a881c3090d046601c841f0a32088c19c85590d06144cafa8345087650d408c8cff09c61a34339825d19a2142423e85350ffa1fec3fc87d70fe2418441286af19f6162430383910d4a160c1d5849284bb256c67f840122ee48640ad8cf511a6169412e8cfa8233088c1a294350a2610ec3418039083e146419c86010d221bdc4269061023245dc90c95e102b6234c18e8337075232046038c7c866f2f7c6038bda863b45dc0a894352bc21004289831d12520eec12ec60704ba112218ec21305960cac5ee8227066d04663488519023213342848c7504260c72266c6910c02146437b88530e4216a42d583a91902133463a45ab8d22180428c86f710a61c845e984cd17bd16a61c886910c02146437b88530e42332c67b84cd89c6414a08cc6910c02146437b884f0fe2214487f87d7075e2ccc41281e5199a31d42718673042613343598bd302320c2c50245a78e26181c2d3457da4ca088a18ec31d17a515660e88222810f12ac0438344883f107c275d3d10445107e111841f0d06144c46886f102c210ea20fc33919ba1a4401c8b831292309c11186830a2657d420f8509198a45dc83e878918ee0d1410995e117a9107e01c83390ab233641118c270d06144cafa841f2c120d1220fc67319ba1a445c1834318ee084c5ea860d057a0e4420f84ea8ab31c4c111c46d044630a41118c3104460ce401c85590a1630cc61390f5109a1c6c9368c2d0abf4ed490c4559867200e4111850b1866309c61285558b6643d2292c5090b5112d605890a2884b0d844e1965e860311f48d042db969e34ea135c22b01321cf4212815107f2140a111c33900722e0c1118715060212d4acb834905b613ac426871b136e33f448884e3202a09ac80e44b599ce142c292430184460ce401c8b832b2e0d2416d830119a6339c67283f78a160b4a180c3f719b633f418090f50ce6213c20dc7f126ae162488a43f78d22142c33b9299108220ec3f8904121ea1bdc66c8603222a561c5ea42db9706337467f8ce91a0219cc271850b233a106c5af4223867200e41fb82db044614242859227199d088e1a48b830a4a12d42758851109a1f5c87f871b2532336c67c867f107e20945998223199d13ae8c390f519ad12d65c1852519ba340467d929910861f5c87f8825105a2ccc33f8cd1044716240f28511044621a216dc41705b50fde40682db867200e45c184eb07ee149416d959706024a6441d84b520822fcc66e83af19f514966748ce70ab2338a275c5050a12142c6678ce720fa0c021fbc3390072565c2758ce917ae31e41b083f689d72e0c1809299113a12d2180cd0117c20c0464144b5908620ec3eb9041213212d4249cbe3190a124c165871e896b1a4487a86f70c062f52249ccdd17c618149ee917719a10ce62c0833887ef339c63c8bd70a16195a0b9c493059608ac19587ad22221da4423817307ee026468a4493991232a404c8f2086db33045d5822b04a10ce6914840701860ce41b6834f0e2a4f4c71b9227209a05447c88f5b031e052425a8ce8867348a419c4477994e353468989a117f9107e271884f10a61fc439091152d0e14d219cd22706da00e438a8849083e101c9e9904d08ae054499e878908ee12d2128cd231ada0ce466085df04a10db6913836c890f42245d8436d86da00e4305840708ae121c275867b0bce1c4c2558c290b8217542d38ce30d1e124c20393d3292a13de63c83a917ad13ae243840708ae41340a881610f1212d66738c29198e31e433b85df05960e5c3248bd7045652545ba4487a452121a249c34502c2457a243c40708ae030c826815102c21e2499e84778a360d2423b8e97090e2dcc6128ccf18ea178416589c8890f499c04c8b7b16b2177c33b82cb0b721cca23bc51b0d22101c8b39495044e11dc6128c7504262f4a23bc477182630c44d08bb088ef146c34884771906084c5f044778bbe453c33b883b0e664264301927d177d04260af8407021218cc308446189761314799436d8072107c9148b7d1866256c1a78d0106da142c642929f059608ac41d90992bf20caa20fd229228a107a22bc0450096271a221c82308ee16ec1958cb6883f321461982cb12b6340400d8407126a52545f1904d02a258448888847229e106e2888cd082db3de40b68f3e88073bbc7bc416d82da39ea056c60b251638fc05643f7a29e4a7c5bf43a58bfa0e4e1d787d721fe11844d48b3286db058420193da867331c433b8d6c863b0e4466543018d220ea216fc6890d22329a16dc6910d2633ea169c45b21ca4b4214dc6892bd105761b0815c84db489c66842558a1a157a11cd013201e12fc7974203a1320d4cac9963c822b34fc98f8bf681831a14842403988da00e205ec11505b500e605e81d1017a179c01c8069868a4f3a01cc06914622a445228a7d0d2202f41d48a1b0bce00e4a1a94952bc2101c04381250a261a0c9e784ad018212c20f7c3610651077e88888552bd102f60ef95990179077e0b080bc83871e24af040bd80d22a3c5188a9114fa29142cc8a5681671b7c059836d0386455a034c069017a07460b081d0817b01a405e834f22e1070e19c81c283a3144c8b990f68387103420581d10051052680e8f3b097e409205ed14500d1021e0eb831680d3021c0348cb524520b4c34180390a26) (ReplayFast.packedGroup 6 0x30440fb8738810b021401c80b302c2413408a851f0a36310a08ac11900d200e491380b302c24134042811518b230dc4da8c42822b058482681150a1605cc2aa82d3049505ce3488c35258220ec42290410e42461c2df925b18922ed420b841e822b30fc0e18c4c8167489c042811900d200e4059851f0a36310c62c8c3706523064203904d0bbe0d5c0a8839721f62e745db8c530c322d72059c11900d2021491380390166316461b8c19136a417cafc8c4281670d24059850b022a30544da85df182e182c455847b06190456285869106ae215c8b085af109a1c6c9d240b38d220d246108c3f06ae14242aa86fb189a214c305925d061902160348085069e45c49138069023202141a7803904ba142c94c883b213202cc28f851b022a41340a8817316d20d5c96540b3823201a401c8085069e489c12e850b253221143b4883b2132410433b83c505be32245b489b5207657e405942df823201a401c8085069e489c12e850b25322114390853908f620ec82086910dee17e416f830da09a50140c88f8c85bf04640348039010a0d3c913825d0a1619dc34892e7253220ec82090f510821fc45e59099078a461c1dd8bc3082e327212ec25d0a3634dc1948b95209a05440b9425d84ba0ca468a8ca9172a0d5c0b9870902a24134697425d8d22097416f82cb06ae0ea4b0b86fb0f661fdc4268385070614dc29c9061043e037c187830d07be237c471937885bf324c5b885550132327c82695191d2d0976284822519262e142bd8d08822b325c10f8b88821314148ad4085a28a046403483490072021438a8e371f22489c084840710924094a4a91b70a363ff418884768213042428f851b1a5a0ce464b41098e2a4092042c11900d20d2401c92270cfe0454203904d044a115c0a8815b010a291ca4a8227046607b40618f8d1f22146c12e867705be32245e285df06b64b9c88c868702120eea16fc35723c109766548bff07521a1c0848d4a8187030c0c88f5b27f64a544e34115a44e0464034834900720b7c28281f3022a097428f8d371a062fbc4d08c9684bb097494c8677107602cc8209099136a0f14644425d99522ffcb2a825c822b1a4408a92990cee166441d92e72a262f0a08ac51b0d22595437b88530e4214e455a82cb075204542aa8bea83e717ac0f942df85be0ca47c584fd203e064cb1b851f200a3cc41ad8bee8653142c5d342df8d22146c80f85eb0a16142464983a917d607ce3068b8c838714242aa40b39a5e325c94c835710761d4c84c88b280d300e4289960900d1021e02e8dc880d3489c043801b0bce04640348c5b18462494620850924ca31c491486830a264f3c62783450a3207cc92d8bbd0ffa1fe41a9822d0fae418441295df275e31b2034c0870bce046493280691956267c6a783110a264f3c1a281f3016501a69329227010e0464034922905be0ca418884e30d1a19cc359882b20c252ac5f681c317f10ca66918d3d181e142428c847d24ee52aa16fccc1192a328434681c38a1214640e141d79a7a342c34681d681671234600408785be021c19481190bce02cc9e986b7072230dc62b833718850e460b086910722107c21584e306b6189c5da43918a0a14243e78bb30dfa2d6a194d08d010f0b7c89b808702320e441c98c19186e2edc11685090c061be43fb9681188641340a883290d121a3c62b85a718a90e4e1c885e70d22146c37d884f10a621543f887210e464994215838505660e4a215c6910a361bec429872124b648a420f43938a361a442828509182a2ecc61e9089263e138c0a8864d0a76140488a847b2b3d021e89b82df010e147c28d842a810f021c1c98c3718ae1424477842ba452310a1c9c119010e0e4c914841f09c6496c31387f90fee305c83090410789107e61e855518950e4e08c80870c1a179c2848c15187a48a49e78357258e30d41a288510c0250d4a4a823106e601941fc839318750e461ad8357175d0b7e0e882de86570c4445b40b382c202ca16fd1370656147c28d841f023249941c882de883f146c28f808702320e449148c9687230ce49148d2c86731a2418882cb06ae585c9ad432ba26e04640349265072248a419583110d120ce4451850911de2fba1c8c69124520e44284855503862fd41098c9c87231a444bc86fb109e1fc45e58d0719222fa4300825c8673322468183572086156a195cd130a12344c653832b1a5901a62f380690a260af43068231239e07ce1b9966b03e61f6a19bc50911dd0cae1ab860113310b7e65382df0622228c5e2431d80c2017c19088cc8497159c61e42238a2610eca5941d78a12070e5e5883324b5046601c822327a20464111833919a62e0c674831d19ca169c3898ce303ae4b140e18b750d1e1b643008c2907f611f48bf85e301321f2c3e890410fa655b43c386ff08be089c142835101622f5c8cf860d05660ac41259401039e00d467041d78b4e338c34784ab0e260c5c61485e718f20d141098bd70c1a0af495486410856075a18ec31d273e088c18e811919d20ce4669855b10a21f34663917f2a962dd218ec11919d20ce4669855b109a418442887d70f9a1a243008b831852088c63c84f705960dcc18e8b7522fe08ac663832b02a2486a18ed4352bc2469425a8cc684bb0b2c21241c3a3a2331a08cc4eb0afa00e420f8519044604646198c2f09c6)) (q (ReplayFast.packedGroup 6 0xe8c00d43c78cca24ba1d1c49f08f2011419dc3790691020e2a381dd09de079c1f985c928da05c4041840883cf07741d1833b03ce0e8e00181dd09de077433285c912de0e8c6ef8daf1c4237b424f801b0e0a1c2c375876c874707744b783a30d96509c6db83c700360fc4037808887e319a433285470a9624c21e3c49f1bd90e8e0ee85c90e0a006c4b7849f1cd10e860f3833b893a504a0f3c1dd0b9e51344ea41dd83a6000c0d841d38676509c0f383a10e760774332945f03a64e2c26a803929f2371469387a11b310e8619d90bd284d01c633283a100e253e404184d503a64e2a1d0d45f0cca17242e785470a921364a77846f1b8a4c9c1f28b248727205438543918a36147c4bb43798b9e152c2a481650f1d0db62e485c30c810cbe0828858865303b421c8d1a861f2cdc576835715fd0c365828afd09c62bfa184c5e70dd90c1e971844c85530c241d1427f8d124b820bccf3f1d6a05e4788426b84d614242858b1284d72c3c2868b3482f73e040bd8f1284cb007c00b801d046e1f1a128c3e702e10926311826483e70344b4d80ce82e310e4a05415b8a8e101c96f4069888e129caab400380d2092400140c383e6056a001c003134e05c493080c2844b52741f881f8800705c49308002833b0cc41a2417f8d3219ec7ff40038006030c894826a826704cc811416f846a49a2099ce9902de3c1208acf511e0a05ac81140c3844a0c1a001c22500d205c425b8177060e000c0c781932d460644061951d1ffa3f9c805837d0551030e1838003032601a40619359210d030e03481710aba1372001c06902e20c1c25b817700063ff471b8fe7204a3d4408a819703323cec76d813301f6035c040811d0eb61d1405c844f08aa116480c901504f206740614003860e000c08ac17100d204540bf80c3032a53449ac8250800705c403483071fce3ff40bb819703323cec76d80031fb609fc2ae417f9ffa3f9c7a88edb02fe402a183c1711f210aa67fe8edb1e763a6478280d500fa206c3ae875b0f461d1415494bf1f9250047ed425184ba4fca0f8c1f11fdd07d63bd879083e33fb47688feb08a63d320cec3e701da0c1c854860704a105c603481710d4e421c879906f09f613f4a5e8d5d07d20f1c2e7840d0fb607c43e2880903ea1afc873819c85ff14bc7ba42fd84ba12c216fc0ed110d0b6ea0488c485af1884183417182e201a4289812d118a1c5213fd359268507ce13f81f285a73f547f082811da906967c481a51f1907f67a98f5f03fa3d52135d08700d106ae29881aa84bb197c26c425180420f1a125c4cf0cd5092609688c4846704dc77a4225a25e0d22020c041007a3b2a10bce7d04923d9a0f9c2831d95075ea04849d09b106ae1ef84d2834b14c47c3419f9e060b5c7e2417180d216041bb812d06f2067c0b881a4833f04b434f806f09b2183c0b9c6cb21cd05c60968ed30c1e269c3658f6482bf406c2608f3682b73f3c76741199ef602142968f76822b50240a289830355030e7a8894f1e0902ce061843d0165030e23d8b670dd63e342988f8881673e9c3758f86810b0cbc7b7406988da489c0348039010a02cc6398c5b1882030c08c8069007202140598c730a16310496088450ed220ec84c81151846006c203904d02a240ecab98b65292a2ef208ac069007202140598c5b273e31cc6208161209a030e6278519136902ce04280b3133e191408c8069007202140598d510a164a6442287691076426400d8349195652ac60092270186345c203904d02a240eca4a8b96818734c46a8850b2532210c3e692271a2e177c23e826b21262e5c04b8f30816744bc08c80690072045428c80b30a164a6442088450ed21c8441d90990cee1b5c042834902e6101c913904d02a2057c0b8810b0c16115c061815b0a7a137c27184bd09720db433f84b300364ba416487c50742110a0adc34908f614c423a81910336067c7c88f890e2a1b2c35c82ff1215030e2038457209a056c0a883490036291c113823303da075c29e84df09c612ec128867f0966030c1c78f8483af115c305847b0a6211d42378191033e0ee47c88f890e2a1b2c27a82c3127d05ce94c883b213232840b992271a16177c4c59299108a1da4421861f0f9a006c1b981c3171e08ac135903b2aa611ec0a882b305fa140c38a8a1c83871834af7411580d2565c03480390166142c94c88450e4214e423d8349022a182c1864115823200e4059850b253220ec84c8085244e04540b989b5192a52ac5f64173994252ac5fc411580d200e4042850b253221143908539069211ec92d88430c3e183408a89b512e23254691867f03e62e1c2f0822b0fb2347c2d19080822b04640348039010a142c94c83491a16075c4c48ca103e62e3c11580150fb20b6a059c08500d200e405985191a7e02140348119244e3494112904d02a24f4c66182cb022a2eb41a4815b080e276400d817318224734a55821721321ecc523838304660c443df8d6d0cfe4ba40618f81033e0bcc75b82811ec105ce20380850036525208ac22b10ba40ea059c085023201a401c92271a4a142405993d31a7e11f429c87fd0f9a45fc8a28bac816734941a48cc3016634fc8268f8d204a58dc0c881931d2e0cf4803860b013218e48e692ab175902ce6618d250a1211f429c87fd0ff21f343eb906122fe2094a558bad1ad6) (q (ReplayFast.packedGroup 6 0x17641a99463186d001668a8be51912331c0028d1303b204f461b41d99a2a32240028d13198e2f943b981d90b12166c688868b091e0c4461b448f8cde0d4c41a86b083b30d4c61b8311073e073448a4005998e2f941a9822d12c21a6c33e85a30b221dcc2f581d9281e00142b181cd186e345c1d4839f0b5a180c347830b0f1634449408729205613d48d8848f101516461a9822d0b56345c2c8864b186d164630187ab2222437442a91130512164468845ab92c2158a047d26b011e03422d4c69908111696509858394364ec42c18a230b4a20ec9119227142916965088551144a0d5c50d90412132444c1e28a1f0a36147c50c8143142d160e5078a11059615445128a1b10c61a0c289858314321a9c393906f078e285c168851f0c0222c40a881a68b0728441658551144a0d5c50d88630d22146cb0b86fb10522134824906114424b2c25a815105a20b3c45845519422169451186a12762489c50a8a0f0bbe0b2c2c181510aa249222c1d227142a160c2d28a2314364ec465e904d13ba5a3450b45838b06286c26f85a91432138c3888a208b5316948438a231422283c16589dd143618749d88a13069206c41aa8b411f1a141429092472bf2285a2d2c70f0b0747f430e81b124c23f2a2beccef09610bbe1c287b50f664184820931080cb0bbc032457b855a2a1c3468aa08aef4fb427e454b82ee152c4b54567846e246a2aec66f27d11566a6990148aab084418244618efa55a4014425b84b6091e22e920b234908e612387f2811f023c1e8415f847211840af454faab2586218dc20b0f3e0c6a2a5d4f907c90a968ed82a506e10db6a048e9a84cb3e041b68f8c80030004132432980020ca216fc00105bd092600082488497000412542d780020b5a2a4c00124710a4e00082928573000415c4547800232e2079c00101e5151600089ce8a7300048b345358002291a280c00127c113de0008d5e89e70004b15442f800210ba275c00112bd0966000825886e300041b84431800210c226ec00129e5133e000927a8197000406542f180020bc2266c0012c0d12f600085da809b000402644b98002346a25ac00125d1124e0009526891b0004404448780025b42241c00122ad120600095e0837300040dc4477800242e223ac001271911be000956a88cb000485b445d80025252229c001226111260009532888f00042324443800252da220c001269d0bae00082ea887b0004839443b80024e3a215c00126c910960008440883f0004818440980023f721f8c00121850f4600085d4878f000433543a380024f521d0c5850c390e4e1d78fa28193000406443798c1a5a221b6c1871e2508a6116822915510d2ead4918c8677179431f41f3a81207cc2ce4295800240b20a3c001028e48e2072c00101ca0a52199cebf1f5d0bd60008b6c855b1a24aa0427584a626141b18a3c84a7278c1ab89e08483000417a423380024bc210ac00127bd0826000833283cf0d6c1b08a3c83ab180c21241d387f6117204ac523137d020e11a82408037107400d400f86e6003a03dc13b046501c601e872a80cb08540f3404f8d4224c201bc1350fa9006e06e8482801f08c403240098a0e196a000d42300f6000402e91b723810006000800f28ea01ea000c5130012006c2e885c3000209d40278036800300040078df10036151415687152892172400d85c30ba209cc4a0404f9bbe006c2e785d10b8650cc13981d30a05006e007946f001e127404a85c90b8618fca2f800f1dc6199403881d70071003e03d81d5003617442e1808304ea003c01bc037009d020e2e485c3012a18fc03d80e9003619942e886690cc250cc041401b80f6000433285c90412003c00d94a3072606c2007c00f00f508262e485c3012a003c31f41d386f20d2a04ac0ed011101ee03d8dde810720e46a9407b800237c437587150b92249a007c001001d013e1b68e16806f15142a581e0803717242e1863c801f4dac7698c9a8003003c0438000801f0004004c6610b8206c2000cddf0012151c2a481d309de307403d8001072a37c4363800f006e23cc00d8def284a15142a38049110a082444040378012074c2a485450cc223548c1401b8a8a152c129400f809e00260e9849d1be2074c00487110a0a11ec27786eb001e19942e786690cc2006c6a99227006e115c19d40378cd219843328d532d26127c02e8788801f137c03d800f0e22006a007c545001e151c8c38a9315162a0454d85350d2219d492c400f909a214c38d87210a6a578a004c009006e1994330800f0da2074c375834f09e613d48e082c2806f170c2e4863f001f074c3638df08013074c36685470a9202542778c1d07a20fcc1d0814f001e3844365807b0cca15143308083006e011c44288810012367410485771b69020e0e986cb0d9a02541d183a100020e542e885450b86020a1d1c5c908720a644a3964e812b074c36686cb01290e8600083950cca1514330821b0e7d0db600085451b0237dc2a78e32855b17442e1848083cf0b9c15641dd86b60d944f1407b83ce01ec05581dc83cf01ec0ee91290b92170c0f386c70c7d079e03d81dd22520db203dc1dd074201ea041c2730c9d01ee6ef804f00f61bac2e190ea80f7077427781e70b9e198404185c1008a017403d85112d25020e0418ded1c42151c2a481dd09de30742e485cf078e) (ReplayFast.packedGroup 6 0x3b345488689017906ae28986832c0606ac5018103244e29942f1851309f6101c53893f507f2582c27e812515221b64295845b0c022144426885520c21c8c518962f148a0cc452b835d062238f41c082391d3906ae9fa834503564fd428984fb080e13f4341820903e21a9c65d41f18206144c27e93f5066206ac0d884fb244e582c7428f9708960d941ae859317b106ae081851309f6172c913960b21da04d60d8851309f6101c27e868302425814a5882af0aee47fc4ae41218d06144c2be96628207040c59b8aff026a2acc30489eb0d42556c81a89bb15960d4459a8121228104d64f58135024a2bfc2f58103166e18242a18b35024219bc371883b213206ac385837521da2b2cae28aec8357040c3508b36826b040c7948b368207040c09a926503e22c940d5845316322cd44f590f5109a1c6c090922725822c3a0d5d26503562b720f8cadd074649940d5caed05962cd44f586770dea0c3c792868f1662105c56581210cad04d60818125026a2bb457f833915b904d656e89eb02362cd4092867302421b8c42087f10d121bd457f871504fe4494b418aca82470b7c278411b8a264532081cab302362bb40918125026a2cd40818b2f03562b2c337925f1086478c2c28b310bde2b720d5cab31cfe2bfa081cab3026a2cd4092866f0dea497c42190ff0bc2046c57688af0bca1a140d58acb0c064e4c9778cbb0c16413420383d102ca12f420a86a502062cc20d5c11b15da17942c98482826b049408d8aed15662bfc09a8acb02d7164c2dd4135905e2b72091c11b052a2bb2090d22704d5046e090811b166a2acc091940108222cc42fd81eb15fd048e56e811b02422acc59a85e1115a00d459787d927410486559811b166a178411583230dea1b6445681250cde22f492f884315ba1cf43ec8151165e140c82695a107f22c64ab78b308237489c559822b06461bd458785e30a260c3c27d9323080e2c62089c03913d500ae7b681b100563db204ec177290500ae0158ff480af000c2d2402b8baa3c9c2fe817700563fc40a680571e9a03ec04e8ed1008a038c40c880b00f23fbc7f683ef098a3fac90687bd0ebe048a04ec0571e9a00ac7f8814d0baa3c9c2fe809d096e13147f6804b07d2202ca7a80d301e200e47f7852f0a323fcc68c849d02250276058805700563fc40bb809d07e60fbc1f481f0813b175479380571e9a00ac7f8814d0bfa05dc04e807929ea02ac0698e8f1fde115498593910e863fcc3ac881b0975027602b85d51e4e3d3407d8177009601747f68459013a1d6c08d91b71fbd02763a287bb29ae4e040948e8f1fde0bf47f5405780563fc40a685d51e4e17f40c88ed100ae3fbc22a809d1dfe12747f984a10b9214bc7f5803907b212dc276801b07323a3c7f6804b0fb902760c88ed100ae3fbc22a896300563fc42ea8f270bfa05dc09880f707a63fb402583e929ea3a3c98494d680af064c7f481911da200ac7f8814d0baa3c9c2fe80f107e6202c48380791fda3f4415384c5050e43cc47a402b8baa3c9c0bb84bf02423d340c88ed100ae051477f881b00561d5c3ad8fef0e6a1d1404e82991d1d02760bb807d01aa535c2278b93081e000c04e4057a6d6021c0908f4d0baa3c9c25f8135007e17f41c58057036e1f7413c80d31d1e3fbc01681aa8243175479384bf02ee04847f785d51e4e03ec01d87570e9a05449b5827902d6170a090c4bf0a62239202bc0570baa3c9c25f813502ee0e2c090875f0fc209e49b384e68717064c7f481911da2175479384bf09be17f477f80f700563fbc078838b00f2241c2c88fd1054e0a1c47a411b8baa3c9c0bb811a8bfb3b4c7b642fd91ba182c17e44bb893a3bfa0b5cf4d1dfe05ac08981711fe50e2e77f83cf07e60fb41f38ff11fd63fb409c838b08b212ec1d887c30bf31d34001810e8bb728c42918a3a8bab0c64768813f036206dca048eff031e3d347fa817701a603a40788e8f02263fbc22a8cb129b24c2c7f98feb0e8612643a78ff102724d0218cc13f0631174607f813f022d02e63b780b88b93103c20e85c88087083c02145cf8e6e1fac27345c9ac6e3a3a2e1d34d1dfd17063a6934c8b7f03e43f442fd81da10dc25c429980ea05c417e8ff282e351b414c8171000317ac00042fda9fe04fc08585051e4e137c7fa852d097e0bf401c8b2480db41b490f85f323a2145c134825f0c6601b22ddc5e7090516e653585b91a2616fc2dd45b9999a0d5c348851b0df616e442645bf8a462c440018a6a8b7716e44268ccd06ae451c889913b0c063484683914317d116e68308c3d0006235c58845b3878e0b9426c41e783ce293c2d8c36106a629822d5d27922490c1e183881a8b4f178492f948f0499164602390e0853b1aa4446867f044b0bd4a04822482ff1c3414e82eb02fd15ae1ab80bc89eb166c8fb94012a2102f64fb84df059657743cc8673062202f210cc8e728020864af9448f8a460d8c2b585ad10762134833413d86b244f2002c0051a26123c68b813d07662f92247ca63000634345868523036200146898a63052a32248328d150e263ee2002ccc71a1a001468b848f161a148c1ae88db10aa1c8c82a8c36891f000c53140059d9a1824876955b000907667ca8f9a827b09ec7918c89064600145f285a71e52344468b868f075230da002cc891a2a00146878be5198e))))) (q (q (q (ReplayFast.packedGroup 6 0x278438889f106a60fa44ef4017802e05920dac017080906ce00b85668347005c1814185802e07b202dc01700b505e600b82be82c3005c1614117802e22c2066c0170829025600b94f4810f005c1104079802e123203bc0170fd9018e00b87da80c3005c2b1405f802e1f1202ec0170c55012e00b87b88093005c3c24047802e1e02022c01707fd00a600b8028803301e400bc0870032005c28284fb02c201dc00c80170a1a142c20089648033012c022860b080e11e200bc01700be012c0238049223a0062024c05d00c6489c24a8489002e058400188a480330e440c2401780be012402280471dce13e422b80170a4614ac4bd40178032005c0bb8167008a011c7c6833121d1017e04a89b302c2017c030805d00c60b04a678049244e25cc03b850b009601140238ee709f2115c257898a809305840018045008e033408b83e5008a0124901809500ee058402f805d00c2018ca6788951172227c13f850b0205045e14a80cd80ee1b741a484b1012a058402f805d00320114023806100c6045c05380cd092206d41f282130206533c45a889b1132264c44a409580be01740db92530b223ca4882804b008a011c04a81a307ca05e408188b51172138c10283c11149025692985911e52012c02283c1012a061423688b91152229427185191f5d061601c8102812b006400b8177030a059a03bc045008e01dc04382c111820254794925322f606cc19940958582011c043804500ee23041f28019002e059c4ab89ad13b2025429183311f1901de00c8077002e0b040b396628583000c0b0416f8c120f4203bc161000601dc9308713063901de02f8019022e179c166807706624f3a03bc05d02c2017c0d6807700be01740308063092205bc1a1833e82f3011402381788427011402381a307ca22920f7d0970ded07163478f24836b08c415e860d239d06ce4d6899b09c627420c2c6a106d60b348e5417983460f94454416180be01740db81b302c20614255888a82c321c40b0888902f221ac1b3836b0b4a223c0da885f105e219a0dac17910d60b340d98185111608d419f84bf00be012402380610de60c8486c4179864622240b08019002e06d4447837710b6059c0bc41b591120c8c0d98161030a222c00c8017036a218c1b9816711d906d634481b3030a222c0f7815111d906ce0b081b3036a21ac1bb8373111e16940e288890d120ea443341c582c206cc1b985a506ee223c0da886b10e20614445805f00ba012c024804700c2018c34d87130e52221434781c510f60b04182918f059216242d1899d10ca22043d587a9042643fc45084c32d890b060b0869b030a222c33d82e1078d06d61b481608367058400c8017215a216c0c2888b008a011c25d81b511120b1c1a282c1030a222c2fa816100960dec11881b3110a11bc43c83af038a21ea163c161030a222c1a1836710be21c402e8045008e01842d282c7056a2512160c70d0b3906d642d81798d5221c402f805d008a011c030806310ca0c84188817882c3017c02e81b702c2006400b8045008e54ec160885a82c3017c02e81b7036a216c0b09646836b06144458045008e05dc0da839b097e0c5c18e44bf830a222c02e804b008a018c27c851508ae21f443b8879095f125423e8902830b12bc447887d0dba012c0248045008e021c25f885b0a46061438a8f1d1ec63e8c39481c5110a21ec83d84c10d8e0cca25fc087095e223c02280470962068ca9d888502a20d4434785fb21b621340b090610e3620dc43544bb8096011402388f88963012c0248607260d12be236917b10f6017c02e81b710fa4414442804b008a216c28e83c1072621e2230c60103d5112e2f0836d872e169211fc36d12d1089691384ef0cfe089446240bba6de12c425784d50d0a02ea0b2d04d02ca058c203860b0bca0f442678415047e0ef42308967138d1016083895302cd0fc62d594aa87d30c441e9c5ad0f6a0e0a1dac00314950e6628585a4871710141de896707810a7614e88c486cb177c30086d70a0e147c9118843107621143e687d720821c8484990a3227649fc37b809b050a1944b10432d84620af47989327233d0c3e2918fb886131eac428931082a728dc1b2832d18e2054c41d830918de144c1878a37000644ca196ca3700062b7c1b2832d10760c246378513017a48a40d88a4918950cb651b836509fe0cb442283090a8631ba1b2c1250a12489c61e432da13228dc0928c2f244e30f40018adf0ed21c8427f8af11896101c826861502a20f4481d822716c2570c1f88c1e82a728dc1878152861328dc1849227258230f2184c50b0249054e0018adf208242641848c1f02a60cb2187ca370006446a184cadf256a461c5dd858518d50bf626b825d2cd212b2005c3d70ade002c1da42af9a9233441aa8c9485330c447bd428786b20d545e641f18a2607c4341830882ff19ec0bf41f1a7ea07c437486eb007221f42de42398d4e0f1a104c6890ad507c638980bc835725b42a5413587ca502478440bd82061a0c28981ab229a06c49bd80bd244e13ec27e8121080e10343f284df003211040f881352c0a25520f8c68703e233cc63d8cd5132a30aa0f8c687024a07c418890470fe21ea43db858707060d7465a41f198ca3114127848d0d4a14ac7d18c51075e317a05ec1030356144c8a68683024a295c5188a4506aa) (ReplayFast.packedGroup 6 0x29541ab907f0dc22a04421841726ae07dc8f18a830b121d1c0e68556846f177c1cb8a42837f177c521836d148606fc52a83572b422a043478165145d06fe2fd95a1150106de1ab822b2bfd048e1918a2f02462a0c389822282471a0c289820914a9023e22785e704f61c3c30493d100d6023c05dc0b503623b1a041c2fd281202ea036d1252482412a022c06d14761c4c5508a61152217cc0418345149e0114303860d153a4dd42d2868b07e1020e54b8aa1090e0d0c543857b141a41249d488310b124dd430f8122808b28ec3898aa114c22a4433983110d0617cc28b81c9149e0114543904910564184a55805b89021692022c5e90d4e0f1c39382d1036e01142d283d104920964a22823700b6042c4bf406d80da145c04185cb0c424542041c5170e5a0d140418a0d0d0228ec3898aa114c20e9c2f695b92462225c0df81cd0b1218cc31a8a9d088a1a2c04b928b224a0aac418861d0c3e4aca041c517074e020a18ec2bd0462587218bd6b90f1a0b72126c37d0499048ea5d8122858f168c19d42738d060c720fcc66f09c614648ce405780ae2f1c5608273178a14740fc84e3058e06c47d743038cde4f9c92f42c7978e2efc5608273178a14740fc86a9250a0b1c4968f7a84e70c5c001827280c7144c031427384e62f3c1818bd10d061a7c18ec51301250c5e181855117a10c0e181850504e62f3c2d286f50006098c1bd81b103b10c0e1398bcf00f31a0ca5e84fb081a01e2139cbc704e62f4430495fb06a22efc18188470e460e0c163c1f906222eba139c1f90d1219bc139884f109a1fc438d929117821444b3f831684e707e42ad8bc302860eec8c3852300ae2b020fcc057179a2b0479481f90e2606c413941f983f22f0c7948bd104c62b042958bcf2276213438d8bc7058e2f045e793b5062f2f241cc926c83f32b047948bd103f22f141318f2917a21a442948bc70df6213438d830324ca2f3a181cbaf136e1692163d2230cee2eba0fccf2917a2098c33f84ef03f223140a183ab05ea311c1dd42c38cfe090446242c1946e29744488a4a857f0afc582836319010afe1ae835715e504d64b6896b021604d214dc32300a256ac129427386f601447cd426782a62974a558a4a84c701444d5825284c3017c1e3425380a2477c5844221827e4712109c003123d081607384ea80230734868801129c107b61aa83d283bf0c441aa935d0b0d07760e68f38834f584c82441658cee177ca444123a6ae169204dc5cd0b8e039c20f406b813627cc102883b208205944fa81230b4a180c03589ef0d1e077486d406b8246169404d89f3040a20ec820816513ea01ac2cf89f103ba0a6a035c16513ea048c2d2860300d6276c04d89f3040a210c86e924303ca278c0ee85528247048c4f79357024627bc03589db013627cc102884323c616242cd89ed2572277a091c06b013627cc102883b208205944fa868f0bf6436c8c68252822f146c081406b813627cc102883b208205944fa811713de1a3c2fd806b21b5045e08b85a5013627cc102884323c607dc9ab95a10b1227b4a708481039a1d1a035c16513ea01ac129411780d6278404d89f3040a20ec84c816513ea192c4ef406b8246045c11a85eb04e601ac052d5a90b4901ae04d89f313be19dc0e689e3040a20ec82088410f3205944fa81dd2bee0a6c32a8691014a27c416c89e908220c2c277806b21a1048e4f1809b13e6081441d904102ca27d409189ef0d1e57dc15e85a482470e844f1809b13e6081441d904102ca27d40ee95f705361a4416681ec822f278c11a8117013627cc102883b208205944fa81a70b4a57dc05282cd0246099c1318261067e524486089e70a3e040a091c16513ea026c4f981a70b4a081441d904103ba0a6c4f889e32bee029411a85eb0c0e167c09141a788760d9c8d24117813627cc102883b213241040b289f5022e27841e289e2822f026c4f9816513ea081441d9041022e169495889e2822f026c4f9816513ea081441d9041230e084a04dc16513ea277c081809b0b4a045c4f3851f13c60774110913b13c2213c3f881a713e2412424389e8834f059404d89f513be040c2d2811713ce147c11089e1034e3c344ed41a782ca27d4081811713ce147c4f1809b0b4a277c11089e1105e077a08bc09b0b4a277c0b289f5022e069c4f08221859607520d3c1a703bf13dc4f841a782ca27d404d85a50c06045c08189e303ba451c42787f113be1a2489290490b1227a495d81a6822f040c0b289f50a3627a40a1904d13de054408b81a782ca27d44f7868f013616944ef89e303ba444c42787f10d4e13dcaf289f1165a449208bc16513ea1a3c04d85a513be2784a49822d03be489204dc10302ca27d404d851f2452279a04dc9e30136276c0b589e113be05944fa8357068a275c25589f0813717d41188221020605944fa82bd13c605ac4f089df04a60c2487f87d70f9a183495483f9048a0b2c13d85390902279c4f2860108fa44ec85181a7109a02c404d815120c2596c45981e503ee16d44f78423212620741ca81170b1248c45964221820605944fa851f0441045e34d867b0a0a0f1c16882cf022d088623789e6842716144f74205a44e27942ef93a113bd07b64f885a913d1024ea5e84fd09f60f1c04981b482cb3f344f181652ab6160a0dbc0450855059676689f3278a)) (q (ReplayFast.packedGroup 6 0x1fe24e966080f71284253802320de0bf2023d6a31f21008e7c885d1008e000c03f9019204a01ec76d8455004501ee0238f05088602544a78f508047008c80e8f05027201fc80c83df027e06b463380e301d200ac76d8e99010e402c1418297041607fc03d8ffc810f00ac17482f91fb60aa41408296808f008c02384b7203a01fc80c83df204a14c478280870b7e3d42043c02300fe4074782813920320f7c8128531008e12dc09f818f00d642ac74c80950b9e021a04ac18f0d564164647408780fe406406e8023203a04e401783df204a14c402384b705ee3b6c03e818929c6402c80682e9006e134a03fc221025a011a026c4692029011e0238de31ea2008c80e9025009a4064298810303020c6476d404d8442011e6f18f51004640740bb81951db602040238f05009a01fc4a784310a0501fe78280f9203a04e404081770ec2043a026cf511e0a03e481181150ec215e2023d0250046407401c80438a62009613c90188047240409f8de3004604bc0ca802512723c12012d3591ea203e476d8081225605dc8128e99129e0132011cde31ea2409407f8f05008e01fca6d8e99004a3b6c0c0802329ae113c22c855880473a6476d80d5129e008c3a1874100861cd47fe947d262e09140ed877080ff378c7a880471d3201fc07f8f05129e03d48128177032a065c0ac8edb009b0354052808f0a3202e2023c1270cb1010e3a780f5026e043a01bcffd040e02547e4400ba9a23a640168469202a4094262846b007e113c07d817d023a1d743ad877f0f7604a480680471ffa002c15c802b006e036c8058043040a18a4813400b889e11a480a9025098a03ec0be811d0eb61eec094900d0eba1ddc3bf94d10332031c80580370c6e409c10783d700160ec41db8fdb071215b41088086806f3a64016802b01b60df41058043057600dc8138771009a4072023c1a3008e409c015820d110502567fe8201041e3f6cb3d9026810f1584a14407b85da3f6a027c3d507b640541c7900c809b0fbc043933f119e087401381c1012a252c97b404181623ca405e804129be41343b680e504f602c4020904d0716537c8e981b11e52050c081836b131a0134a5a8c8f011601bc0da92fd009d01368268407067a553c2a2812b012206cc12140418d3e02c4794804d03ae049405280e504f6040c25b81b12bfa03ac0b280a72476553c6b482e904820be47b7849b094a3d84020807b1f123e0c10086ad07b63e3c2698f910c6624120b2c0b11e5202f40b240eb81623ca405e80eb02cb3f341a440eb8d3e57f41b580b1011203ac91394d10d3e57f40d880e50206553c19782f91e823adc0c08d42809b02c479492270d3e4adc8b1906f09fa020c0498663009a13ec2e985c50e06489c05280bd03621db41e584b918fe582c16284f104e24cbc7e6898c81cb556c072869f014a182438586a306a22f64337922717ce131c423872320aa2ee2072c0e52ab605fc60440e5816202f4aad8c088163000c052ca57022609240528a4506aa02c454880e5140611840f58a710bf62a2c0a18a7d064a54aa072c11301622a4452b80a5148a0d5412481650b4a08c429c8a712cca21342d68a30816305940fb40a5814a10fc0b285a5014a101c26785e51512295c089824915220d748fd86e1151620ec0a190412a5629f2052c24902ca169411d854714ca177c3068a57022605dc53883fb014a02c40ee8a9106ba5994300852b10a221343eb871b27261b8422f8125151211ec2f280e5058d077653880a502ca1694306811302ee295c0d8836f2bf60a3453e852722aa48bc91692ff12e902960b285a5047618340898177049202941b795fb051a46941588a7d024a280c0f292d7108643fc5998585151502960898a5704922a441ae9665109a1c6c0528a0307fa497a052c0a502cb044c0bb8a57036207c4124827b06b20774522833b1522180c1b681250e2a19bc34495d71406114c53880b502ca48ec76e83311f210596124917714620594532436d83ba2914166869b06da4e8c544436d8492295c518867706762a44301811306b2176437091fb291220ec545869120821ca453e9665078629c219dc33b03bb28c41b6822d14ae0924089835911661ea43cc960f14ae09242ec85df15122994030812503ba41b21b6c22d14ae092408983591522180c1cb86f90bbe20ec53283fd02121b8a089c103022611b454841138492040c089922714ca177c092866f0d120db45228a310672295a1b6d3d327ae20341a8960086d311742d241138206044c354888d210d0cee7e68a4483df147c28381ef0c8e4672199c4e30a750ab617884da8557421c0354291a32601aa124c1f1151d08de0bb81bf8a3a44d2047c08f150a290c0918a870c1206fc541871100c2442cae58a7f0b4a01ac2ec960f145d06fe0918a87037e07deaad8550837f295452195bd145d023e0918a870e1e06fc2d2808f14de1a8488641bf82463da454341239486048c5218a8514aa194c0df81f7046e2a0c3378357055a19741658a2e846f12042d283970bb24ed453f41f7837e17a45428a4314021784225860d14aa07ac23085fb14de2a0424581f70b3e104431f829108c907de52183570b6e194c15683dd145d06fe5428005037e29fc33a8a4303ee280492f883b2132295410f8a2e83ef001411b85a5037e29fc33a85df1486) (q (ReplayFast.packedGroup 6 0x545808037160647cc00884a9018900465808b07018a126c56b876d0022067a062c35102a242cc06482c9064e2b9200acaf9160e01ac2f28685018205bc2b28499044e073400a8f8904b22aaa05cc0b90177489c57c40b9960a040c25b830d24e24a4204ac4b7061a040c582866f0d1a0252059cac715f62c8c56d832b163d028eaa38b08813f1a84049405180a20a6c57b409dab5e3e2204dc8d909e50226001804680b717ac13b4047801241bc052805b010e19bc0238a3b0d1214140448a2f09c6025628d809a81131414052805b010e19bc0238a3b0d12022404a806b0bb6026e92c8536812b011c51d8009028628d42fd808700b61a242039127144e215c51440898012050c51a80a5010e016c0238a3b09be14445159291107641048c385db0555021e03d8a3880ff43cc1de818480f748a4004405b801241bc0a985050a2628e4052851100f2016c51740798cfe01c627782db118a232c2d182f480b728a433f804714760024348805b146a1a5c2cf84110e520efc20481c7030a01ac3c984df08e1016e0238a3b0a361a4400485fb230e215c4268a270e36114c40289f88013002451c804d24ca054a026c04d145628b40238a3b014a147c23e855b10a61c8402d8333145d016e0048a3900a7144c03c404f8be6013c02d8344809f45dc0a8815c809b002489b8a388013489c0268a2f145a011c51d86d914560fec2ef805302a6013c0528a330a0e14fc33a857306ca210c422800921ae1c8451385a524fe203403540539456011c51d8a2d0b1e0292027c5df008e28ec30086990cfe479c2d180a509de1b541ca851f0a0e0ab4b4783ab0f961f4c9ee404d945a011c51d80a521ea214442687cd0e36013451581f90bbe141c2b9968f02a62694519404d809a19d43378a33276a054a026c4b7009a17642af8a32809b011c51d8a2d014a18043994047809e011c3888152808f013c052870f1472011c5178053145a146433784e3233a0132029c04f0e1e014c1a7807080a71604035845300a501c62c0806b008e28bc0df80a480a7013c052870f008e28bc1a48236809f47f4304804f14561194035910b0e0e1a842d2910d145a10d405d404f809e3ca40a9404f808e28bc350910d145a02940fc8ecd1471011e9e180a5008e28b4236806b036214843878a391e52054c0278a2b0a0e4a443d38af0809f1824afd91770eda3e32023c047009b489c5154047808e1c3c8e94047a7ca289c8378505209a054420394df06a228e4960883b2132201c023836913f1011eab88a2680870c848be821b04e100fe067860b083d00462a6801080771bd413a40378ce242ba017c6f504c500b61aa9282804b066c6474023805a01c200dc0b311f9006623583710136111a005c21b02e5001e7c8800701a6002c76d80d901aa035c80c8e991fce189425c842d01e5002e0038053008640740118f3b00363c1407b800b09ba10eca688f5102ee40940a4803b0eae1d342bc90230872406429880e08017010c0118f3b00363c140a481b102ee06447a8894f0e91001e021901d008e001c03d9018800f002c76d8047008640740118f3b00363c1407b8131000e006480a902502925724296803b1f22408c3ab875b0ebe03c4128874d0fc21d241838e99006e13a405183130006429c7fe401980163b6c021901d00463cec00d8f0507aa114481240078016008c021901d1e76009480a84c1089e3b6c00d8f05003257240034025889e002c76d8047008640740118f3b00363c1407b83e7204a0524ae4852d0076408c3ad874529ae05c474c40198016011c021901d00363c140118f3b09c2013cae487488017011c021901d204a14c480c808700160f3c1ea804d0195002e021901d008e40942989019010e039c29690231f22008c0a48f3b00363c1407b8131005e00fc044844f08d2405403f83b102520e2480683ed08660064a14800b0e3217947a88755004a00ea03fc0430046052480e8f3b00363c1407b8131005e00fc3e187c10f7a1d343f3875f022213a401d807f1ffa0c4c38c408980363c140118f3b2a424c9c7a8894f02fa1d22043c043203a008c0a48f3b00363c1407b813102ee00ec2fc875680330fb400c403780463cec00d8f0501ee04c4027810e803307ec01b814b0031011e02180230292011a03fc17707ea3e42023c047009e010c80e80231e76006c782813109ce04343f3404f808640740118f3b00363c1407b813107be0f6c1f1804f203240348138f910346047c3ab874d00fe0dfc226407fa5ee23fc2198132808f011c0118f3b00361d2c78240478086008c0a440438086000c00d8f0500463cec04e80439f22536c81280432032008c76d95c901b21154081852f1f22408c0a690ab2b823a6494680ef00fa535c3a084990e6a403404f83d908324df43b8404381563e42012c17700463ceca9086ab08d640941b881872015006e7c88025008e408c7c88043028a008c812852f00fe006c0a48b25035e038cae4401b9f2201fc0438e99204a011c81180231e76128480683d90036536c76d408781d2022203fc0472046409429780430071011e021849d203a011c01c807b8a624092023c49d004605247c884a7201a132c74c84190086144400240439f225a8c03d900d008e40741ed80231e763d4481280c5008e407481280431f21011e03f80471ea1) (ReplayFast.packedGroup 6 0x488c4db8a6a81071c3c0928cbf013e0ed40418af2813f142c52540839902054c3878cbf0cee182437188470e46556c350828707060c2c092817702a617ac52581b1104e3e342a785210a3a32746538143209a00040eb84f3036a243c082855480df4164566406380be12d2025c00f1d9a49940928a5d000606c491380990a123332022c00304e5003e02593d10096018c0258003008a29840378a550a36020c51e82cb000628f452a8a610d0648a42898a532bea075422d804f068a16944288a5104620dcc306800f07f60e9452d408383a2012a022c04b03a201bc02580030d0648a428982232bea0d140418a4f14f601145368063011e4124418882b0fae418441294ab153a021600785a480c71a0c39380628107144c02592290d06000c34482091482147c22d884f0fe24124823812309be44dc041406f8162012e354800b0179010e025953e80173b34005403b8d06027a005c00b0076021406a86a90086002c07581b1007601bc057829881d7021400581b10076144c7d980d58a42147424392291a610216005804300761a0c0d88513244e0724b058b15157a14242bf40438076002c0d88a6100d60c440218f6f1efe0d0c3758085008a29b4b31960b066a0cc473d8f71083a0d647ba85a50b261512021c6a900d606c4243892d150e138c28e8fae8077002c02180eb061603bc06a803b14c1035606a80ef81d6002c07a85f50d52293c64280f30d02527c873812081d7002c02181b101d632141888f7b1efe3dbc29086eb20de3282075c043001603545308311007700ec0a8966281ab010c00581df036201bc04cc51316f240ca037c50904d9010e07a81b100161aa458480a315ee01acade8ad300863dfc04285090c1a11dc58a40438d5203d4035800b15ee17d40378681293e439c02180d480df1aa4077404380162c24ade8ad30d020bac123403b86aa230a005c04300de002c29181b1068a3e32005c00b0616010c29185f50362026401d830f1f5e10a409a93ed08c6254413493ce807701bc00583110086148c01d409980de137c090406f8236002c021852303620264187806f1f5e1ab47db8633003501be0d8830b085204d49f6895108c618eca8c806f12fa078a005c0430a461aa40d88f7b001602be34184870a26598c49694188017179c354945b03620c3c3418121279e03ac2d0800b270e0d1201dca3d00760b2c963884d20c202a6b4a96628133010c291868301320c441668233078e2954352922714b629448c388510fae20949148a528133010c29186890ce602bc37b884f0fe21acc27180a9013102be2fd86030c02169411d80a914b6294c2f3815a8153010c29196b28133121c52a40438022010c41783110d5201ac12280f50362091405480991efe3dec04281190dd60bfc16b840327da05b204cd2ff02d6489c0d88245015e2b1428480991d0e1bac74140a983623dbc38e913725fe02a482c903d158903d61a293f480870ce40218aa90bea01ac1958057046212042378ae7066e2ba2021c3110d5206c419580f50bea0d0c11a8f6f1f1a010c28d814f0282529c82c8ac904ba0baa07ac06b154a08ec2a385e7155a11bc28488ef155d03ce1888003036202f493080ef1ef63dbc04281190dd61ba417f83f32cc64fb449540efa8b603aeb3186830a2642f449540e5868a001a04ec09d1edd03761ab80dc81c30d5c3d7821e81bb0d7456a40d98882140a06ac003036203360d2801b0691032e165867310450326aad80568187030c16940c78c1a086c06384f118c1031e36494cc80535864281840d0051031628d96c08177142c92d87a725a100fe90580e7090600fa05cc715000d01c64fe835713f500de1a48006802b489c505850713fd004601b8ecd160e00448378afb1e52489c5828af9002a2bf40fc8102802b489c57c80371d9a2c1c30495fb02060d44283955b0029004601b80711e520042038c0370c12144c583851115f2177c081806b0a0a2bec0388b050cde4a440fc884315fa1f34afd917f21260d4455580971f9a2b9405c8255158502e61a48f3080e33ca401bc071160e48a40388b070a261a0c01b966300971a9c3938441009500de9138af902062c2457d8037160a0c34292806a80e301c405d40958a1601aa038c037160a19bc36e8b09081e01c4305840702061c54283809515fa050c2f88b0322d601ac0d88e8701322aac229845d04a501c601b8b0516122bec2c78102806f2c249328b0700e22bec30080c70a22040c57c85dd019202e457e8699006e031442183950fae52749ee9409254902e605c90f4818f4994583807115f62c249138af90192031c25a40c98c02137c081847d03dd031e4708395020603161fd85df08fa141c210803680e301c457c851122ee112447d93b502a2089c1ce8b01019a1764572873d15ad01c633f840f018a01c457e40c59612040c28d8691018a2c0c01b883b20821bdc3018417158503165848103230e02e6426871b006f488c33b8ad6802b3f342fb40119d9a2c14583866f0c12489c837904d15f2040c28281512522177c41d909900222bf42f895fb06a21db400a843f15c90056403921315563cc4561401181722c1434684b702060c3428c851b15f62c248378407209a18549149227036214145838af90cde4a442ef8843108220ec2ae91e30fe242642c486b322de)))) (q (q (ReplayFast.packedGroup 6 0x13d206ad22320d6003a05dc0d524760d02025c045000d00660258c1518ea02ec64a80ef15ce322c00c80052a56213438d80ea803303bc57380bb192a148c63a801901d25ac446d883d190e26f464840e998ea03bc0258c150176325400c884d10aa1c6c39186e1070632341858311192213bc07440f18a3e0fda05dc04b1e523244078800501de2b9c645851d017503c60258f290c12322c64895fb18ea0d4451f850b25a2211c3919055182903be0018a3e817702ec51f40ed8daa007436740eb936e28fa074c67d0b464a02073c22b0bc2093439840e3839e08ac9fb873106fa466206cc50b1f69035611d926a813f017c0d240098012027a00ac009002902e600480b8806f002401b40d380120d2a063c00904d5004e0048012818b002449940c380121db205ec009068d02ce00488be8163002445d40af80121c52054c009165502660048b2081270024568408d80122a7a045c009168d02260048a0a810f002452640858012297a041c009153501f60048a7880f700245a5407780122a8a03ac00915e901960048b4280bf00241a6405980122b82029c00916c501360048b1280970024649404980122aea01cc009173d009e0048b3c8047002454a401d8d8208540048349003900860048348803b1b04024831f0046188c3178039003a0bc4175821508160f4401380210096433c0d4924b07725af200ec03900461b0400e805f0a0100763178623003a103401d83d1036608f404692eb05e20bac0d040398072008c02486cb262e0694081404b82c205e4121403980461b040bb931705d600e4311862f02ee00ec28082e500be012c2058492809705dc98b954e80730bc40bd40238d760124011803903621b0438886c91a66085428082e322ca00bc7c0403985c21022011c04b0d961b0438880490d92085418f86bb02ee000c843804d0072152404791b726d6034c07480e300a61384272802305d20b84987921702bd008e699919f0b4a079c7f0900120123a4476a820d00fa008a029cf03202e3a547a78ed701f205549958f3304ae0ba417680c701861692026c00300921c4436086c91a66085428082eb05c645942d281e71f01012e36586c10e2201243648d33042a012c0bb8003210e044c0d2808f02ee044c0c881930792467c06285a503ce401a025c6cb0d821c4402482150d7611040b381b101163e340d2833d0b6632ea024c04b009203c407380ed063e18b431086390d761b0410a850105d6019416880c3054e15242d2800309e6029a025c6cb0d821aec03a83ed0a9212ca022c009069d00ee311862f0371006e52a8a61014a294c52d830114a100661ab82af15cd003e91389fe8017006415240098016000c01d9265003601140258357009a0c8c37a800b2452014c091857b0a36002437d830909c621343eb8a7720c220940db8a991412099c04240098076499400d804500960d5c02692290a361a4437d88530e42002400784c914ed013e19183448077006c022804d0646014c091804f09c600ea027c04500a6006c191812324ca01349148a77009e16e201dd265003601140258357009a0c8c37a86dd024615ec28d86fb10a6215439087230a6e14ec1c183850a1e082c06f87e324ca48a402c803b14ed0166932804b00360c8c02680450dea11fc027807710ea21cc18a80588097012c044800a8037006c0e8800a8037006c93292290076292a026c0b10015011600d8ecd24524994550803b801e013200dc00300174994913800b245206c405e801b0d06144c766803b01260264333850904721a941278cc5000a0e4c665403b8016012c03d401b817a002c008804b24521484613400b8016144ca5e84fd09f610340da86830471002e054800b245202bc00d851d0a42310c0078d2c803702bc0d8801b24521b747cb803b010e003c53b86830a26024c9fa92612cc61a1c380815106622a8430082c0807744dc01d800f036202a405793f500363e5c00592610dd61c3c0d58fb306621424041403b836202a49fa801b1f2e002c91482130dd606ac7d9819d06621424022803b06f613ec24086a5206e001461a8393187502be34d82728153499405e4083992201de2dc8d2280871b1465d400b9d9a4fd489b8103001601ac021850915b2003c34182151621010e0d8801b0da60762005d2650086040c5a4800b15c5010e1a2922900862b6c0079265163d010e081807700d606c400d86010a3e451c177884d10aa0acc83087230706084c48c86eb06f63ecc240804280ef2b54007926515e5010e081806b0a12006c56c82cb0151006e9fa926506a248a404180af005e01dc0d8923b0166006c27d86eb0bfd006e0418351015e00bc93280bd016648a403b923b0362058c00d82330dd217fa00dd2290d8a1a0c27c840124523b0c0c18f1d008604bc5c9801a816748a403b923b036202bc081806b016640cc20084f9090e1a0c21e86a5206e25642848ad9001e2c42057d03526e2172c48e4083a4ca556c0b5808301aa02bc00840d5a4ca020c05780d501b10376206840b04c103660258c3280a303640d9402f805e014206ac363182502be06e8ae306aa308a041c00f00960afc0418b48813f1c5434f95fc81070d741aa8cc0805b42940418153024a027c41d909905961c3c304955b232602bca558acf005a1692057cb05266a27145ef409f8cee) (ReplayFast.packedGroup 6 0x19f42d180ec802b00cc0348041276a13bc291807f000a1a443c9850b0029021e34d80ae80d301a4042c69b003a020a034c01d00d2020e02280b880d300cc00e8ba100d2137c2778b970a3a01fc9138b8680ff177c283898680d3007433f80ed0b12168c16a86e110fe21141ca8769095a12cc28285110216051c50681b1008a2e1c34a81750c6610647c3405f97222e2c0a18b9a8083008c0198ba106ba01040d8804501720b0c7c0404180462e840198b912a56213438d86e105aa157c5c09629014900ce0198023157900ce37a81030066489c5564033957a177c3ba883b208200cc0208ab10d22146cafb9187154a105c55b40418bbe1dd442187d700821a3c55b90f10e522abc1d5851f0c024f72020caa70cee177c3ba883b20821344afb8aaf154a41340a180d302a22adc4758aa880672af42ef87751076410405c8ab90d1257dc55280d300bd008e236801d803a008c0198f292ab61a84007850b2bfa0d440208b6f01d62d52020c00f0a164b4441d884721321c8c82a8b572c1a2d32019d55b003a008c007850b15522a941a98657154d008e0229068803b00743508023059a0daca568b51020606c45c580bb25a9008e00e805f001e01045a8810303622dac5c885692222211c7c68527171658a40568b8100d224ea00ec10303620dd400d8b6b00be0f3200dc04520b1000e00180308003023c011800f14c2000428d80a48003006c2d28001001e008c530869110da2134830864b008d006e0078023096e02940198481046201fc29c8a5d00361a5c00e40238046029203fc085090208c4528853903f2294a039c5eb0c5a027a033c085001f003c033807d00ee02940108609232601cc03540518bd601440b7406780ee003c018808d000201fc044858100d6019c023407f80fe08c429c407f8b4a003c018808d000256f40234077806201c202ac60301de215c41d86470dc5003e052803100e2556c2d286a1003a003c0388001008e0c440f6805500d501c601080b8801f00041a9800f008e008432b8007021200b202ac3770c1257ec047802388da01ac0108236801f00cc0078609004500ce02f8032801f017c0078033817200c634d801c801f0394380955b001d008e000805f232601ac0d883cc801f00742d2800106a6003c0468089056a4edc023400f8b4a00041a9800f0bc2008a007c5a500020d4c0078023a8c6011a007c5df001d007600080370e22029400e80310b4a011c2d8881f2222211c019808500ee022439280e10046020c33e84f4806719dc06a4031806e007405287110d52000420b8031008e0b2c33b8033006a073402a8079141a281c03881c480f341ac42188411076187c3cc909901ce4fda02ac0470cee02944fe8a6114b608ac2f0848f0bf61a3c3cd806b278e0d4410c8980806719dc00082cb132215d442188411076478c30f8799213200cc02a886f13fa296452d822b0d6a104c0e780b70b1a0c5a02ac00100aa283416a8a0700e247ea019c83b213221043cc88430c3e141c007803300ab087c0718a96806721bc3ec8a588063105c04280770112020c0708046803b00dc388803100ee011c010801d1746168c8f3867d00020b2c2f580a500aa00cc1188539010d00ce00085a5221200cc0ea401d806e00040188021008e1c4403b801d00ab00f420885a5282e020a01ec60d057a08c4798873908ea518200ec031000200dc05280850e2201dc010804705960d5c2f590d1007a57c400e85a5011e146c0ea403d810a000403b8357014a01ac0d889b91f020accb36837a803b007484390f30d7e10bc12582f3118d00c60108031006e1c4400080550c66186c36386350bd60294023803d0b4a08c479895f104e206c48688533084a1ce202ac0310bd600dc3888001008e00f42d2860d014100f62d89463244e299a018c5eb048a00dc38886a90002153433e80350b4607340238021059619dc03c856d0822105c0f285a5045a16c4b2f839f28c616b43d4830b0b5e1e2c3cc928105120a3c81582dd00620acc69580d7007a02ac09b831b1f1e24fc2ca859705f220442e0805480f300dc01080470b46479c2f58711000201e4305807f014308c41bc82df1e6101fe02380370e2200042d285b128c616b42ef884d0142444c9da8a6880f3029403c8a6100fe021c2d294630bbe02869138a6c810f0de446e8f3080ff0d441a9807e80f301e41a8836100ff16941bc8f31086e070a03cc67705963c9407a868f0a3e29d2019c51f0a3601f495d808e8003029403c8a4f014203ec000803300d6147427180872522141c938403380fe01e42c08a4e800301e4527807f011e160403c8a4f00fe556c2d28a3d0192021c035813d13f6101c0198079149e01fc000869f097a140a064c0870cee289a03fc079149e01fc050cf29149501fe5208079149e021c9138a3f01920284304829080f3021c03c8a4b00fe2904913858f147d01fe03c8a4b010e00cc9138a3f252220ec82080f70a46146c035808f0e4e01fa07bc07914961a2437b91870c060eec2d29143011e03dc07dd227003103de03c8a4b010e19bc948841b108101e691380f700f2023a07bc0f71076410428d81e9230e180c1dd84170b4903de0439227147e141c9108677008d03d62d6884d2622465c83340f3a0d6054a077c22d06c2180c37c40eb86be195c0a940e98d0a)) (q (ReplayFast.packedGroup 6 0x1a6c56a86770cfe004425a80ed0082167c00a83bb20fe02341a8966b005d0136016803d15d613bc34d8088808b00b414a8af6807b00d441d9041020600b4008851b0d2257dc8c38057082e0eea01ac00d020600b4370893d15de4ed400c402d864600dc01e8351008a00441ab8059295a0d4c0168035002a0c8c010832d157d00f6022806b001a040c2858011036200b401a80150646013437a8055015e008455f8f81007a0bcc204404d808a01ac00681030a16004401a8015009a00740278059805a2b8a027c539044e101c191904d0a9e01440a8866d23c101360268011036200b40358323001a00845718ad91f02177cb1483751076080c55f404d801a01ac081850b03620c8c01085111f1501163508086805b00b40088035002a040c026848100890136008802d006a013400a402d801a00441918021000e01ac0168103136e210441d87f1213252ac56480490b321c44569402d801a01ac0169111108e26dc081402d8d4e0044a55802d02a24b2c1a883572bfa0a6a016c00d00220c8c0108035002a4134016802f15a64cb407a402d800e2a348bb8f2906a20fa4016404d8d420dd415e804c808b17ac006867704621174237840b081a00740228b150bbe488c283884310821f343cc9093012e0c740e68f3900c62d22022c3570a3e03d201ac035002200341ab8461003a011492f883b213257e4403404582060034323864d0cee585c41d9227127a2b6201ac04500220034122832301ca2b8c0578079039e073401a8b3e808b00340088045000e1c4403f88470e4620ec84c822b0d4257f4aad83511166422c55f4049957e2b3c8248ac8808b0914027403382a60016002801101061824006801520d620ec84c90ed15e655ec9fb4005800a0044188800d002a41ac42087f10cee040c2398b2900660044006801520d6210c30f92ef167252ec022806e80670044188800d002a41ac41d909910821fc433b83bb27ee52ac10f8351159a2d14306810308e657ec59440178ac21a140e684cd05920b62002c00d0022005483588410fe21a2c892858906220c0c6068843002e040c2718b270182487c2b08395000a0734283842700d5009e7e680ae802f0034008801520d6211c391804b20aa0d44004400d80be017404586890132003486d8017006601d200bc08f00be026402e808b0d12003411981030ab600740a1806520de01643538453002e0124013849b0bde162c26a880307561f7c2b8400d80b20174045800d01262154391805f00220d6c82a400d801a01d442787f100ba022c02f836700b20204123801111920de2040c00d003601d2026c2310099003602f800d00b20174045868901322244008404d88ba18348cf85390bd6091c31f93270d3a0374997961c801b028400e805f0db201740458689109e027c04e858900b2032c07e82cb02a221443eb884d0132023c35384b7016602c48bb804d0206147c85193dd01020eac1c69515092e0194006858b0ade08bc01381bd039a1582050c05d0116213c04e858900b21e6404792bb00ca162c0138561039a3ce4008409f80b2017c04e85890a8201949ab809300ba58b4045409d909e1fc402e808b00be01643bc80108133023c02f86030c0217ec049801d22860192047c08f109e1fc4054805d0116016400890490205023e02f805d01161a2404780750132461c37b80650c061614049408f8132017c02e808b0d12023a04cc0a9022e017a047c0330df5017604c805d082e019202ec05f0d36102416882cf011e0c8c010805901320044070801500ba117204cc08f0126017c02c82cb07520754348868f015201940a1801d0a3e489c14e408f852a01d2046c69b03ca207426c858905e90216337867702a501fe96b80f280830b2433187512b221ad201cc03900822dda03dc00f018901a6067859c80c33e0475b81891f19010e021884a80bf017c03d4015802a012202fcfcd244e01ac02f84df278a06c400880c7009a01d4081860900c211ec31686390a7a1fe483080211f1612741948ef11cfa40f40b480492ae64ab4049406180be06c4063804d020600847c58f87093211f4ad895ad0039017e0d88103019a040c9e287110362022c304863300423e2404e84e3015257ec17481ba80670d5c008401d803a017c1d1803280bf2c7c0198103013200449138b0b0a0e034c563827f1f9a2c8a00ec033002200747918b1f01322c5c0308102803b00440198b23003a0d6c0698ac68067004404c810300be2c5c0198b1f00c32b6c82481a710562c6c38d921920962c2a019c03316462ba404c8069158e0d4c0308b1b0bb2518c56d406980660ecc591405f80662c8c574805f06a20d4c30b8ac680bf2ba456d80990b5a1ed41129055163d00ce04c8ae902060d5c9138b0b0bbe1dd41cb883b158e410484c8adb222632bc58e8689082e2c7a00ec10301322c5c24f8691244e1bec585884d0bbe119a00ac03300d20d7400e805f07060054041405f806601a41ae87b50f661c6c82090672cca444ca95852300bd0056354803300d20d7400a82d50dc247ec421883b108e478c820876b0e4602dcb32952b070a017c291956100fe04ec04284e90fde1f9c3bf8755056e035c0c58dc1031902161f183db10fd01fe37088450e4201fc29d80df056e1e543e4848507c20f6443f4015810a022426f80148113) (q (ReplayFast.packedGroup 5 0x17fa001d0ed0003000c0d8800300120084000800500c2009413240018042000c004800500020cbc21d954e8003002c010800300122634002800d2a9e003c00085c70b9a0a8404d400f817e3d9c73e80db03b60b9c10b8f591ec207f40078f2925fe0dd4922400f86f609ec15b81f50e2d000600480010042000c0088005001a553c05f96bb020e002c1e584f90a0a2634007837b05460c1434d80af1f21003e1a8816f0bae17940f08375121e085c009802300a500360058009000600040108011079613e44c6802524560244006801502de179417d81e1048245a4007849b00e5005617c966706f50036010800d0011002e00480030002008400883cb09f255640058105036600542f5816f0525005600180092ab206cc0109614801700240018001004200441e584f92ab22634002954f017e09bc798800b06f64cbc35080508023000c00481012d765024010954f0009003e0108003042e00e2006c03b1f21002e2f5843b001634d2004c021001a00240068f8c8013000400180051a521d94a04843b014d0006018800f0002019c03b93c3014a00241a880112ab601ea008c5050a0e456c528400d8362000e010846d000602e2002c00d005e005c002801102a6040c00c8ae300d603c4229801c802301ac00c8017000a08d40178011001a040c05789b70426211c391801506a20e0c82a80a30a720a2a00ac00d002201ac0d88103005e006405780d90426005c1668005046a096c1a0925709f214d400e932d0176147c76380a305060e1a002c011005e0014019801702a6003400a807f1086187c2c286a5159e52ec0748b3a800b0034008802f002a01fc421861f002e006400d80050b0a1a940168ad3297603a459f402d80220034017807f1076410442087f1105e1de42c4802d25760124081402d803a156c081401b80220034017801500fe20ec820801915c61a24afb8abf0036005a00cc7ff06d6005e016803515ee556c0168ad5002200bc006808500ae006400a8229000a0ad42d381cf15de166c00b4019a44e040c00b8589005a015c56a8011005e2bcc188800d010a006405e85df252201b414f88431082194432a868d0d16137c3e6879905b22bac1dd81cd27c6007430290930cf2025c113802100b5005e016810300ae00d457b8ad5002200bc5798311001a021401b88431082211c3eb87990fe21c8c8248aeb002e2bbc29f8c0d0776594cadf86050756489c00c867903a609f41428380806f00b40178af3001a1b849688aef243e02f201ac02f0dea01c2017c02f1e4600bc3888036805f00340818095001a00b414a8045009a2bbc2ec803d15d613bc01a884321fe) (ReplayFast.packedGroup 3 0x3052a0002001c005015e182400140058002012c7e680af00120d9c00585a51f9a011c2298351228a001400380b514f629dc03e8a53262a4152003c0070016011c229800906ce451400281b103e6003497f82e900d100361668235067e17ac1b380050646003421d84a301a200fcb0e801f0c864cbc119880112d10036758824528063a9c76480f904d2097c73783eb00560eb49948156800f00241988027000d002e229800906ce3f348a28005036202bc00380c303e608fc4b48fb904d20be402181cb0dde00a2004d145059a034c11a8fcd0a7202ec00281b1015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34790 : (runProg 6 (evenMask 217) (s34790,get4 s34790 0) p34790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h16 h30 h64 h78 h90 h91 h96 h106 h109 h111 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s34790 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7735 u30 30),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z4759 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5284,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2820 53),Z6394,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4028 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z4871 u78 78),Z1135,Z1135⟩,⟨(R Z2051 u56 56),(R Z5518 u96 96),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2977 121),(R Z6787 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4250,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1389 91),(R Z4985 u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z5652 u96 96),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3244,(R Z7128 u30 30),Z3244,Z3244⟩⟩,⟨⟨Z720,Z4536,Z720,Z720⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z5131 u112 112),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2659,(R Z5990 u30 30),Z2659,Z2659⟩,⟨Z3527,(R (R Z7444 u16 16) u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7764 u30 30),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4781 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,(R Z5338 u90 90),Z1945,Z1945⟩,⟨(R u120 Z2893 120),(R Z6494 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z253,Z4074,Z253,Z253⟩,⟨Z1169,(R Z4902 u78 78),Z1169,Z1169⟩,⟨(R u106 Z2177 106),Z5541,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6865,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4306 u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5010,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2410,Z5699,Z2410,Z2410⟩,⟨Z3337,(R Z7205 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z752,(R Z4650 u112 112),Z752,Z752⟩,⟨(R u106 Z1746 106),(R Z5177 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2699 120),Z6074,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3585,(R Z7470 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4815 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R Z5362 u90 90),Z1970,Z1970⟩,⟨(R u120 Z2909 120),Z6602,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z315,Z4116,Z315,Z315⟩,⟨(R u120 Z1218 120),Z4923,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2198,Z5585,Z2198,Z2198⟩,⟨Z3091,(R Z6942 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1499 u125 125),Z5048,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5797 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R (R Z7297 u16 16) u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4690,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5223,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z6194 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3642,(R Z7511 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3982 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z4837 u78 78) u96 96),Z1114,Z1114⟩,⟨Z2003,(R (R Z5400 u90 90) u112 112),Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R Z6686 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4182,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1368 91),(R Z4950 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2247,(R Z5619 u96 96),Z2247,Z2247⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7021 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),Z4480,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1568,(R Z5085 u90 90),Z1568,Z1568⟩,⟨Z2605,(R Z5852 u112 112),Z2605,Z2605⟩,⟨Z3441,(R (R Z7413 u16 16) u30 30),Z3441,Z3441⟩⟩,⟨⟨(R Z915 u90 90),(R Z4737 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1837 4),(R Z5245 u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),(R Z6314 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3696,(R Z7643 u30 30),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7739 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4765 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z5296 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6418,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4040 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z4883 u78 78) u112 112),Z1151,Z1151⟩,⟨(R Z2055 u56 56),Z5523,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3000 57),(R Z6796 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4264 u90 90) u96 96),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u91 Z1393 91),(R Z4990 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2363,Z5661,Z2363,Z2363⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7172 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z725,Z4551,Z725,Z725⟩,⟨Z1659,Z5139,Z1659,Z1659⟩,⟨Z2666,Z6006,Z2666,Z2666⟩,⟨Z3536,(R (R Z7448 u16 16) u30 30),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7775 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,(R (R Z5343 u90 90) u96 96),Z1951,Z1951⟩,⟨(R u120 Z2897 120),(R Z6534 u30 30),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4088,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,Z4907,Z1177,Z1177⟩,⟨(R u106 Z2181 106),Z5557,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3052,(R Z6902 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z532,(R Z4372 u96 96),Z532,Z532⟩,⟨(R Z1471 u30 30),Z5024,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2420,Z5719,Z2420,Z2420⟩,⟨Z3352,(R Z7238 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R Z756 u111 111),(R Z4664 u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1761,Z5182,Z1761,Z1761⟩,⟨(R u120 Z2709 120),(R Z6098 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3593,(R (R Z7476 u16 16) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z4821 u78 78),Z1088,Z1088⟩,⟨Z1974,(R Z5368 u90 90),Z1974,Z1974⟩,⟨(R u57 Z2916 57),Z6622,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z328,(R Z4126 u90 90),Z328,Z328⟩,⟨Z1235,Z4928,Z1235,Z1235⟩,⟨Z2212,(R (R Z5591 u96 96) u112 112),Z2212,Z2212⟩,⟨Z3096,(R Z6958 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z587 68),(R Z4428 u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5055,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5806,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R (R Z7304 u16 16) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5229,Z1815,Z1815⟩,⟨(R u117 Z2742 117),Z6214,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3651,(R (R Z7530 u30 30) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3994 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R Z4844 u78 78),Z1119,Z1119⟩,⟨Z2010,(R Z5407 u90 90),Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R (R Z6706 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4190 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1373 91),Z4968,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2266 u42 42),(R Z5624 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3197,(R Z7043 u30 30),Z3197,Z3197⟩⟩,⟨⟨Z657,Z4494,Z657,Z657⟩,⟨(R u91 Z1591 91),Z5106,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2610,Z5867,Z2610,Z2610⟩,⟨Z3456,(R Z7425 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z940,(R Z4742 u78 78),Z940,Z940⟩,⟨(R u68 Z1853 68),Z5255,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6330 u16 16),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3726,(R Z7659 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7750 u30 30),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4770 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1925,Z5312,Z1925,Z1925⟩,⟨(R u117 Z2844 117),Z6442,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4050,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z4888 u78 78) u112 112),Z1156,Z1156⟩,⟨(R u120 Z2068 120),Z5529,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3011 57),(R Z6839 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4278 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1407,Z4999,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2379 106) 109),Z5675,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R u120 Z3295 120),(R Z7191 u16 16),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z733,Z4598,Z733,Z733⟩,⟨(R u65 Z1698 65),(R Z5158 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,(R Z6026 u64 64),Z2674,Z2674⟩,⟨Z3547,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R (R Z5350 u90 90) u96 96),Z1959,Z1959⟩,⟨(R u120 Z2901 120),(R Z6550 u30 30),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z281,Z4098,Z281,Z281⟩,⟨Z1181,Z4912,Z1181,Z1181⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5569 u112 112),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3074 u64 64),(R Z6931 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4386,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R Z5037 u112 112),Z1476,Z1476⟩,⟨Z2459,Z5724,Z2459,Z2459⟩,⟨Z3359,(R Z7251 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4671 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1787,(R (R Z5195 u90 90) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z6142,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,(R (R Z7482 u16 16) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),(R (R Z4826 u78 78) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1982,(R (R Z5383 u90 90) u112 112),Z1982,Z1982⟩,⟨(R u57 Z2920 57),(R Z6642 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z333,Z4146,Z333,Z333⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4935,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,(R Z5597 u96 96),Z2224,Z2224⟩,⟨Z3100,(R Z6981 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z599,(R Z4450 u96 96),Z599,Z599⟩,⟨Z1553,(R Z5066 u112 112),Z1553,Z1553⟩,⟨Z2579,Z5816,Z2579,Z2579⟩,⟨Z3417,(R (R Z7361 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z885,Z4724,Z885,Z885⟩,⟨(R u4 Z1822 4),Z5234,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z6234 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3679,(R Z7577 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4000 u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z4852 u78 78) u112 112),Z1124,Z1124⟩,⟨(R Z2025 u111 111),(R Z5416 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2948 57),(R Z6733 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4210,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),Z4974,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2272 106),(R (R Z5636 u96 96) u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3207 u125 125),(R (R Z7072 u16 16) u30 30),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4511,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1595,Z5113,Z1595,Z1595⟩,⟨Z2634,Z5958,Z2634,Z2634⟩,⟨Z3491,(R Z7435 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z952 91),(R Z4748 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),(R Z5261 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2786 117),(R (R Z6346 u16 16) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3732,(R Z7681 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R (R Z7758 u30 30) u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4775 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z5331 u90 90),Z1937,Z1937⟩,⟨(R u117 Z2848 117),Z6462,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z248,(R Z4060 u90 90),Z248,Z248⟩,⟨Z1161,(R Z4895 u78 78),Z1161,Z1161⟩,⟨(R u106 Z2173 106),(R Z5535 u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R (R Z6847 u30 30) u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨(R Z1418 u27 27),(R Z5005 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2406,(R Z5687 u112 112),Z2406,Z2406⟩,⟨Z3327,(R Z7197 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z739,Z4614,Z739,Z739⟩,⟨(R Z1734 u42 42),(R Z5172 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2692 u56 56),(R Z6042 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3566,(R Z7459 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4797 u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R (R Z5356 u90 90) u112 112),Z1965,Z1965⟩,⟨(R u120 Z2905 120),Z6570,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z303,Z4112,Z303,Z303⟩,⟨(R Z1207 u56 56),Z4918,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2190,Z5578,Z2190,Z2190⟩,⟨Z3084,(R Z6937 u16 16),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,Z5042,Z1487,Z1487⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5737 u112 112),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3376,(R Z7255 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z811,Z4682,Z811,Z811⟩,⟨Z1792,(R (R Z5201 u90 90) u112 112),Z1792,Z1792⟩,⟨(R u53 Z2729 53),(R Z6174 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3619,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3967,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1107,(R (R Z4832 u78 78) u96 96),Z1107,Z1107⟩,⟨Z1995,(R Z5388 u90 90),Z1995,Z1995⟩,⟨(R u57 Z2927 57),Z6666,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4168,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1310 u30 30),(R Z4940 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z5605 u96 96),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6998 u30 30) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,(R Z4466 u96 96),Z637,Z637⟩,⟨Z1561,(R (R Z5075 u90 90) u96 96),Z1561,Z1561⟩,⟨Z2585,(R Z5845 u112 112),Z2585,Z2585⟩,⟨Z3425,(R (R Z7401 u16 16) u30 30),Z3425,Z3425⟩⟩,⟨⟨Z903,Z4732,Z903,Z903⟩,⟨(R u4 Z1831 4),(R (R Z5240 u96 96) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z6298 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3686,(R (R Z7594 u30 30) u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z4857 u78 78),Z1128,Z1128⟩,⟨(R Z2029 u111 111),(R Z5512 u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6764 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4230,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),(R Z4979 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2330 109),(R Z5645 u96 96),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3233 u64 64),(R (R Z7079 u16 16) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z716,(R Z4526 u112 112),Z716,Z716⟩,⟨Z1599,(R Z5121 u96 96),Z1599,Z1599⟩,⟨Z2647,Z5974,Z2647,Z2647⟩,⟨Z3500,(R Z7440 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z966,(R (R Z4752 u78 78) u90 90),Z966,Z966⟩,⟨Z1871,Z5267,Z1871,Z1871⟩,⟨Z2806,Z6366,Z2806,Z2806⟩,⟨Z3759,(R Z7688 u30 30),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7736 u30 30),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z4761 u78 78) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R Z5292 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z6398 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4030 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z4873 u78 78),Z1137,Z1137⟩,⟨Z2052,(R Z5519 u96 96),Z2052,Z2052⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6789 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4252,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),(R Z4986 u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z5654,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3246,(R Z7132 u30 30),Z3246,Z3246⟩⟩,⟨⟨Z722,Z4542,Z722,Z722⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5132,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2660,Z5994,Z2660,Z2660⟩,⟨Z3530,(R (R Z7445 u16 16) u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R (R Z7765 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4782 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,(R Z5339 u90 90),Z1947,Z1947⟩,⟨(R u120 Z2894 120),Z6502,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z254,Z4078,Z254,Z254⟩,⟨Z1172,(R Z4903 u78 78),Z1172,Z1172⟩,⟨(R u106 Z2178 106),(R Z5552 u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),Z6879,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4310 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨Z2411,Z5706,Z2411,Z2411⟩,⟨Z3339,(R Z7217 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R Z753 u111 111),(R Z4654 u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u106 Z1749 106),Z5178,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2703 120),Z6078,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3586,(R (R Z7471 u16 16) u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,(R Z4817 u78 78),Z1070,Z1070⟩,⟨Z1971,(R Z5364 u90 90),Z1971,Z1971⟩,⟨(R u120 Z2910 120),Z6606,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z316,Z4118,Z316,Z316⟩,⟨(R u120 Z1221 120),(R Z4924 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2200,Z5586,Z2200,Z2200⟩,⟨Z3092,(R (R Z6943 u16 16) u111 111),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z581 68),Z4418,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,Z5049,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5799 u112 112),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,(R Z7298 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4691,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z5224,Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3644,(R Z7522 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3984 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z4840 u78 78),Z1116,Z1116⟩,⟨Z2004,(R (R Z5401 u90 90) u112 112),Z2004,Z2004⟩,⟨(R u121 Z2934 121),Z6694,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4183,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1369 91),(R Z4951 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2248,(R Z5620 u96 96),Z2248,Z2248⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7030 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4486 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1569,(R Z5086 u90 90),Z1569,Z1569⟩,⟨Z2607,Z5856,Z2607,Z2607⟩,⟨Z3445,(R (R Z7420 u16 16) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4738 u78 78) u96 96),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1838 4),(R Z5246 u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R Z6318 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3706,(R Z7647 u30 30),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R (R Z7740 u30 30) u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4766 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5297 u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6422,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4044 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R (R Z4884 u78 78) u112 112),Z1153,Z1153⟩,⟨(R u120 Z2059 120),(R Z5525 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3001 57),Z6801,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,(R Z4266 u90 90),Z440,Z440⟩,⟨Z1394,Z4991,Z1394,Z1394⟩,⟨Z2364,Z5662,Z2364,Z2364⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7173 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z729 u16 16),Z4552,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u1 Z1663 1),(R Z5141 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6010,Z2668,Z2668⟩,⟨Z3538,(R (R Z7449 u16 16) u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7796 u64 64),Z35⟩,⟨(R u53 Z1032 53),(R (R Z4787 u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1952,Z1952⟩,⟨(R u120 Z2898 120),(R Z6538 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z277,(R Z4094 u112 112),Z277,Z277⟩,⟨Z1178,(R Z4908 u96 96),Z1178,Z1178⟩,⟨(R u106 Z2182 106),Z5558,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3061,(R Z6907 u30 30),Z3061,Z3061⟩⟩,⟨⟨(R u91 Z535 91),Z4374,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1472 u30 30),Z5027,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2421,Z5720,Z2421,Z2421⟩,⟨Z3353,(R Z7248 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R Z757 u111 111),(R Z4666 u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1765,Z5191,Z1765,Z1765⟩,⟨(R u120 Z2710 120),(R Z6110 u16 16),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3594,(R (R Z7478 u16 16) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4823 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,(R Z5370 u90 90),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R Z6626 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,⟨(R u57 Z1242 57),(R Z4930 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R Z5593 u96 96),Z2213,Z2213⟩,⟨Z3097,(R Z6961 u30 30),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z589 68),(R Z4436 u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5056,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5809,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,(R (R Z7306 u16 16) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z859,Z4706,Z859,Z859⟩,⟨Z1816,Z5230,Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z6222 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,(R Z7538 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3996 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,(R Z4846 u78 78),Z1120,Z1120⟩,⟨Z2013,(R Z5409 u90 90),Z2013,Z2013⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6710 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z372 68),Z4198,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1374 91),Z4970,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2268 u42 42),(R (R Z5632 u96 96) u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3200,Z7044,Z3200,Z3200⟩⟩,⟨⟨Z659,Z4502,Z659,Z659⟩,⟨(R u91 Z1592 91),(R Z5108 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2611,Z5868,Z2611,Z2611⟩,⟨Z3460,(R (R Z7431 u16 16) u111 111),Z3460,Z3460⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4744 u78 78) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),Z5256,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6334 u16 16),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3727,(R Z7666 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R (R Z7751 u30 30) u111 111),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z4771 u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1929,(R (R Z5327 u90 90) u96 96),Z1929,Z1929⟩,⟨(R u117 Z2845 117),(R Z6446 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4054,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,(R Z4889 u78 78),Z1157,Z1157⟩,⟨(R u120 Z2072 120),Z5530,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3013 57),(R Z6842 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4286 u90 90) u112 112),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1409,Z5000,Z1409,Z1409⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5677,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R u120 Z3301 120),(R (R Z7192 u16 16) u30 30),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z734,Z4602,Z734,Z734⟩,⟨(R Z1706 u105 105),Z5159,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2675,Z6030,Z2675,Z2675⟩,⟨Z3550,(R Z7453 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3863,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4793 u78 78) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R (R Z5351 u90 90) u96 96),Z1961,Z1961⟩,⟨(R u120 Z2902 120),(R Z6562 u30 30),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,⟨Z1182,(R Z4914 u112 112),Z1182,Z1182⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5570 u112 112),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3075 u64 64),(R Z6934 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R Z5039 u112 112),Z1479,Z1479⟩,⟨Z2465,(R Z5733 u112 112),Z2465,Z2465⟩,⟨Z3372,(R Z7252 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4672 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1788,(R Z5196 u90 90),Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z6146,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3614,(R (R Z7483 u16 16) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1102 u30 30),(R (R Z4827 u78 78) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1984,(R Z5384 u90 90),Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z6646,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,Z4154,Z334,Z334⟩,⟨(R u121 Z1279 121),Z4936,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z5599 u96 96),Z2235,Z2235⟩,⟨Z3101,(R Z6991 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z602,(R Z4458 u96 96),Z602,Z602⟩,⟨Z1555,Z5067,Z1555,Z1555⟩,⟨Z2580,(R Z5840 u112 112),Z2580,Z2580⟩,⟨Z3418,(R Z7398 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z887,Z4726,Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z5235 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z6262,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3680,(R Z7587 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4001 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R Z4853 u78 78),Z1125,Z1125⟩,⟨Z2026,(R Z5417 u90 90),Z2026,Z2026⟩,⟨(R u57 Z2950 57),(R Z6738 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4218,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1378 91),Z4976,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2282 106),(R (R Z5637 u96 96) u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3209 u125 125),(R Z7073 u16 16),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4512,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u91 Z1596 91),(R Z5115 u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2635,Z5962,Z2635,Z2635⟩,⟨Z3493,(R Z7436 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u91 Z954 91),(R Z4749 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),Z5263,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),Z6350,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3749,(R Z7684 u64 64),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R (R Z7760 u30 30) u111 111),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z4777 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1938,(R (R Z5333 u90 90) u112 112),Z1938,Z1938⟩,⟨(R u120 Z2890 120),Z6466,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z249,Z4068,Z249,Z249⟩,⟨Z1163,(R Z4896 u78 78),Z1163,Z1163⟩,⟨(R u106 Z2174 106),Z5537,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6848,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4302 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1419 u27 27),Z5006,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2407,(R Z5690 u112 112),Z2407,Z2407⟩,⟨Z3331,(R Z7198 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z742,Z4616,Z742,Z742⟩,⟨(R Z1738 u42 42),(R Z5173 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2693 120),Z6054,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3568,(R (R Z7460 u16 16) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4798 u78 78) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5358 u90 90),Z1966,Z1966⟩,⟨(R u120 Z2906 120),Z6578,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z304,Z4113,Z304,Z304⟩,⟨(R Z1208 u56 56),Z4919,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2194,Z5579,Z2194,Z2194⟩,⟨Z3085,(R Z6939 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z566 4),Z4402,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1495 u125 125),Z5044,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5742,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3378,(R (R Z7256 u30 30) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),Z4683,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,(R Z5205 u90 90),Z1796,Z1796⟩,⟨(R u53 Z2732 53),Z6178,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z7501,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3976 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1108,(R (R Z4833 u78 78) u96 96),Z1108,Z1108⟩,⟨Z1998,(R Z5389 u90 90),Z1998,Z1998⟩,⟨(R u57 Z2928 57),(R Z6670 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4170,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),(R Z4941 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2239 u105 105),(R Z5606 u96 96),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7000 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4468 u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1562,(R Z5076 u90 90),Z1562,Z1562⟩,⟨Z2598,(R Z5846 u112 112),Z2598,Z2598⟩,⟨Z3427,(R (R Z7408 u16 16) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R Z911 u90 90),(R Z4733 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5241 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),(R Z6302 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3689,(R (R Z7596 u30 30) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z175,(R Z4016 u78 78),Z175,Z175⟩,⟨Z1129,(R Z4858 u78 78),Z1129,Z1129⟩,⟨Z2030,(R (R Z5514 u96 96) u112 112),Z2030,Z2030⟩,⟨(R u121 Z2973 121),(R Z6782 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4234,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1386 91),(R Z4980 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z5646 u96 96),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3234 u64 64),(R Z7080 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z717,(R Z4528 u112 112),Z717,Z717⟩,⟨(R Z1603 u96 96),(R Z5125 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2648,Z5978,Z2648,Z2648⟩,⟨Z3501,(R (R Z7441 u16 16) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z970,(R Z4754 u78 78),Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z5278 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),Z6370,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3760,(R Z7695 u30 30),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R Z7737 u30 30),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4762 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z5293 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z6402,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4032 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1143,(R Z4874 u78 78),Z1143,Z1143⟩,⟨(R Z2053 u56 56),(R Z5520 u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6790 u16 16) u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4258 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R Z4988 u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,(R Z5656 u112 112),Z2348,Z2348⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7136 u30 30) u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z723,Z4546,Z723,Z723⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5136,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2661,Z5998,Z2661,Z2661⟩,⟨Z3531,(R (R Z7446 u16 16) u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u65 Z32 65)⟩,⟨Z1018,(R Z4783 u78 78),Z1018,Z1018⟩,⟨Z1948,(R (R Z5340 u90 90) u96 96),Z1948,Z1948⟩,⟨(R u120 Z2895 120),Z6510,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z264,Z4080,Z264,Z264⟩,⟨Z1175,Z4904,Z1175,Z1175⟩,⟨(R u106 Z2179 106),Z5554,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6886 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4312 u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1469 u30 30),(R Z5022 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z5707,Z2418,Z2418⟩,⟨Z3341,(R Z7228 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R Z754 u111 111),(R Z4656 u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u106 Z1752 106),Z5180,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2706,Z6086,Z2706,Z2706⟩,⟨Z3589,(R Z7474 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R Z4819 u78 78) u112 112),Z1076,Z1076⟩,⟨Z1972,(R (R Z5366 u90 90) u112 112),Z1972,Z1972⟩,⟨(R u120 Z2911 120),Z6610,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z322,Z4120,Z322,Z322⟩,⟨(R u120 Z1224 120),Z4925,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2207,(R Z5587 u96 96),Z2207,Z2207⟩,⟨Z3093,(R Z6944 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z583 68),(R Z4422 u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5050,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5800 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R Z7300 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),Z4692,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5226,Z1813,Z1813⟩,⟨(R u117 Z2740 117),Z6206,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3647,(R Z7526 u30 30),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3986 u78 78) u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R (R Z4842 u78 78) u112 112),Z1117,Z1117⟩,⟨Z2007,(R (R Z5402 u90 90) u112 112),Z2007,Z2007⟩,⟨(R u121 Z2936 121),(R Z6698 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4186,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1370 91),(R Z4966 u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2249,(R Z5622 u96 96),Z2249,Z2249⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7036 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4488 u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1573,(R Z5087 u90 90),Z1573,Z1573⟩,⟨Z2608,Z5861,Z2608,Z2608⟩,⟨Z3446,(R (R Z7422 u16 16) u64 64),Z3446,Z3446⟩⟩,⟨⟨Z917,(R Z4739 u78 78),Z917,Z917⟩,⟨(R u68 Z1848 68),Z5249,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6322 u16 16),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3719,(R (R Z7649 u30 30) u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R (R Z7747 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4767 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5302,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6426,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4046 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,(R (R Z4886 u78 78) u112 112),Z1154,Z1154⟩,⟨(R u120 Z2062 120),Z5526,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3002 57),Z6814,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z461,(R Z4270 u90 90),Z461,Z461⟩,⟨Z1405,Z4993,Z1405,Z1405⟩,⟨Z2368,(R Z5673 u112 112),Z2368,Z2368⟩,⟨Z3291,(R Z7178 u30 30),Z3291,Z3291⟩⟩,⟨⟨(R Z730 u16 16),(R Z4594 u112 112),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u1 Z1674 1),Z5142,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2669,(R Z6018 u111 111),Z2669,Z2669⟩,⟨Z3540,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R Z7802 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4788 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R (R Z5346 u90 90) u96 96),Z1954,Z1954⟩,⟨(R u120 Z2899 120),(R Z6542 u30 30),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4095 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1179,Z4909,Z1179,Z1179⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5566 u112 112),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3072,(R Z6916 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u91 Z538 91),Z4378,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1473,Z5028,Z1473,Z1473⟩,⟨Z2455,Z5722,Z2455,Z2455⟩,⟨Z3355,(R Z7249 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4668 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1773,Z5192,Z1773,Z1773⟩,⟨Z2716,(R Z6130 u30 30),Z2716,Z2716⟩,⟨Z3595,(R Z7479 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1098 u30 30),(R Z4824 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,(R Z5371 u90 90),Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z6630,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z330,(R Z4138 u96 96),Z330,Z330⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4932,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2214,(R Z5595 u96 96),Z2214,Z2214⟩,⟨Z3098,(R Z6970 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4444 u96 96) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5057 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2560,Z5814,Z2560,Z2560⟩,⟨Z3413,(R Z7342 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨Z1817,Z5232,Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z6226,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,(R (R Z7565 u64 64) u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3998 u78 78) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R Z4848 u78 78),Z1122,Z1122⟩,⟨Z2022,(R Z5411 u90 90),Z2022,Z2022⟩,⟨Z2946,(R Z6716 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),(R Z4202 u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1375 91),(R Z4972 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2270 106),(R (R Z5633 u96 96) u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3205 u125 125),(R Z7053 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z661,Z4506,Z661,Z661⟩,⟨Z1593,Z5109,Z1593,Z1593⟩,⟨Z2613,Z5872,Z2613,Z2613⟩,⟨Z3479,(R (R Z7433 u16 16) u64 64),Z3479,Z3479⟩⟩,⟨⟨(R Z942 u27 27),(R Z4745 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1857 68),Z5257,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),(R (R Z6338 u16 16) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3729,(R Z7672 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R (R Z7753 u30 30) u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z4772 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R Z5328 u90 90),Z1931,Z1931⟩,⟨(R u117 Z2846 117),Z6450,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,Z4056,Z225,Z225⟩,⟨Z1158,(R Z4892 u78 78),Z1158,Z1158⟩,⟨(R Z2078 u112 112),Z5531,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3026 121),(R Z6843 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4290 u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1413,Z5001,Z1413,Z1413⟩,⟨(R u109 Z2382 109),Z5678,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7193 u16 16),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z736,Z4604,Z736,Z736⟩,⟨Z1712,Z5163,Z1712,Z1712⟩,⟨(R Z2688 u56 56),Z6034,(R Z2688 u56 56),(R Z2688 u56 56)⟩,⟨Z3551,(R Z7457 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3864,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4794 u78 78) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z5352 u90 90),Z1962,Z1962⟩,⟨(R u120 Z2903 120),(R (R Z6565 u30 30) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z301,Z4104,Z301,Z301⟩,⟨Z1184,Z4915,Z1184,Z1184⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5571 u112 112),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R Z3078 u64 64),(R Z6935 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4394 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,(R Z5040 u112 112),Z1481,Z1481⟩,⟨(R Z2475 u64 64),(R Z5735 u112 112),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3373,(R Z7253 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4674,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,(R Z5197 u90 90),Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z6162,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,(R (R Z7485 u16 16) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,(R (R Z4829 u78 78) u96 96),Z1104,Z1104⟩,⟨Z1986,(R Z5385 u90 90),Z1986,Z1986⟩,⟨(R u57 Z2922 57),(R Z6650 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4162 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z4938 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2236 u105 105) u111 111),(R (R Z5601 u96 96) u112 112),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3102,(R Z6992 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R Z621 u45 45),(R Z4462 u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1556,Z5070,Z1556,Z1556⟩,⟨Z2581,(R Z5842 u112 112),Z2581,Z2581⟩,⟨Z3422,(R Z7399 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z888,Z4728,Z888,Z888⟩,⟨(R u4 Z1827 4),(R Z5236 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6290 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3682,(R Z7588 u30 30),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4003 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R Z4854 u78 78),Z1126,Z1126⟩,⟨(R Z2027 u111 111),(R Z5509 u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2951 57),(R Z6749 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨(R u91 Z1379 91),Z4977,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2284 106),(R Z5642 u96 96),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3211,(R Z7077 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4518,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u91 Z1597 91),(R Z5118 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z5966,Z2639,Z2639⟩,⟨Z3495,(R Z7438 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z958 91),(R Z4750 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1863 68),Z5265,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2788 117),Z6354,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3756,(R (R Z7686 u64 64) u111 111),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R (R Z7762 u30 30) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4778 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z5335 u90 90),Z1939,Z1939⟩,⟨(R u120 Z2891 120),Z6470,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z250,(R Z4070 u96 96),Z250,Z250⟩,⟨Z1164,(R Z4897 u78 78),Z1164,Z1164⟩,⟨(R u106 Z2175 106),Z5539,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3036 121),(R Z6853 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z515,(R Z4303 u90 90),Z515,Z515⟩,⟨(R u91 Z1429 91),Z5007,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2408,(R Z5692 u112 112),Z2408,Z2408⟩,⟨Z3333,(R (R Z7199 u16 16) u111 111),Z3333,Z3333⟩⟩,⟨⟨Z743,Z4618,Z743,Z743⟩,⟨(R u106 Z1743 106),(R Z5175 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2694,(R Z6062 u30 30),Z2694,Z2694⟩,⟨Z3570,(R (R Z7467 u16 16) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4813 u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z5360 u90 90),Z1968,Z1968⟩,⟨(R u120 Z2907 120),(R Z6589 u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z306,Z4114,Z306,Z306⟩,⟨(R u120 Z1212 120),Z4920,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2195,Z5580,Z2195,Z2195⟩,⟨Z3086,(R Z6940 u16 16),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z574 68),Z4404,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1496 u125 125),Z5045,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5751,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3380,(R Z7295 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z833,Z4686,Z833,Z833⟩,⟨Z1802,(R Z5207 u90 90),Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z6182,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R Z7502 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3978 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z4835 u78 78) u96 96),Z1110,Z1110⟩,⟨Z2000,(R (R Z5397 u90 90) u112 112),Z2000,Z2000⟩,⟨(R u57 Z2929 57),(R Z6678 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4178,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),(R (R Z4945 u90 90) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z5607 u96 96),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3158,(R Z7008 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z639,Z4470,Z639,Z639⟩,⟨Z1563,(R Z5079 u90 90),Z1563,Z1563⟩,⟨Z2601,(R Z5850 u112 112),Z2601,Z2601⟩,⟨Z3428,(R (R Z7410 u16 16) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z913,(R Z4734 u78 78),Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z5242 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R Z6306 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3690,(R Z7611 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4024 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z4869 u78 78) u112 112),Z1132,Z1132⟩,⟨Z2032,(R Z5515 u96 96),Z2032,Z2032⟩,⟨(R u121 Z2974 121),(R (R Z6783 u16 16) u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4242,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1387 91),(R Z4982 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z5650 u96 96),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3235 u64 64),(R (R Z7081 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z718,Z4530,Z718,Z718⟩,⟨Z1611,(R Z5126 u96 96),Z1611,Z1611⟩,⟨Z2649,Z5982,Z2649,Z2649⟩,⟨Z3503,(R Z7442 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4755 u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z5282,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),Z6374,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3761,(R (R Z7696 u30 30) u64 64),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R (R Z7738 u30 30) u111 111),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4763 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5295 u112 112),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6406,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4038 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R Z4875 u78 78),Z1146,Z1146⟩,⟨(R Z2054 u56 56),Z5521,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2999,(R (R Z6792 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4262 u90 90) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),(R Z4989 u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2362,Z5660,Z2362,Z2362⟩,⟨(R Z3259 u125 125),(R Z7151 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z724,Z4550,Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5137,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2665,Z6002,Z2665,Z2665⟩,⟨Z3534,(R (R Z7447 u16 16) u30 30),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R (R Z7768 u30 30) u64 64),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4785 u78 78) u90 90),Z1023,Z1023⟩,⟨Z1949,(R (R Z5341 u90 90) u96 96),Z1949,Z1949⟩,⟨(R u120 Z2896 120),(R Z6530 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4086,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1176,(R Z4905 u90 90),Z1176,Z1176⟩,⟨(R u106 Z2180 106),Z5556,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6900 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4370 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1470 u30 30),Z5023,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2419,(R Z5718 u112 112),Z2419,Z2419⟩,⟨Z3351,(R Z7237 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z755 u111 111),(R Z4662 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u106 Z1755 106),Z5181,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2707,(R Z6090 u111 111),Z2707,Z2707⟩,⟨Z3591,(R Z7475 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z4820 u78 78),Z1079,Z1079⟩,⟨Z1973,(R Z5367 u90 90),Z1973,Z1973⟩,⟨(R u57 Z2914 57),(R Z6618 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z327,Z4122,Z327,Z327⟩,⟨(R Z1229 u96 96),Z4926,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2210,(R Z5589 u96 96),Z2210,Z2210⟩,⟨Z3095,(R (R Z6945 u16 16) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z586 68),(R Z4426 u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5054,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5801 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,(R Z7303 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),Z4698,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5228 u112 112),Z1814,Z1814⟩,⟨(R u117 Z2741 117),Z6210,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3649,(R (R Z7528 u30 30) u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3988 u78 78) u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R Z4843 u78 78),Z1118,Z1118⟩,⟨Z2009,(R Z5405 u90 90),Z2009,Z2009⟩,⟨(R u121 Z2938 121),(R Z6702 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4188,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1372 91),Z4967,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2264 u42 42),(R Z5623 u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3183 u30 30),(R Z7038 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z646 u78 78),Z4490,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1590 91),(R Z5102 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2609,Z5862,Z2609,Z2609⟩,⟨Z3452,(R (R Z7424 u16 16) u30 30),Z3452,Z3452⟩⟩,⟨⟨(R Z938 u27 27),(R Z4740 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5251 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6326 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3725,(R (R Z7651 u30 30) u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7749 u30 30),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4768 u78 78) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5311,Z1924,Z1924⟩,⟨(R u117 Z2843 117),Z6430,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4048 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z4887 u78 78) u112 112),Z1155,Z1155⟩,⟨(R u120 Z2066 120),Z5527,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3010 57),(R Z6828 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4272 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1406,(R Z4995 u112 112),Z1406,Z1406⟩,⟨(R (R Z2373 u42 42) u45 45),Z5674,(R (R Z2373 u42 42) u45 45),(R (R Z2373 u42 42) u45 45)⟩,⟨(R u120 Z3292 120),(R Z7190 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z732,(R Z4596 u112 112),Z732,Z732⟩,⟨(R u65 Z1689 65),Z5147,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z6022,Z2670,Z2670⟩,⟨Z3545,(R (R Z7451 u16 16) u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R Z7824 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4790 u78 78) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R (R Z5349 u90 90) u96 96),Z1957,Z1957⟩,⟨(R u120 Z2900 120),(R Z6546 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4096 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1180,Z4910,Z1180,Z1180⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5567 u112 112),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3073 u64 64),(R Z6917 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z541,Z4380,Z541,Z541⟩,⟨Z1475,(R Z5036 u112 112),Z1475,Z1475⟩,⟨Z2456,Z5723,Z2456,Z2456⟩,⟨Z3357,(R Z7250 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4670 u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1782,(R Z5194 u90 90),Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6138,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,(R (R Z7480 u16 16) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R Z4825 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z5372 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2919 57),Z6634,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z332,Z4142,Z332,Z332⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4934,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2223,(R Z5596 u96 96),Z2223,Z2223⟩,⟨Z3099,(R Z6972 u30 30),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z592 68),(R Z4446 u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5060 u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2576,Z5815,Z2576,Z2576⟩,⟨Z3415,(R Z7357 u30 30),Z3415,Z3415⟩⟩,⟨⟨Z882,Z4722,Z882,Z882⟩,⟨Z1818,Z5233,Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R Z6230 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3677,(R Z7568 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3999 u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z4850 u78 78),Z1123,Z1123⟩,⟨(R Z2024 u111 111),(R Z5415 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2947 57),(R Z6730 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4206,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1376 91),Z4973,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2271 106),(R (R Z5635 u96 96) u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3206 u125 125),(R Z7071 u16 16),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z670,Z4510,Z670,Z670⟩,⟨Z1594,Z5112,Z1594,Z1594⟩,⟨Z2623,Z5954,Z2623,Z2623⟩,⟨Z3489,(R (R Z7434 u16 16) u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z948 91),(R Z4746 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),Z5259,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R Z6342 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3730,(R Z7677 u64 64),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R Z7754 u30 30),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z4773 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,(R Z5329 u90 90),Z1933,Z1933⟩,⟨(R u117 Z2847 117),(R Z6454 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4058 u90 90),Z228,Z228⟩,⟨Z1160,(R Z4893 u78 78),Z1160,Z1160⟩,⟨(R (R Z2105 u42 42) u45 45),Z5533,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 Z3027 121),(R (R Z6845 u30 30) u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4291 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1415 u27 27),Z5003,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u106 Z2391 106),Z5679,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3319,(R Z7195 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z737,Z4610,Z737,Z737⟩,⟨Z1724,Z5164,Z1724,Z1724⟩,⟨(R Z2691 u56 56),Z6038,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3563,(R (R Z7458 u16 16) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4796 u78 78) u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z5354 u90 90),Z1963,Z1963⟩,⟨(R u120 Z2904 120),(R (R Z6566 u30 30) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z302,Z4110,Z302,Z302⟩,⟨(R Z1205 u56 56),Z4916,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2189,Z5576,Z2189,Z2189⟩,⟨Z3083,(R (R Z6936 u16 16) u30 30),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z560 4),(R Z4396 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,(R Z5041 u112 112),Z1485,Z1485⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5736 u112 112),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3375,(R (R Z7254 u30 30) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4676,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1790,(R Z5199 u90 90),Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z6166 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3616,(R (R Z7486 u16 16) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3907,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1105,Z1105⟩,⟨Z1992,(R Z5387 u90 90),Z1992,Z1992⟩,⟨(R u57 Z2926 57),(R Z6662 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4166,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R (R Z4939 u90 90) u96 96),Z1302,Z1302⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z5603 u96 96),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6996 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z624 u45 45),(R Z4464 u96 96),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1557,(R Z5074 u90 90),Z1557,Z1557⟩,⟨Z2582,(R Z5844 u112 112),Z2582,Z2582⟩,⟨Z3424,(R Z7400 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z897,Z4730,Z897,Z897⟩,⟨(R u4 Z1828 4),(R Z5238 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z6294 u16 16),Z2753,Z2753⟩,⟨Z3684,(R Z7593 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4004 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R Z4856 u78 78),Z1127,Z1127⟩,⟨(R Z2028 u111 111),(R Z5510 u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2953 57),(R Z6754 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4228 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),Z4978,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2293 u112 112),(R Z5644 u96 96),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3232 u64 64),(R Z7078 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z705,Z4520,Z705,Z705⟩,⟨(R u91 Z1598 91),(R (R Z5120 u96 96) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2645,(R Z5970 u16 16),Z2645,Z2645⟩,⟨Z3498,(R Z7439 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u91 Z961 91),(R Z4751 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1864 68),Z5266,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2789 117),(R Z6362 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3758,(R Z7687 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7763 u30 30) u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4779 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1940,(R Z5337 u90 90),Z1940,Z1940⟩,⟨(R u120 Z2892 120),Z6474,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z251,(R Z4072 u96 96),Z251,Z251⟩,⟨Z1165,(R Z4901 u78 78),Z1165,Z1165⟩,⟨(R u106 Z2176 106),Z5540,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),Z6858,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4304 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1430 91),Z5009,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,Z5697,Z2409,Z2409⟩,⟨Z3335,(R (R Z7201 u16 16) u64 64),Z3335,Z3335⟩⟩,⟨⟨Z745,Z4620,Z745,Z745⟩,⟨Z1744,(R Z5176 u112 112),Z1744,Z1744⟩,⟨(R u120 Z2697 120),Z6070,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3583,(R Z7468 u16 16),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4814 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z5361 u90 90),Z1969,Z1969⟩,⟨(R u120 Z2908 120),(R Z6598 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z307,Z4115,Z307,Z307⟩,⟨(R u120 Z1215 120),(R Z4921 u90 90),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2196,Z5584,Z2196,Z2196⟩,⟨Z3090,(R Z6941 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R u68 Z577 68),Z4410,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u125 125),Z5046,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5752,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z7296 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4689,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5222 u96 96),Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z6186,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3639,Z7503,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3980 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R (R Z4836 u78 78) u96 96),Z1113,Z1113⟩,⟨Z2001,(R (R Z5398 u90 90) u112 112),Z2001,Z2001⟩,⟨(R u121 Z2930 121),Z6682,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4181,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1314 u30 30),(R Z4949 u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2242,(R (R Z5618 u96 96) u112 112),Z2242,Z2242⟩,⟨(R Z3179 u64 64),(R Z7015 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z640 109),Z4478,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1567,(R Z5082 u90 90),Z1567,Z1567⟩,⟨Z2602,(R Z5851 u112 112),Z2602,Z2602⟩,⟨Z3430,(R Z7411 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4735 u78 78) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1836 4),(R Z5244 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),(R (R Z6310 u16 16) u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3692,(R Z7642 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4026 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R Z4870 u78 78),Z1134,Z1134⟩,⟨Z2035,(R Z5516 u96 96),Z2035,Z2035⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6784 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1388 91),(R (R Z4984 u96 96) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5651 u96 96),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3237,(R Z7117 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z719,Z4534,Z719,Z719⟩,⟨(R (R Z1627 u16 16) u30 30),Z5129,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2658,Z5986,Z2658,Z2658⟩,⟨Z3505,(R (R Z7443 u16 16) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z976 4),(R Z4756 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5283,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z6378,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3762,(R Z7733 u30 30),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34790 ok34790)
