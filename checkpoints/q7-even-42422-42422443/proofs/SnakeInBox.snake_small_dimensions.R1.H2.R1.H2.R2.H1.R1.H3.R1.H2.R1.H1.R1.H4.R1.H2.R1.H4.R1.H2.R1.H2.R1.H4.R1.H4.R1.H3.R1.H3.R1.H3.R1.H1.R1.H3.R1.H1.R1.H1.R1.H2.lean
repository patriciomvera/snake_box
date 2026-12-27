import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32887 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 107762877497376) (lf 90117)) (node (lf 88253503491431971867082756) (lf 918833285130780700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 9371909862027747311674) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 6493893502061884063756) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3424613) (lf 127555966140476) (lf 1138699)) (node (lf 33538393350181) (lf 12080021534) (lf 33538393350181) (lf 33538393350181)) (node (lf 7896134315035445444742) (lf 9298086866831360507980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 7231799294908138962958) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 126452897726492) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 9371954890327439704108) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523156041) (lf 9530269710) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566549) (lf 720657309608706068) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 9371864822732938641460) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 1022418281623388198) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 103364159832086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3195205) (lf 7231970443788607258660) (lf 1597575)) (node (lf 100617059377319) (lf 14362001436) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 136353133035596) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 6493947545257412608012) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 14362001438) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 8265105231896812109908) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 6936696425724523053070) (lf 15906480301) (lf 15906480301))) (node (node (lf 83417800140907063963435012) (lf 123154362794014) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 9371783754641110941742) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1022401787874983958) (lf 14295916691) (lf 14295916691)) (node (lf 66528440164409) (lf 7010609506107596963860) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537319477269) (lf 16643981317) (lf 33537319477269) (lf 33537319477269)) (node (lf 101717107974313) (lf 9297996782744185028662) (lf 101717107974313) (lf 101717107974313)) (node (lf 9150593986187843240088) (lf 124806918438968) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3490127) (lf 855775194034716710) (lf 1613957)) (node (lf 7046766629) (lf 1035941170838618140) (lf 7046766629) (lf 7046766629)) (node (lf 13624713411) (lf 136353669906516) (lf 13624713411) (lf 13624713411)) (node (lf 15638241449) (lf 90169349013516) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863667727) (lf 3473789) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 1135026961187029022) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 9372081019704308629600) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 6936804512115580141582) (lf 17114718383) (lf 17114718383))) (node (node (lf 819738705199775878) (lf 1008901983103090734) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996995749) (lf 7822347324439237607470) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530389) (lf 1130506870898262042) (lf 119311307530389) (lf 119311307530389)) (node (lf 1024123) (lf 6936669408524805292054) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870927) (lf 1144027564110495822) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124558541550665754) (lf 9298077847537477845046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101288655) (lf 1130522266342981692) (lf 15101288655) (lf 15101288655)) (node (lf 3178785) (lf 855768596964950042) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1106053) (lf 3539287) (lf 8560136028093227171896) (lf 1106053)) (node (lf 3959791659) (lf 1144039658134208540) (lf 3959791659) (lf 3959791659)) (node (lf 125908377215173) (lf 125359358771296) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133264657432618) (lf 108861046964236) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 9059942428) (lf 5435957263) (lf 5435957263)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 129756131049612) (lf 15234859020) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 6789077440436839301140) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 963870384875814966) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 9371783757939645825076) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 137999447359520) (lf 14564384967) (lf 14564384967)) (node (lf 2089087) (lf 87970996813846) (lf 2089087) (lf 2089087))) (node (node (lf 15033704600) (lf 1035951068658057312) (lf 15033704600) (lf 15033704600)) (node (lf 9224218816401005428890) (lf 113262180548666) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288977) (lf 16845946950) (lf 6510288977) (lf 6510288977)) (node (lf 3408175) (lf 96767761055776) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 127554087092256) (lf 155659)) (node (lf 99517413531813) (lf 1116992771199516700) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150198964) (lf 9298140900131284402234) (lf 138551150198964) (lf 138551150198964)) (node (lf 130307766132933) (lf 78074720927756) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2885804043) (lf 3408231) (lf 118760007204926) (lf 2885804043)) (node (lf 90671650296583557193433100) (lf 1116992771199516702) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466157489704943750) (lf 9150539935839179931724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501005) (lf 6493947546356924235790) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 98965106622494) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 7822230230848925761582) (lf 3557187603) (lf 3557187603)) (node (lf 12396576851988690042896) (lf 1022401787740766228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 6936714443421567451156) (lf 7852433461) (lf 7852433461))) (node (node (lf 102264984453258) (lf 14362402902) (lf 102264984453258) (lf 102264984453258)) (node (lf 855785096552431766) (lf 9298113875234985246772) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709622509721) (lf 1022425978204897318) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 7969876227838769135638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3162439) (lf 104464611000356) (lf 1335443)) (node (lf 6715398561535624495238) (lf 15435874332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911309487) (lf 117661569302606) (lf 105015911309487) (lf 105015911309487)) (node (lf 8781695141208057757862) (lf 84671790792716) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 15435874334) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 9150611997831264501844) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 720654011073822734) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136316053) (lf 810742499852582956) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 117659421818926) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569923) (lf 1022425977131155478) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 103364025614356) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478020867438799962132) (lf 16912449541) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136901614297241) (lf 116560447045686) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 12348842040) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 91269800181786) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3342673) (lf 7969822198936891752496) (lf 319495)) (node (lf 11879653543) (lf 1008922871206674460) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 123159664394326) (lf 14161633475) (lf 14161633475)) (node (lf 9150634525732254580904) (lf 7969786150348663422988) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 91277957943850287122169870) (lf 1144050653250650142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 15973843176) (lf 7010609502809062080526) (lf 15973843176) (lf 15973843176))) (node (node (lf 963870385950048390) (lf 12080021511) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447573) (lf 9150548926545760272430) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761551708308) (lf 972862188551864346) (lf 118761551708308) (lf 118761551708308)) (node (lf 2072827) (lf 693636811356061718) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 1026937272199315540) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105016045559987) (lf 8486466144289054965814) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603727) (lf 138001460625470) (lf 17114603727) (lf 17114603727)) (node (lf 3293473) (lf 108861986488346) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1646727) (lf 3293529) (lf 108863999754296) (lf 1646727)) (node (lf 11745468587) (lf 1144050653250650140) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 139653010145376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941707) (lf 127552744914956) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 102263507337244) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 117659287601196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 1130485979371716622) (lf 44535523139655) (lf 44535523139655)) (node (lf 111830139851395718072385586) (lf 6789095454835348815892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 1135007170716205110) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 16845635616) (lf 14430134423) (lf 14430134423)) (node (lf 17114718399) (lf 7010510428015306260502) (lf 17114718399) (lf 17114718399))) (node (node (lf 1335331) (lf 1144040758250029158) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401054597152) (lf 1859664) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522863) (lf 7969822190140798730272) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 7231871364596804927524) (lf 548883)) (node (lf 8412490009117514285188) (lf 954865381221548060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 9372080998813587701818) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040484) (lf 7010429357724455305228) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 13624254603) (lf 3539303) (lf 13153992772) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 981886979388424222) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286983) (lf 8412724216084984234060) (lf 5973286983) (lf 5973286983)) (node (lf 2072813) (lf 7231817309306648477710) (lf 2072813) (lf 2072813))) (node (node (lf 14161207443) (lf 245765) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 8264961095818015064110) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1022408384810631188) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7010510426915794632724) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 15033475168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 31339772813337) (lf 8412724202890844700724) (lf 31339772813337) (lf 31339772813337)) (node (lf 136904298930389) (lf 15235072038) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 118757322850326) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3375437) (lf 6936804525309719674918) (lf 1089541)) (node (lf 8486322024707295297670) (lf 927853678659469340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015844192430) (lf 126457662455886) (lf 105015844192430) (lf 105015844192430)) (node (lf 66527500755045) (lf 6936696424625011425292) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 927853678659469342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 9372081013107238862932) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 7010501416418004992014) (lf 1958119) (lf 1958119))) (node (node (lf 954862087049461892) (lf 954857687928700972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661720085) (lf 126455514972206) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 972859989528608790) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 8560145015501272629268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18144022454295) (lf 17046741118) (lf 18144022454295) (lf 18144022454295)) (node (lf 1116994424628740264) (lf 125356540198966) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 12765696388194831515674) (lf 1044959920468590648) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326231) (lf 7969822186842263846938) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3473749) (lf 104465416306736) (lf 1368199)) (node (lf 12416524453) (lf 1144030862041055260) (lf 12416524453) (lf 12416524453)) (node (lf 55530505150531) (lf 138552827412566) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 101164465455116) (lf 892971) (lf 892971))) (node (node (lf 927820697673220230) (lf 3506559) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524510351) (lf 7600842279266732589100) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386380) (lf 1022405085738827788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15973810352) (lf 7305766415188206534670) (lf 15973810352) (lf 15973810352))) (node (node (lf 3825410071) (lf 963869285229969460) (lf 3825410071) (lf 3825410071)) (node (lf 846777897163571348) (lf 9372062977818008420398) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 1044959918455324698) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 6493974572352735019030) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793629) (lf 1008923973335646294) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399648923) (lf 8486484158687564480566) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114521807) (lf 1130522266879852612) (lf 17114521807) (lf 17114521807)) (node (lf 3227943) (lf 127553684439066) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3440987) (lf 127555697705016) (lf 1646725)) (node (lf 11745452195) (lf 918828887084204062) (lf 11745452195) (lf 11745452195)) (node (lf 47834058006599) (lf 139653278580836) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958091) (lf 6789068429939049660430) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 112159246352412) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 126455380754476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12322920481182758551566) (lf 1130494775464869902) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859795) (lf 84672327663636) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 12483354682) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091763) (lf 126455917625396) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1022420480512458788) (lf 1777753) (lf 1777753)) (node (lf 8523817057) (lf 7010555464011580047382) (lf 8523817057) (lf 8523817057))) (node (node (lf 11476967587) (lf 139646432690204) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 15235481688) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 846764696245076000) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 6936804524210208047140) (lf 1335429)) (node (lf 1368103) (lf 1144016568389681180) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 119860458373196) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 6124994649384040972300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3457387) (lf 127557845188696) (lf 11476885643)) (node (lf 103915460059301) (lf 1144016568389681182) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028805) (lf 9298113889528636407886) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 6051252710184853962766) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 113258757996574) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 7600896323561772761134) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1130507970007253012) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 7010591491709087449108) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 15301927012) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511025036863824265240) (lf 102266795671606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930377) (lf 1044959919931719728) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3539277) (lf 8560118003799113007142) (lf 565253)) (node (lf 3825541159) (lf 1117004865827602460) (lf 3825541159) (lf 3825541159)) (node (lf 139650796011694) (lf 117661971955796) (lf 139650796011694) (lf 139650796011694)) (node (lf 16712016103) (lf 87970325725196) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 1135023662652096542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 9371954915616207143002) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 91268994875406) (lf 17114718439) (lf 17114718439))) (node (node (lf 84022336846697872777953286) (lf 11678048302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593222676) (lf 7600977388355065577518) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623764) (lf 1022407285701640218) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904768684216) (lf 9932767252) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 34636831121431) (lf 1008918475777507404) (lf 34636831121431) (lf 34636831121431)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 1130512370738184252) (lf 14698504347) (lf 14698504347)) (node (lf 3359007) (lf 846761397710192666) (lf 3359007) (lf 3359007)))) (node (node (node (lf 335889) (lf 3408215) (lf 7010609525898806263864) (lf 335889)) (node (lf 15637881001) (lf 1026943867054456860) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115941660810297348) (lf 126458467762266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909355) (lf 7231979437793722482700) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 1105925) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 9297969755648862617644) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 1022420478901846028) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 108861181181966) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 1116991672560844852) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 8412535051706494795828) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 1022420480244023328) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980590828) (lf 7231844335302459260950) (lf 16980590828) (lf 16980590828))) (node (node (lf 10625756950164884619280) (lf 1026940570734198874) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911211163) (lf 9298194941127789690934) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010899150) (lf 138001997496390) (lf 139653010899150) (lf 139653010899150)) (node (lf 3375405) (lf 90170691190816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3318163) (lf 108864268189756) (lf 1384601)) (node (lf 12550758539) (lf 918829986595848222) (lf 12550758539) (lf 12550758539)) (node (lf 118211393167559) (lf 138555109113976) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056395) (lf 6493929531958414721038) (lf 2056395) (lf 2056395))) (node (node (lf 11879587985) (lf 117656670355484) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 7600977387255553949740) (lf 11879702697) (lf 11879702697)) (node (lf 16040714439) (lf 1130506870092955662) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 6789122476433113088020) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 13825064965) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091735) (lf 7600977391653600460852) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 124805576261668) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7969822184643240591382) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1008900880973791260) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 8043708259921224646714) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892579) (lf 5682236762817187397644) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 855771895499833376) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 10738073632) (lf 155653)) (node (lf 99517413499043) (lf 1116991671687872540) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 8265123232001670463546) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 7010402336126691033100) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3457381) (lf 107764890763326) (lf 1006739467)) (node (lf 26941055082509) (lf 981883680853491742) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 8265096220299510841420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 138547525812252) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 15234875406) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 7969714097152671875092) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 14228185172) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552530086) (lf 8043708256622689763380) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136903762043093) (lf 1130506871703568422) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 855766397941694486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3227973) (lf 846766895268331556) (lf 1204363)) (node (lf 100617059360931) (lf 14630469660) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672799) (lf 138552156323916) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608413863) (lf 6936669403027247153164) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577765) (lf 14630469662) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270279) (lf 9298122900026426048596) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 7010483402019495477262) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 126452897726494) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6863008549520194945170) (lf 112161863598126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 1022405086409916438) (lf 14698602707) (lf 14698602707)) (node (lf 8121131065) (lf 7231970434992514236436) (lf 8121131065) (lf 8121131065))) (node (node (lf 33537319477261) (lf 16644087928) (lf 33537319477261) (lf 33537319477261)) (node (lf 101717107974297) (lf 9371783759039157452854) (lf 101717107974297) (lf 101717107974297)) (node (lf 9150562459341049888920) (lf 138001057972280) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3195157) (lf 87971265249306) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3211601) (lf 104464745218086) (lf 1105927)) (node (lf 3825606697) (lf 1117005965339246620) (lf 3825606697) (lf 3825606697)) (node (lf 14161584323) (lf 138552693194836) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899561) (lf 7231871351402665394188) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 1144034160575987742) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504387) (lf 9298194966416557129828) (lf 14698504387) (lf 14698504387)) (node (lf 16040714415) (lf 7010591488410552565774) (lf 16040714415) (lf 16040714415))) (node (node (lf 963853893275631750) (lf 1116988374025961518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 8412643134799017001006) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112149942421) (lf 1130507970409906202) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 7010456384819777716246) (lf 1040507) (lf 1040507))) (node (node (lf 34636696838159) (lf 1008922871206674437) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 9150512902146787754038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114603739) (lf 15235252284) (lf 17114603739) (lf 17114603739)) (node (lf 3211553) (lf 7969849208440028119066) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187975) (lf 3178841) (lf 855785089639366712) (lf 1187975)) (node (lf 3020251147) (lf 1135033558256893980) (lf 3020251147) (lf 3020251147)) (node (lf 125908377247941) (lf 126458870415456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958125) (lf 9395896332) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 98964972404764) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 8043618180232095678508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062962225558880396) (lf 16845471756) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 981884783385329718) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384919) (lf 972865487086747680) (lf 14564384919) (lf 14564384919)) (node (lf 8523800687) (lf 6936714444521079078934) (lf 8523800687) (lf 8523800687))) (node (node (lf 15033704592) (lf 1117018060839911524) (lf 15033704592) (lf 15033704592)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1044959921408114758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440943) (lf 6936804522011184791584) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286731) (lf 3309881) (lf 6789149506826970382372) (lf 286731)) (node (lf 125905692598437) (lf 1135007169977434140) (lf 125905692598437) (lf 125905692598437)) (node (lf 138551150198956) (lf 9371927876426256826426) (lf 138551150198956) (lf 138551150198956)) (node (lf 130307766132901) (lf 5682263784414951669772) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9597722763) (lf 3424615) (lf 127556100358206) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1135007169977434142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9298113888429124780108) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 6789095451536813932558) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 100064618266654) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 8043591159733843034158) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502292496) (lf 1130488178797658132) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 7010501419716539875348) (lf 8523817079) (lf 8523817079))) (node (node (lf 119857170497674) (lf 14630469637) (lf 119857170497674) (lf 119857170497674)) (node (lf 855784546461073558) (lf 8043744285419708792884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043081) (lf 1130512369261789222) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 107762206408726) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3227975) (lf 108862657576996) (lf 1597587)) (node (lf 8486285992611741450374) (lf 16643981340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551866551) (lf 119860592590926) (lf 140200551866551) (lf 140200551866551)) (node (lf 1044962122311188646) (lf 6051252709085342334988) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 95117487743115) (lf 3506547) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 16643981342) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 9150621005030519259220) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 7969714093854136991758) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 11543085061) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 119858445107246) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 1130512368188047382) (lf 14698569875) (lf 14698569875)) (node (lf 8120901689) (lf 8560136008302017871892) (lf 8120901689) (lf 8120901689))) (node (node (lf 10478020867438799962124) (lf 16912523388) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 136901614280873) (lf 117659958689846) (lf 136901614280873) (lf 136901614280873)) (node (lf 1558312547387064394) (lf 15235219512) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211543) (lf 96767358402586) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3375445) (lf 101166881374256) (lf 581639)) (node (lf 12416524455) (lf 1026937269984591900) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 125358687682646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 96766418878476) (lf 909421) (lf 909421))) (node (node (lf 96216999387275) (lf 3408255) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122137102) (lf 1144052852273938462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 124807858315334) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723297968) (lf 846754800640425998) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1253401) (lf 12080701492) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 8486484154289517969454) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 1022435873004388378) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089211) (lf 7969687076654419230742) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1117009264746889300) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 9150548930943806783542) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698602703) (lf 972881979761164350) (lf 14698602703) (lf 14698602703)) (node (lf 3326241) (lf 10335420442) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187973) (lf 3342681) (lf 972878680488017976) (lf 1187973)) (node (lf 11611234467) (lf 1144052852273938460) (lf 11611234467) (lf 11611234467)) (node (lf 8412670172895966150788) (lf 126459138850916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941675) (lf 5534689832924518449166) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 229381) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 119858310889516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 1022401787338113038) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056419) (lf 6936669407425293664276) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1144014369970962486) (lf 12416393365) (lf 12416393365)) (node (lf 93696104703966975552176150) (lf 119858847760436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 1044959918857977888) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204511707326) (lf 7305658333195195957270) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 2617548835) (lf 245788) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272225) (lf 2056272) (lf 15101272225) (lf 15101272225)) (node (lf 3178801) (lf 101165807632416) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1008908577555300380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148527) (lf 113263388508236) (lf 34638576148527) (lf 34638576148527)) (node (lf 1044961022799544484) (lf 7231790286609372577804) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10403045515) (lf 3359083) (lf 13288210502) (lf 10403045515)) (node (lf 97318390292645) (lf 1008908577555300382) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 8486511192379956658252) (lf 7047028807) (lf 7047028807)) (node (lf 1941709) (lf 7305604285601620901902) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 1089566) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 9150404811357684154414) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1022418280415428628) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 91269397528596) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 15033491552) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279136309) (lf 9298185932829023305780) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622493337) (lf 1044959919260631078) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 6125039693076896153626) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3440973) (lf 7010591501604692099110) (lf 106501)) (node (lf 1384489) (lf 1008918473160097820) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298414) (lf 136353267253326) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273498665) (lf 7010483400919983849484) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 1026932871938015262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 9298276023513268551766) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 7305649321597894688782) (lf 2089199) (lf 2089199))) (node (node (lf 954862087250813060) (lf 1026915281966759980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 15234940950) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712007896) (lf 107762072190996) (lf 16712007896) (lf 16712007896))) (node (node (lf 18144022454287) (lf 17046683655) (lf 18144022454287) (lf 18144022454287)) (node (lf 1116994424628740248) (lf 126456051843126) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12765696388194831515674) (lf 1130507972691607612) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 101165404979226) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3490133) (lf 107763951239216) (lf 1630343)) (node (lf 15637749925) (lf 1144031961552699420) (lf 15637749925) (lf 15637749925)) (node (lf 55530505183301) (lf 139652339056726) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 7231970430594467725324) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 8043564137036567134252) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 1022407284762116108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15839592624) (lf 7969849201842958352398) (lf 15839592624) (lf 15839592624))) (node (node (lf 5972893719) (lf 981883683739484212) (lf 5972893719) (lf 5972893719)) (node (lf 828761849185206420) (lf 9372080992216517935150) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106587159) (lf 1022407286104293408) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566525) (lf 6789122477532624715798) (lf 8389566525) (lf 8389566525))) (node (node (lf 10625473221738958618640) (lf 1026938371710943318) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399583387) (lf 9150566945342316298294) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465285902542) (lf 15235317828) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3260711) (lf 6789140497428692369440) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253521) (lf 3473755) (lf 104466221613116) (lf 1253521)) (node (lf 12550791339) (lf 819750793317302302) (lf 12550791339) (lf 12550791339)) (node (lf 56630151012419) (lf 136354877866086) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958059) (lf 81373390077966) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 113258623778844) (lf 11879456911) (lf 11879456911)) (node (lf 1369121227842846736) (lf 136350985551916) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12322920480632667160590) (lf 828740403405979662) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859763) (lf 8559982885914686996500) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1135009369739460666) (lf 14564139161) (lf 14564139161)) (node (lf 101717107957927) (lf 136351522422836) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1130506871569350692) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599329) (lf 96767089967126) (lf 8389599329) (lf 8389599329))) (node (node (lf 12013838499) (lf 837764092583575580) (lf 12013838499) (lf 12013838499)) (node (lf 33538661785629) (lf 139650460008506) (lf 33538661785629) (lf 33538661785629)) (node (lf 843875) (lf 1044959922616074328) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 7969840204539308245024) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 828752496758816804) (lf 1597573)) (node (lf 56628540153895) (lf 13690830876) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216705583) (lf 123158993305676) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 7010438364923710062604) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3506539) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 13690830878) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 9371954909019137376334) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 6125039686479826386958) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465171) (lf 116557292929054) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 8043618181331607306286) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 137998642053140) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 828743700665794580) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 15435874309) (lf 33537051025429) (lf 33537051025429)) (node (lf 94300641405253634983526424) (lf 7600896327959819272246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930329) (lf 1022420481854636088) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 7231844337501482516506) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3408207) (lf 7010609516003201613862) (lf 1155205)) (node (lf 7046766631) (lf 1144026463994478620) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298414) (lf 119860995244116) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257833) (lf 6936714439023520940044) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1144030862041055262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9372063002007264231514) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 7010555459613533536270) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 954858787440328750) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447603) (lf 7896125293534955274286) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308434414017740820) (lf 1022413882771505178) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904768684216) (lf 118757188632596) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 34636831121423) (lf 963883579015348302) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064422427) (lf 7600977392753112088630) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 124807186874428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408159) (lf 7969840201240773361690) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598033) (lf 3424599) (lf 846777890384609336) (lf 598033)) (node (lf 1400875) (lf 1035951066443415580) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 136354072559706) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 104463000387596) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 1089543) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 100067101294636) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756131049668) (lf 1022421578413490188) (lf 129756131049668) (lf 129756131049668)) (node (lf 958515) (lf 118756785979406) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 12214902838) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 9371765743541136310324) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 1022421579755667488) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139105000063164) (lf 7305631311597431685142) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10625756950164750401552) (lf 1026940570868416602) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224227824150620029098) (lf 9372062982216054931510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139653010866382) (lf 1022435875957178438) (lf 139653010866382) (lf 139653010866382)) (node (lf 3440941) (lf 6936768493214165762080) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3490145) (lf 972880879511273532) (lf 1646745)) (node (lf 6862972516324592599178) (lf 954858784151683102) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007486189767) (lf 139654620758136) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056363) (lf 6789077437138304417806) (lf 2056363) (lf 2056363))) (node (node (lf 792721505079378060) (lf 117656804573212) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879702673) (lf 8265060173910305767468) (lf 11879702673) (lf 11879702673)) (node (lf 13893165199) (lf 1022425976594284558) (lf 13893165199) (lf 13893165199)) (node (lf 8121131109) (lf 6936696429023057936404) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029859676187) (lf 13825515598) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 103971162662587912732344344) (lf 15235055652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227907) (lf 101165136543766) (lf 3227907) (lf 3227907))) (node (node (lf 55528357437477) (lf 1144008871808172060) (lf 55528357437477) (lf 55528357437477)) (node (lf 11658900734477227950108) (lf 8043744288718243676218) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1859779) (lf 5903597691702104670220) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 7969849211738563002400) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3211577) (lf 118757993938976) (lf 286725)) (node (lf 125905692565667) (lf 1144013269854748700) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916332548268) (lf 8412697184591615311930) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280612) (lf 7305550241306580729868) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3506533) (lf 108864402407486) (lf 1812045835)) (node (lf 33538393350157) (lf 837769590141796382) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 8412670172889455689804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 82472901722126) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 94567060045854) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 16845488142) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852564565) (lf 87970862596116) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073868947) (lf 14362001413) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530070) (lf 8265096207105371308084) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123709622509769) (lf 1022421580158320678) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7969840206738331500580) (lf 1335435)) (node (lf 127005338427555) (lf 15033171996) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216607263) (lf 139651667968076) (lf 69823216607263) (lf 69823216607263)) (node (lf 1071984270166999238) (lf 7010456379322219577356) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 15033171998) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 8412724220483030745172) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 7231844330904412749838) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840616371656237060) (lf 136348502523934) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 113261375242286) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1022407285433204758) (lf 14430134467) (lf 14430134467)) (node (lf 66528305946681) (lf 846758099175309332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537050976269) (lf 16643981319) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297269) (lf 112162400469046) (lf 136901614297269) (lf 136901614297269)) (node (lf 9150593986187843141784) (lf 972878681226281016) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3277077) (lf 7969732114849716273178) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3244369) (lf 107763280150566) (lf 122887)) (node (lf 7046897705) (lf 1144027563506122780) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 139652204838996) (lf 13624729795) (lf 13624729795)) (node (lf 16712016073) (lf 91268860657676) (lf 16712016073) (lf 16712016073))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 1144039658134208542) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 9372063007504822370404) (lf 14698504331) (lf 14698504331)) (node (lf 16040927409) (lf 7969822180245194080270) (lf 16040927409) (lf 16040927409))) (node (node (lf 7896026202252887867526) (lf 12080021509) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 9298086850338686091310) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 124804905173018) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 7231817313704694988822) (lf 1007707) (lf 1007707))) (node (node (lf 10551816850933027127310) (lf 1008922871206674439) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178115550791936065562) (lf 9298086854736732602422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 16845865020) (lf 15101255887) (lf 15101255887)) (node (lf 3244321) (lf 104463939911706) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253511) (lf 3227993) (lf 104465953177656) (lf 1253511)) (node (lf 3959808043) (lf 1144040757645852700) (lf 3959808043) (lf 3959808043)) (node (lf 7822338331541218279556) (lf 136354475212896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941731) (lf 118756651761676) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 98965106622492) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9297996777246626889772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129756131000460) (lf 1044959917515800588) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 82473304375316) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1008906381149601846) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 113261777895476) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1022435873407041568) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800639) (lf 90170020102166) (lf 8523800639) (lf 8523800639))) (node (node (lf 123156108083344) (lf 1144039658738401380) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 124809065988176) (lf 6510288929) (lf 6510288929)) (node (lf 3457327) (lf 7010591498306157215776) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 6936723459416915230756) (lf 548875)) (node (lf 125906229502117) (lf 1144014369366392860) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135011022429913260) (lf 9298167921729048674362) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 5903624713299868942348) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3457383) (lf 891820483728162884) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1144014369366392862) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 8486466156383682871372) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 6936669404126758780942) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 102263507337246) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 6863008546213539004462) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632502259728) (lf 1022405086275698708) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 738671708118220820) (lf 8121147495) (lf 8121147495))) (node (node (lf 119859250946194) (lf 14630821978) (lf 119859250946194) (lf 119859250946194)) (node (lf 1515577) (lf 9371909858729212428340) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 124805710479398) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227913) (lf 972859988790345750) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3260743) (lf 7231916401692590342182) (lf 1597603)) (node (lf 8486322021408760414342) (lf 16912449564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866543) (lf 123159127523406) (lf 140200551866543) (lf 140200551866543)) (node (lf 1071983720075411622) (lf 6125039685380314759180) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112709673787531) (lf 3539315) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 16912449566) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9298194957620464107604) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 87970459942926) (lf 8523735087) (lf 8523735087))) (node (node (lf 954846693886673028) (lf 11543814188) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286613) (lf 123156980039726) (lf 33538930286613) (lf 33538930286613)) (node (lf 8043744303020015894674) (lf 124804636737558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66527500640313) (lf 7231979442191768993812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478020865789331144716) (lf 16912539772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 136901614280857) (lf 119858981978166) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558312547387064346) (lf 12349038648) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3227927) (lf 6936804518712649908250) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171591) (lf 3391829) (lf 7969840213335401267248) (lf 1171591)) (node (lf 15637749927) (lf 1035944469373550620) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 126458199326806) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 7010591487311040937996) (lf 893027) (lf 893027))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 95669054717996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 1022398488668962828) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723297968) (lf 7969840194643703595022) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1677910037) (lf 927840488345157684) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 9371954891426951331886) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112082825364) (lf 15234973722) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056411) (lf 84672461881366) (lf 2056411) (lf 2056411))) (node (node (lf 18144022470681) (lf 1117009263874179079) (lf 18144022470681) (lf 18144022470681)) (node (lf 105016045559963) (lf 9298122883533751631926) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114554583) (lf 12751495230) (lf 17114554583) (lf 17114554583)) (node (lf 3195173) (lf 118757591285786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3359067) (lf 12348686392) (lf 1253509)) (node (lf 12550774955) (lf 837764092583575582) (lf 12550774955) (lf 12550774955)) (node (lf 8412670172896167501956) (lf 136354743648356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958115) (lf 5682263785514463297550) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 1089564) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 123156845821996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1022405085873045518) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056403) (lf 7010456383720266088468) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 12482723845) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 1022408385884373028) (lf 14430036119) (lf 14430036119)) (node (lf 8523849849) (lf 91269531746326) (lf 8523849849) (lf 8523849849))) (node (node (lf 2885984291) (lf 116553869934620) (lf 2885984291) (lf 2885984291)) (node (lf 33539064438813) (lf 126456320278586) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101264032) (lf 127558583386192) (lf 15101264032) (lf 15101264032)) (node (lf 3244337) (lf 7010609512704666730528) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 7969786163542802956324) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1116994970222805020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148511) (lf 116561923440716) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062975421309026468) (lf 81373255860236) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11476787339) (lf 3391851) (lf 118760544075846) (lf 11476787339)) (node (lf 103915728511147) (lf 1116994970222805022) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 9371954907919625748556) (lf 5436416069) (lf 5436416069)) (node (lf 1941677) (lf 7969687072256372719630) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 245767) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9297978763947629002798) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1022420479438716948) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 96766955749396) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 15301640197) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136297) (lf 9371972909123995729972) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762026697) (lf 1022418282294476848) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 6789122479731647971354) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3457357) (lf 7231952430489609371686) (lf 172037)) (node (lf 2751782949) (lf 1026932871938015260) (lf 2751782949) (lf 2751782949)) (node (lf 139650796044470) (lf 138552290541646) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638257893) (lf 720652911562194956) (lf 15638257893) (lf 15638257893))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 1144026463994478622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 9372062999808240975958) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 8560027918612425900046) (lf 1958095) (lf 1958095))) (node (node (lf 1237015) (lf 810743599364210734) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 1044959918186889238) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712007864) (lf 108861583835156) (lf 16712007864) (lf 16712007864))) (node (node (lf 34636831121435) (lf 17046757502) (lf 34636831121435) (lf 34636831121435)) (node (lf 1116994424628641944) (lf 136351656640566) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14698569931) (lf 1022424880169648188) (lf 14698569931) (lf 14698569931)) (node (lf 3490077) (lf 7010609509406131847194) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204805) (lf 3539285) (lf 11811815472) (lf 204805)) (node (lf 12416589993) (lf 1008926169741606940) (lf 12416589993) (lf 12416589993)) (node (lf 55531042086981) (lf 123159932829786) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007727) (lf 7969840193544191967244) (lf 1007727) (lf 1007727))) (node (node (lf 927837190414786694) (lf 3244417) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524477583) (lf 6862999537914772619308) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531337228) (lf 1022408384273760268) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974965) (lf 104463134605326) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 1026919680013271092) (lf 2214797333) (lf 2214797333)) (node (lf 846776247694688404) (lf 100067638165556) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106488855) (lf 1022413883174158368) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389500989) (lf 6936696430122569564182) (lf 8389500989) (lf 8389500989))) (node (node (lf 87046200935750735069642768) (lf 1135024762902249558) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911276715) (lf 9298167919530025418806) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159933796558) (lf 16845930564) (lf 123159933796558) (lf 123159933796558)) (node (lf 3309863) (lf 6936714450018637217824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3490139) (lf 882808886426894396) (lf 1384593)) (node (lf 11745452171) (lf 837765192095219742) (lf 11745452171) (lf 11745452171)) (node (lf 56630687948871) (lf 138553901154406) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 5682272792713718054926) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 113258757996572) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227708629008) (lf 138550008840236) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 13893198023) (lf 1130504671069667342) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 6051252713483388846100) (lf 1728691) (lf 1728691))) (node (node (lf 7969822190145161576596) (lf 13690830853) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957911) (lf 138550545711156) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 1130507971080994852) (lf 66526426882133) (lf 66526426882133)) (node (lf 1729451534465302624) (lf 6936804516513626652694) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 12013854883) (lf 11543085084) (lf 12013854883) (lf 12013854883)) (node (lf 68723570810925) (lf 8043699252721969889338) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 15571116136) (lf 811043) (lf 811043)) (node (lf 3473717) (lf 103364830920736) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 101166076067876) (lf 1138823)) (node (lf 56628540203047) (lf 13825064988) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705567) (lf 125358016593996) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 82472767504396) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3539307) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 13825064990) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047094345) (lf 9298185947122674466894) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 6493974567954688507918) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004497941) (lf 117656804573214) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 9150422825756193669166) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 15234924564) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 15436128358) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511308765289750265880) (lf 7896044233139708969014) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843240136) (lf 1130506872911527992) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3244303) (lf 7305631313796454940698) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3440975) (lf 103365233573926) (lf 1220741)) (node (lf 3288670245) (lf 1008919572671741980) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 123159530176596) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 7010501415318493364236) (lf 16712016101) (lf 16712016101))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 1008926169741606942) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 9372081016405773746266) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 7305703364793423233038) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 963865986695086126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 8043699246124900122670) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486509076) (lf 1022418280818081818) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136904768684216) (lf 5903651740395191353366) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 17044242358287) (lf 1008919575289135182) (lf 17044242358287) (lf 17044242358287)) (node (lf 32439015923739) (lf 8043699250522946633782) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 138001326407740) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490079) (lf 103364428267546) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598057) (lf 3473751) (lf 7969840217733447778360) (lf 598057)) (node (lf 3154485291) (lf 1117015860944044060) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182403) (lf 138553095848026) (lf 125908377182403) (lf 125908377182403)) (node (lf 811051) (lf 8560145011103226118156) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 139647037456389) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 7527091331768779194412) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713499443340) (lf 124803965648908) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 12214919222) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 102266661453876) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384979) (lf 1130507970812559392) (lf 14564384979) (lf 14564384979)) (node (lf 16980590780) (lf 720658409120333846) (lf 16980590780) (lf 16980590780))) (node (node (lf 10805772432) (lf 1135026961925505114) (lf 10805772432) (lf 10805772432)) (node (lf 9224227824150620029082) (lf 9372080996614564446262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652608213198) (lf 1130522267014070342) (lf 139652608213198) (lf 139652608213198)) (node (lf 3457325) (lf 7010555469509138186272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3514795) (lf 12617121852) (lf 1646761)) (node (lf 1417261) (lf 1008901980485435422) (lf 1417261) (lf 1417261)) (node (lf 127007486173379) (lf 139654889193596) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 6936651389728249266190) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 123154362794012) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 8486421102795223040044) (lf 11879686313) (lf 11879686313)) (node (lf 16040714383) (lf 124804099866638) (lf 16040714383) (lf 16040714383)) (node (lf 8121131093) (lf 7010483405318030360596) (lf 8121131093) (lf 8121131093))) (node (node (lf 50029725442067) (lf 13825531982) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841255) (lf 8412634130898297126964) (lf 105015642841255) (lf 105015642841255)) (node (lf 103972048137830297584074776) (lf 1044959919126413348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326211) (lf 7010609507207108591638) (lf 3326211) (lf 3326211))) (node (node (lf 55528894308389) (lf 11677319196) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 9150548933142830039098) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 6051171644292049518604) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 104464342564896) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3227961) (lf 8560262115688654241824) (lf 548869)) (node (lf 125906229436579) (lf 12214255644) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 9150566947541339553850) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 639588118269378572) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3359079) (lf 12751339582) (lf 1812062219)) (node (lf 33538124849165) (lf 12214255646) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489772093574) (lf 8486457149184428113996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 5903651735997144842254) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 95666571690014) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 7527082325669036064814) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1044959917650018318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 8560009907512451268628) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868939) (lf 14362386518) (lf 120409073868939) (lf 120409073868939)) (node (lf 828762948696850582) (lf 8412670159695316156468) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136904298930391) (lf 1130507971215212582) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 104463671476246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3293509) (lf 103365099356196) (lf 1597579)) (node (lf 127005875364007) (lf 15301640220) (lf 127005875364007) (lf 127005875364007)) (node (lf 11732696719070564040734) (lf 116562057658446) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1071984270166999206) (lf 7969687071156861091852) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812916909) (lf 15301640222) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 8486511196778003169364) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 7305631307199385174030) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283283) (lf 783720902088310828) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286643) (lf 116559910174766) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134419) (lf 1130506870629826582) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 7969840197942238478356) (lf 8121032793) (lf 8121032793))) (node (node (lf 10477894764999764770828) (lf 16644104312) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136901614297257) (lf 113261912113206) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187708924056) (lf 972878682836893752) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3293461) (lf 90170288537626) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3260753) (lf 118758396592166) (lf 188423)) (node (lf 11342766245) (lf 981901273039798300) (lf 11342766245) (lf 11342766245)) (node (lf 14161600707) (lf 119861129461846) (lf 14161600707) (lf 14161600707)) (node (lf 16712016041) (lf 792710505600253964) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1135043453861691422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8043708269824413548682) (lf 9372081021903331885156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906709681) (lf 101164599672846) (lf 15906709681) (lf 15906709681))) (node (node (lf 963870386017198214) (lf 12080685108) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447589) (lf 8043744282121173909550) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761551708356) (lf 137999044706330) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007675) (lf 7305604289999667413014) (lf 1007675) (lf 1007675))) (node (node (lf 10551816850933027094542) (lf 1008922873824018516) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 94905178124557991190806554) (lf 9298113876334496874550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 124807321092158) (lf 17114603735) (lf 17114603735)) (node (lf 3277089) (lf 107762474844186) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384583) (lf 3277145) (lf 107764488110136) (lf 1384583)) (node (lf 90067113590792198824411146) (lf 1135043453861691420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 138553498501216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056429) (lf 8560262104693537964044) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 100064484048924) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 112161729380396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 1022399588314824718) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 5903651739295679725588) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 1035927978913873974) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 15235022880) (lf 14430134471) (lf 14430134471)) (node (lf 14093884496544902529086) (lf 6936723451720333836310) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108083344) (lf 1135033558995271782) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 138003205521488) (lf 6510223393) (lf 6510223393)) (node (lf 3506479) (lf 828750297735561248) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7010510435711887654948) (lf 286739)) (node (lf 6641602578041397330052) (lf 12482723868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 138551150149804) (lf 9372062984415078187066) (lf 138551150149804) (lf 138551150149804)) (node (lf 1062977070778040516) (lf 6936642381429482881036) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11476770955) (lf 3506535) (lf 108864805060676) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 12482723870) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416071) (lf 8412697194487219961932) (lf 5436416071) (lf 5436416071)) (node (lf 1941733) (lf 7010456380421731205134) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 102263641554974) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 100067235512366) (lf 3691405331) (lf 3691405331)) (node (lf 12396644407632368042000) (lf 1022407285298987028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147479) (lf 90169885884436) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946186) (lf 14630838362) (lf 119859250946186) (lf 119859250946186)) (node (lf 31339772813353) (lf 8486484157588052852788) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 137999850012710) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260681) (lf 10066984982) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 96768163708966) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 17046683676) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551833775) (lf 125358150811726) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 6493974566855176880140) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 17046683678) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 9372062998708729348180) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 6125057700878335901710) (lf 7449731119) (lf 7449731119))) (node (node (lf 7822230218758660702340) (lf 11543830572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 125356003328046) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 137998776270870) (lf 1744981) (lf 1744981)) (node (lf 113643491687329514818043960) (lf 104463537258516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478020867438799912972) (lf 17046683653) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 833265998702641304) (lf 123157516910646) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1558312547386998810) (lf 16845832248) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3277079) (lf 7010591495007622332442) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3424597) (lf 103365904662576) (lf 1237127)) (node (lf 11879653541) (lf 1117009263874179100) (lf 11879653541) (lf 11879653541)) (node (lf 46734412128323) (lf 136353804124246) (lf 46734412128323) (lf 46734412128323)) (node (lf 893003) (lf 7969822179145682452492) (lf 893003) (lf 893003))) (node (node (lf 783705509597364358) (lf 3473791) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155307) (lf 7527055302971760164908) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124497688531386436) (lf 1022401787203895308) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15973843120) (lf 103363622961166) (lf 15973843120) (lf 15973843120))) (node (node (lf 2214797335) (lf 954862085975212084) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571364) (lf 9298276001523035996206) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118761551593620) (lf 16845586458) (lf 118761551593620) (lf 118761551593620)) (node (lf 2056379) (lf 6125039690877872898070) (lf 2056379) (lf 2056379))) (node (node (lf 18144022470673) (lf 1135023663390621780) (lf 18144022470673) (lf 18144022470673)) (node (lf 103916399648939) (lf 9371909859828724056118) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114554575) (lf 1044959920871243838) (lf 17114554575) (lf 17114554575)) (node (lf 3227941) (lf 8560262112390119358490) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3391835) (lf 118759604551736) (lf 1384581)) (node (lf 11611234443) (lf 11543085086) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 138553766936676) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 5903624714399380570126) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 1105948) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551622) (lf 1130491476929937422) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056371) (lf 7231817312605183361044) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 12483338298) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 125356405981236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 972895731106496662) (lf 1022418281489170468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523849825) (lf 6936768487716607623190) (lf 8523849825) (lf 8523849825))) (node (node (lf 11208532131) (lf 123151745007644) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 14496325720) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7231970441589584003104) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 96768029491236) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1135009369000722460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705591) (lf 117661435084876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3441003) (lf 14496235600) (lf 13624270987)) (node (lf 97318390292621) (lf 1135009369000722462) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 9150611993433217990732) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 84671925010446) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 1105950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 102266258800686) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1022421578950361108) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6936804515414115024916) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477275) (lf 15301910628) (lf 33537319477275) (lf 33537319477275)) (node (lf 66524279136281) (lf 9372062981116543303732) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762026649) (lf 15235153968) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244301) (lf 6936696432321592819738) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3490125) (lf 101166210285606) (lf 303109)) (node (lf 3288670247) (lf 1035940071326973980) (lf 3288670247) (lf 3288670247)) (node (lf 139650796044462) (lf 139651802185806) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835916005) (lf 7969714092754625363980) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 1008922871206674462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 9298167939321234718810) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 6936723447322287325198) (lf 1958063) (lf 1958063))) (node (node (lf 47832447049751) (lf 11678031918) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 139649654702126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544182333624451366932) (lf 1022405086678351898) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16711876792) (lf 972858889278717972) (lf 16711876792) (lf 16711876792))) (node (node (lf 18144022421519) (lf 1008918473160097799) (lf 18144022421519) (lf 18144022421519)) (node (lf 1116994424494424216) (lf 138550679928886) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14698569883) (lf 1022425979681292348) (lf 14698569883) (lf 14698569883)) (node (lf 3522845) (lf 7305757414586021543962) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598021) (lf 3359063) (lf 118759067680816) (lf 598021)) (node (lf 15637815465) (lf 1144034160575987740) (lf 15637815465) (lf 15637815465)) (node (lf 97926090784102505085681668) (lf 125358956118106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 103363488743436) (lf 909387) (lf 909387))) (node (node (lf 927837190347636870) (lf 3309953) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015240155279) (lf 98967589650476) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 1022418279878557708) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 107761669537806) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 1035926879402246196) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163456660) (lf 8043600170231632674868) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12618104419557713788998) (lf 1022418281220735008) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347516) (lf 7010483406417541988374) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10625756950164884652056) (lf 1144031962157006934) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105015911276699) (lf 9371954895824997842998) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010899158) (lf 124807857963078) (lf 139653010899158) (lf 139653010899158)) (node (lf 3309867) (lf 7010501426313609642016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1646737) (lf 3539291) (lf 107764756545596) (lf 1646737)) (node (lf 12550758563) (lf 11677319198) (lf 12550758563) (lf 12550758563)) (node (lf 98530627489893313900199942) (lf 139653412798566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 5903633721598635327502) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 116557292929052) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 139649520484396) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 1022420479036063758) (lf 13893197967) (lf 13893197967)) (node (lf 137454121795762) (lf 6125039689778361270292) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1269787) (lf 13691297868) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1022425978070679588) (lf 66526963769431) (lf 66526963769431)) (node (lf 211114689232992) (lf 7010591492808599076886) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 8338730055520019054755) (lf 918828887084204060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810909) (lf 8412634134196832010298) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876195) (lf 5460875833932270125068) (lf 1876195) (lf 1876195)) (node (lf 3359031) (lf 7231979448788838760480) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7010609514903689986084) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 14227767324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638307647519) (lf 126457528238156) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563297027211302) (lf 5903651734897633214476) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 14227767326) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159881) (lf 9298194954321929224270) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 6789122473134578204686) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 119855827861534) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 9297996778346138517550) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1044959918052671508) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8560117993903508357140) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 15436144742) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308765289616048152) (lf 9150422830154240180278) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8265118743802991411352) (lf 1130512370469748792) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260687) (lf 720660608143589402) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3457359) (lf 7231979452087373643814) (lf 1351813)) (node (lf 3825541157) (lf 1026933971449659420) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 125358553464916) (lf 13356277955) (lf 13356277955)) (node (lf 15638241481) (lf 7969732107153134878732) (lf 15638241481) (lf 15638241481))) (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994343) (lf 1117012562409111582) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698537163) (lf 9371972933313251541088) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 96766553096206) (lf 17114718415) (lf 17114718415))) (node (node (lf 118209782145171) (lf 981880385204600878) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 8486421103894734667822) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 1022420479841370138) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056315) (lf 6789095455934860443670) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870935) (lf 1135020364855738446) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665770) (lf 8486421108292781178934) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288663) (lf 1022435875286089788) (lf 15101288663) (lf 15101288663)) (node (lf 3522847) (lf 7231979445490303877146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3490135) (lf 103366441533496) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 1117018059967332380) (lf 3020251171) (lf 3020251171)) (node (lf 125907840344261) (lf 139652607492186) (lf 125907840344261) (lf 125907840344261)) (node (lf 614443) (lf 107761535320076) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 8925724700) (lf 3288473615) (lf 3288473615)) (node (lf 131404458746023) (lf 8043600165833586163756) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062962225558880396) (lf 137998105182220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 5903633724897170210836) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 927841587856785462) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 9297996781644673400884) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 124805307826208) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063164) (lf 7969714098252183502870) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 123156108083344) (lf 1026943869403299936) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150619963546) (lf 112162668904506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 15235334214) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 792721500716531744) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7379454317793767374980) (lf 3375461) (lf 118759872987196) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 1116988373152940062) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 7896134317226884448332) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023323630321834) (lf 7010438366023221690382) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 125353386082332) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8043744281021662281772) (lf 11879686289) (lf 11879686289)) (node (lf 1071970524325265550) (lf 137998239399950) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566565) (lf 7231844334202947633172) (lf 8389566565) (lf 8389566565))) (node (node (lf 50029725442059) (lf 14227767301) (lf 50029725442059) (lf 50029725442059)) (node (lf 105015642841239) (lf 9298077846437966217268) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048137830297449857048) (lf 1022413883576811558) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3416479) (lf 846759198686937110) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 12080021532) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 9298122885732774887482) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 6124958620587021942796) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 8560145022098342395936) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p32887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e905874f17d5482e63783f1144d276e226853493b3276c4ec807ea3e7212c29c4999a4161cd431c86450c8e1cdc8f98c6f07ca1cfc337874f241a1dbc630899717d631ac2c8859b0d4a1c4c61f89990e021b3c17d82ff165e47d420d92118eae1fa43b3520d8e9631c2905d1f30e9619bc8fd82590c8a18e490586cf241a31c2907c21d24114836177873f0e9e265c5f58c6b13321a9438982fb05fe2cbc203826508360e948aa821d1761482e3a7920aa4131d2c3a784332411482e1d68408a41308bc6c35207a1761fe24ccc99900fd48162bf878f80be1e3c43351ffa3fe1e32901c49b02ba178c2bf850f240321948ffc8af108947f617f807ea3f719bc364511d8cf619bc88e807f009a0bb23e7c8af0f9d47ce375866f0e9e18f48f986cb0c220a7c20351f9919e476c8e3487582e601fa0c7c7150a2e16b443a887d102a23441e186590ecd06360c78023031947de152840aa3eb31bc3458aeea3e71bac31e8735068e18428f8c26107de0f0a8f7c6b705d116ce1e188170b6547b62918447090147ae1c58383021a05940a151e9847a08028f3c447087e151a8f2c321063e12ea8c7c74b0d82463a40bc817103e21da8f1c74b0d721daa8e4c71d23911d663a68758a3c31d243ac485b9166216a8efc87d1081477640f8816a3b7228444651658cc2459440951638e8e105c8b151d98e8e0c2c20a83bea3af11fc31251d5a1aa22e28e9c74f0eb547468ba867ea2d717cc8b551cf844e0b9a8e6c0f301a1472e33a86f10b79472609b836ea38f11d430d51c584aa0eda8e1cf2f03423ff28e0c4b509b546fe254807ea2f312e428e85bca1471d3c84f83e121460c7c1909178a37b1e3c02f509f8e9e19f413b8279213d46ee4578806912b225445e883aa37321a4405c879101546de28b8558a36b188c32451b38d261b228d8c6b70d9d226644c8660a35f1a548d6c4bf232946ae35b82e4917714a4017477f8efe22ea8d4c69509c1469e139867ea327464c42d51a58dea15228d1c8c910d946863a78279030e0f828cfc07700f6077a8cec47f03c521ee35a91248f071e0c43d514d80be45341cf519b821a05222d0c5730ab116762ce807b0b41466628f8521005d465e12b8300a32b1ad433f519391662332260c4c1097a00ba30fc5f30c3d464625a9170a31f10b43b5518d885e1daa8c5c24d048e18428c4c5f90bfa08aa3c3c787112619828c3c757230b198445c88c91125460e12482d3060146063c18874a2ff164c03f517d917a21ba8bcc4c522f145ee04d818522f3130c01744bb897612dc01751778056062a224c09b08920454017516fa2de23328bac5fb0bfa00ba8b9c8c1106b228441a51718d4244928abc5f70d3644923f4d157118d1e163c287e88fc718743f1916f9166222a8b6c265058d0ece1d98660a2d711d430f5169911a228442e51558ece455416351678cc221cc8b2c8a11131458e18583bea2c3099418583c6a2bf144c2ab515d8b5613448adc86d119220c28acc86d22af232445c47e591421f928aac7e51142233a8a9c2290d7a08b28a8c03b228604aa8a7c39d00be4536404878f913e1e3a8a5c43f0905452601f824703de084a8a3c0f903cd4516028824905a608a2058c03b054a02c23e1c8b70f85450e08581090ded450618983daa27f1adc05c80b10d26024413a867ea27b0c441c2513b807a0c4418e812aa273157437b5137807a05ac03f51358c461294886513383de0842898c053088a12d4240512f80a209a4135822aa25b17dc2fd8466a25713d42228480a24f449c8948485087e136a894c4a109b5449e27a909ca24b1d3c136867ea2471aec890c4b50cfd447e00680010a62115a886c05122194476028824b00fd446e083812aa233090c1cc51178312062c1ec91158b7219fa889c10702d604aa888c2690d42443e25c867ea21b08b40168484a217159c37b510982de0772883c053094a01fa882c51d0315440e2fc91018e961bda87fc2ab21ed43f61a383aea1f70f340c450f981ea077287bc03b01611f3645b87cca1e3014487850f3848e43ca87ac16f03c943ce02881ef045943c6116801900fd20a645a88288f77203c45e87baa1df1d0487585af078221b436d90ed8f0e22e43ab50eb8e82203440a87870f0622e443a85ad0b5e1b643278756a1d3106406081c4a1cf07fc1f98780a1cb1d2434b875aa1c71d0c38b84230ecd4386870875711721e1c40688a3077e197437450e18c9a194437483bf21bf229c4598810a1bb041409850c78e8610748638833a17a1d9a3c0c4550e0a02942f8860711021e043ed883321b742e432f84d2a1b301cc2cf50d7906e19843c1889aa1ab232440650b98d1a42e2869c20d056942d62f887070d0e42d2868c31306a9433e2fb860ea19b1eb4457879ca19707e4177828aa1931d3425c85bc8ebf1d2434e875ea18f1d0c20e817907da09841e150c5894e1cca861c183078d430610690bf8bee118c30a50bd919642ee45e880ea173029414750b7860e0efa85ac1ff0c0d42ce33088cb076722f444a43b1876601e41d850b186160f12857c319063e08b2856c745215714542d550a98e8a060c1e150a79192231a852c78311a1428e2de86f507c1428605281aaa13f16f4294852b005d078e2fc86bd044e18b20f0c1e100e6078a84ec4450911426e257847509dd) (ReplayFast.packedGroup 6 0x1d2c02e81d981e633a403f405d81d6179c4cc85f123f625a437f84e903ae34ac0ad86830c7218bc38f850b03b21f143e387c9115e227c43c8807108e235c286877700ba123c24a839d0c061c5c43f88c9110e2aa43d4c6a50c35142e2f3920d133247ec4b4883303ae191c677807f241a26642f891fb12d219bc367883309d2075c39886390c5e1d343a5873f0cf21d3c03982ff05f6102c67885870b22142c015848509fe1772285c6ef0e9e050c096835122aa349c0db8cf883af13a490691fb0c8e19bc367899912d220cc4b086390c5e17fc2f8874b0e7e19e43a787370a16075c07982fb0bda33c2285c5e70bca379a0ebc07f07520eb40b2814b226e1c7c2858de71a3634bc07f896701ba33fc6858d831b9206e43d481d69b071d2c3a782d70865342e3a781a1081236f23d4c0470e9e1f043e488b510f21ea446b813b02721ddc2aa84171bb213ec5f0496782ca34bc02383a90296259c6e481b903b21f0445a87a9027604e42a8855506ca37648868d8e8a1701fc1d68165029644dc3a6874f01d6259c2858847113e1f1c0ed8409031a360c0d081971a15142e286850b0936123c24a84c91bba374421f84669b0703ac6e08d271b66126c0dc850d03b2211c44f87c692cf1d2c3a789668f1b22bc3c6805e9ac314348ff805e9a571cc46d74d05837633d653b841b151d33c65968c2d18d2318c5f4841b1ab933be3a6874b19d316342cd85d699bf1d343a585d69377220445988be92e70b4c11544e9a41a47ec32389690cde1b3c4cc883309d2139c31c848712c21d343a585610bda17624b3c437086a0bec1d4807e92c3485c497873689d313a44b0486590c613ae45a87a889d348348fd86470cde1b3c4cc8969106617c43418de109d21cdc49786ed0e9e1c7c2a8856f02ca01fc06c82ff01ee03cc2758de71ac2337c248815d0bca15f443288af0f8a259c0d1840b1b79259e90691fb0c8e19bc367899912d220cc49781db1ac113ae2768d0489d3191c3a6873f0e9e485c4b085870b1a160c03f80f305f637ac27684eb09d233bc2f38be9187a2cb462a90ad04ca459a4b2c59b00fd258e8ed887292c3139c3a6874b0bb924be0b790aa906719bc36786ff0d0618e431785f10e7e1bb433c804f009a014c27f883307ca24bc398856f12fa267c35389890e32471c876888692bf1a9c38d91c711120d8c452c8bd114a1ba2497c679009a19bc02984ff00a2013c3a6874b0dde1cdc1c3892f12be34bc6748d2b09da25f24afc679009a19bc02984ff12fa257c028804d12c20d7c6c784ed19e125866d184ed19e9257e02980511b3e0d7c6c5492f8ae225ac4b1896712be1a944b2858712c2145c23a8972906719e4026866f00a613fc028804f0c721bbc4198387125e36f46ce8cf91b0636e4693835f09da257a497c04f0dde01441c389bb07de267c49782f71b0d26ee3a78970906718e43a78731137625c402883ef133e20cc17b892e93771bb402780530ade19e4026866f09fe36f46e08cf91b72349c2768555137545568aa8ae107d62b5a8aac3ef07ea2d724dfc1d5137e1eb23d1c8b70f45447622a8c1aa20f1f140ed496592ca1dbc4b54dd581fe04ea4b4c66f12d21b3a6bac16702813466179839d0f8746ec3f647958f861e523fdc8b30ff5279e3a7840a93ab1c1c453c8b3114e1ba24e7c8af10c91e6645a8798937f22bc3e24969a3f618e4323862f133248343a789690e6e273c4df806500e60eb40b581650752279c4ea82f7241231d459a821d176d27563a789e70bfe0c0410b89d518e9279e5f88417176d27563a784071a320b5c2f8873f0dda19e433789e71aba27546284d199aea34646d9833116e9279e38986a513ce15ba6aec7130d4a13fc4f3c46f0ece45bc30d49d58e261a943b388cf114222348e38c34937f191c31c8737139e18bc2f8873f0dda19e43378d5d05f6447403f910708220b5c02789e70ade13fc3528713137e27526aec6470c721cdc4e7874f1aba0e945f889ad243231d45db841b241d35766ae92149ae7476c4094d5d8bfe1d3c17f821717e21d3c2038af516ea0f9c0ff8d72939f1d2c63e49738e32155c8b4861a92d31d2c63e91fb0e6218e4323862f133217c490689690b36161c2c88c51139e1c5439f86790cde1d3c026805100a625cc4f38d5d09fe1a944dfc76723f226fa4e7c6790bfe01fc07b84e108da273a65bc84313bb22dc3ca49cf9886308c22a8dd492d31d343a78969196e30244ee89ce92d3319c8fd86390e9e19bc33c86ef0e7e26642f8862f0e6225a45f889cfa3f6483432392170e621bbc8aa89cf082e106c90c8167070a2eda90cc07f05f62cd28aad20d23f6191c90c821905de18e43a6874b0e7e19e4337841105a6175c2c6856100fe03cc27f8c35166a31d435582650e26455290cc647242e1cc43a6874b0e9e35744e785d70b1a01fc17d8436a42f05c4855c0f900fd35763778411082e0e0c5db49cf9b92179c6ae4969809e0134028805312e6279c1c384ff0d4a1c4c4b489bf082e12cc3b388cf1196228445e888d10de471c4ea85832156273a90ac9ad00fd20ce3a589b50e261a943a789710e7e24e420d82651b0e0e944a583eb060e20cc1df4d878e9626d43a789711272106c219895d043a361a4ccc66f1332484e31e86c8a41b19bc905c6450d91266690589991b89)) (q (ReplayFast.packedGroup 6 0x1d044cb893712de1a0c1f58757117223244068d5d0822106c6a3480f896642b230cc06100de00c48c485f900d600ec01f8937133a18644a38cf91b260ff44ad8301125a08746bf8cd5050635b230cc0310bf2267449b806100de4624036803d007e0c9430c895b075e08746c08d11065e35b230cc06100de00c48c4806b00ba18646c1873b136224dc4768db919b518664d580410c1e265c37f80310bf2267402e8db30c311ff60cc8d36806326ac020860f007a018400c803f00de01740188d2b0ec236744cb893712de251c2f886ad04ca106c67c822912b610cc46d87170616267410e903f201e180430e8889111a22f4450880f0ffa458c1b383e5071a0d5a6cecd2b0e8201043078997126e251c34186ff0d5a33e46c9895b07ca1c5c21092109b2700f401f90d09a5734ac6c9806100de0064695822911b61d04020860f007a00fc4cb8937136226744a385f10d061bfc359888b0d520c4c1aa83e507fa0f2c496867f04ba12b48c34d2b99f2251a018c061003201bc018822911b634ac036832500de0ebc0308019045200f401f893712b62674210821d1b3a40cc788832f201d36763b084389a5701bc018804100da01ac01d80150036017469589b10d66222c0f286cf0b86172418084e5098e44942184d2b806201746958d93936210c44454d5d84ca42da695c06100de0064018822911b60c944d580410c1e01b400b803f00ba265c49b89b112b62674359888b043a0504695892d07ea07fc207900c9a57244c01e803b007e09b489282b9079a23b4695899103a23e4c71681991ded34ae03080710b8e17244c3912b12f604dc23a8f6a91b718e440340319aba01043078031132d1f6e423821905de0b1a018c9ab064a01ac037805d00620c044238619080e00f401d803f125a0fd40ff8fd51c763c240cf88ec8c3301ac03783010d0617c4381832506321cec4d8892d07ea07fc49b899d0d5a09743898619082234ac33986cb0c5e181443f8881119222cc44387db0c3a0afc14546198d061d0430c48838d6a1b3a30cc99d0e2624dc356806f00c2006411585f100d6005406789130c3218bc3028daf10fd18664ce8061003600fc03886cb0d6a25ec24180c10c31211e31c883d8d621b2a39dc42b111500c64d5805d108e1cec018883d126e106c4b7483d8d061c0c3a08d9c806301746a3805d1356211c39d86830be20d64381874100d600c400a80610e3e104446d893712de0fac1328307019e0efc41e880d119221fc3f886070c0a0ccc19b849902ae09148a7473b807600fc13682b90e76351c49b88ed1b72220a6a3c88b1361220e01e803b007e351a39dc3e50d0617c43818741082210ac4d8876f126e26443568757118222fc45c88a11166232444187f3118e18143b386e10e2a0ccc4c3838d0b0e18bc39d484793561a0c381874100ba211c44589b1126e364c4b783eb04ca0c1c20d8d8e9b271a0c3a0803b007e0c6413683e307b60ad40bb83e511da364c3629125095a1d5c45c86f7119214442dd886d0b6226326c9c9371b2636e62128912907f228441f4d93807a00ec6c986011e6239740cf8ffe9b2700f401d80411e5a3fdc0cf8e58908f211c31c899d082226ac34187030e8224dc6d98d9312dd36ce49b86a908221a0c3a0803b007e09b421582b913620f9438992109b5f232446387669b47367c71881991f2d367e0c9819f1c45345e1bb8734908f10444d586830e061d0402e8d171b3a00ec01f831904da10ac15c83cd11da211c08f89810e661bdc2c885830a3a175a423c03d108e3c1c0ca8ef29a2f10444d586830e061d0468b8d9d92de24dc6c9c3eb04ca0c1c6c7c3bf1ab743b44064d178c0200ec01f826d08560ae41e689b111da345c08f89810e6616442854d17807a01044238eff032a3bba66dc03d0076345c66d819f1ab5362e035803d007e0c4c884835286470c8c37b4d878e8e099420983be9b070c6488483829abb01b403581dc9a8f3c2c7eb819f1c7934be18c84291a57103c1ed4d27807600fc17b82690569346e145888111661f6a685c6730d9d34163f2881299ff437c3744cf9807a00fc678c31119e11f8e354871b043a1f8c16547df91921f7a678c3a506a533be0ff8d7099d308d46c9499985a20b5c1f146199d5e3ad430c8eb292d31ad4364496785ee103a46bc6b704e610a4176489380d601bc180483d907a00ec01f8dfd01c63a6241ec03b007e20f2445c6b30ed5211e01e803b0082385c3008e12907b037406d8e2a906700fc020900b2072180481a48078d62189a3e4c5870e65183e2fb860e8f8f222c459883c8e7f0c641c1460f8c7a183a285c76f13210eee450888280bb017401d804123f618e431789990cf2137c4d586ff0d0600f402085f10e9a1d2c39f86ed0e9e26344d8896f133a25dc35284b10ede26440eb898108aa1454301887f11022324459886d112622fc2d8866107761d5a0ebc5910a95017602e91fb0c8e26644b4883303ad13a63a5874f05ae10da0ecc4231731075e906866f0d9e25846b4405d89d226648fd8969106619bc36786470be248340eb805d0a161d343a581d919fe33bc0db81b31a5e351c2b1810d0285142e31c86470c5e1d2c39f86790cde1d3c54e8aaf15521dbc552859b00fe03cc17d8cff1a0a357202ed20d133247ec4b4866f0d9e20cc0eb86470e9a) (q (ReplayFast.packedGroup 6 0x4f209dc047027504e602381388187011406140c7808a031a062c0450189032602280c8843f012410f4125806a0492091c035024521f63a390b088ef012c23b461d8be61872426c8bd10991f5e46487d690af2324443482d9192215a3fbc8c90fed1ee646487b8904b227c41247d3913e1f4a3cfc89f0f3d20ae44f882c8ef722bc3bd4823915e208a3e8c8af0fa11eb645787ac903f22bc4154801903e20023dfc81f0f7d1ede40f87b690bf21f442f485390fa214a41bc87d106d1ef643e87bc8f6b21f43da48819142226243cc8b311611fce45987f2909f22cc427486b9166220240ec81d10d5212640e8848905f2074417426790f2099a40cc87910311fbe43c87ee8fab21e43ea4779916e1de2410c8b71041206e45a881a8dd322b4374489b91561ba244bc8a90dd11f5e45186e88cc322743304793913619823c8c8970cc1099e3eb826680bf1e4c02f478b8f22017a3c4c78b00bd1df63c4805e80271df4009477b8ef6004a3bcc779002542be22a86850e0a134c04f82b903f2181a437c8cb117a21bc2d843bf8e8e0efa1e3c747078d0f063a383c0878b1d1c1e247578e821d5a3b3c7430ecd16be3a285ae8b571d142d545ad8e8a16b22d8c7450b6118162f886048c0f17c430350ab8d1a439a752c0531d493a660268e989bbb1a546ee4d75809e35d2445c74b111542a602691cc900f17e440350a58d26220a30cc6930c3101763a4805ca13b014c8f6507b80a2454a058c0f7016140fe2fb918aa073014c8a55035809e466a819c74f22814066029912aa01f091c899500d807a444a805c24d22693ffe01e911a84530144114422b80a208aa116c051045908c60288230890b014c242448980a61222241c053090512060298480890f014c2434ff780a642723b5c74b0ed508be028822e842300fc1084ff180a242ba1f1c74f07c516f63a685bc8ebb1d243ae40b7807602da059c03b016507de2fe81f6889717ec2254131807a04c2096c03d025904ae01e812a81a7013406940d7809a035a316c5f90c593f5e01e90dc8287013c0a14145809e05120a4c04f0291051e027814681ab013406a40cf809a033a068c04d01a102d601d80b4817300ec05c412f807a04ba0a0c04f028104ce01e81328c2317dc30846138bee184a315c5f90c5518a62fc86288c4f17e431346258bf21892107c03f041d085e01f8216842700fc1094215807e0852233c04108cd1196020846488d701042354469808211a2236c04108d90f6e3a783da87bb1d3c1ee43df8e9e0f7a1f0c74f07c118562fb86148eb71d243ad4e3d8e8238f265ec74119793e6e3a691788c1f1a3c3074d278d2a349a7b5c74d23953d8e02891889eb301048964895912a1982798c18321d642a2796c80b07393c46076848f1ac13c2e06780951e0f025c33f4eff890a17ec22386f69def19dc13c82770dee14962928527005d3bce7798ff10bc23fca779c5e70bca41ea777c6770cea02748ba4eb5804614b2757c6a50c3921063a186ab09e21d9c85288409d4b11142414e99812e034272ec27308520ba272cc04d00a20b9a46dc5f9044e236a71ec7450e8e3022711c5f70c221cd41288db29c2f18f43994dfd8d0e07fc1454cbd8e8a1d0c65e4deb8d6a17e431c91d69bcf12bc28184f09bc3165c39b4ddd85fe220a1d3c3a9074d37662c187369ba325942f64dc99cb63cbc0cf8ffc9b8305c40f349658b3225926dec193033e38a26dcc16702ca1cda6d9c7330e6a05cc1d74daf8a3a1bda1d3c3a700fd367663a847518a1363e32383a70e69362e02780510715360e7528f59037a3e6a6c0cfa31ec206f47564d7f803a007c0c54d5b9e663f1c0cc8e5e9a8f2ab463381d1145934ae2ca873299b71ad49054cd58be61aa438d821d0c39231e0ab914e911b00f4020888c90db157c39b480d8be221fc3f88605066618bc2ddc38d0e6901862fc88da806326ac3a080410c1e01740188d2700c2265c4a3892d0d061bfc67c895b0b7625bc13083ef101a222c4d88d5b22c520361858d27125a0fbc13080410c1e265c37f86830e8210446c745bb99f2256c020860f132e1bfc34186b70e82463c6c989b107ca1d5c45c88c910da231c66a8d2b04e60c4c1f188ed19b619fc0bb86f7101a16ec4c64cdb9b16336a66ad18f1362244c87186a5133a17e466a4d2f9b463baa406c67f0dee12b428885b080c300c469386b713561d04020860f007a00ec01f83250e06265c496868307ea07fc030840712de3c2471d830704c234bc464880d078a06644764d2f8be221fc3ec8605051618bc17786ca80c300c40308d11a31e26c2030c3250062349c02e89ab125a0fd4020860f132e07fc688895b00c2103c01f901f1a57108c489406180da0c94037805d0062010430789971a4e24b40ff8d11075e256c035801700c200fc03881411a5617e46b78d2521e20d7c6b64d2b806201744d583250082183c4cb8d27125a07fc688801700da01840a0806f075e256c1fa806b007e01c466a90f1081e40647b1835f201934461398d271a5d1f7645087dc99ab1adc31c862705a6211a446c5910a9d186601d804109c900c64d587410082183c01e803f006217e43798619111a265c49b896f133a251c34186ff19f20d541a9895b07ca0e34209830b043a1c6c3ab83670ff622fa446c61913560104307805d0e06) (ReplayFast.packedGroup 6 0x19c427052bb8d424aea9a9c16f11314d461888382844301440b0810500fe08840a0534f8a7e1bda9a6d1db112d18263048466a6971834234534982261bda9a3c1f304250d161a2812aa68b450c09653438a8a04b29a0c10702590dd61ba86f6a67f0234059533d8132062a3d1c76d0ee2319a090c1210f4604ea99dc77318f9031e04180c6a673022c07780d0a66f1bcc1c35335849e084a999c25104214cc607c90f4a37f01048df4011a37a017c3d7882f027a004423b532f86163c2a996c16b06920eda995c16b06a94ca61bc8146a16f128485b532785420842992c3ed13fd4c8e99183e707d227d2991cae107e6283a990c2d701e60c02874c3f713e91eee20c826521d21eec1e1531f8e9e4b5a98ec16d02654bd618c92f4a6370c841f053198ae6047c2898538a62f03d405c531582c6051a3d5c0f101a91e8e3d187aaa62702340c553118126062a987c0ef01714c36212930b8d5a1d9a751c1bd1d454c261ff83130eb619ac1f05307823e0cd2982c30525094c0e1f1832102914c0618c8384a5ff09048de52958e024a5297ec3f9230d4bee2899292a30f1c048c352dd863210ac96e92dea5f30f7c339876aa5ef0c6421583dca55f1a1495752f588524bce13983e2a5e312c426952ef823e14ea296c1150a5a009c0c552ed8be2430a975cef707b54ba634f84010eb54b9e65b80a8a5cb04340a152e3860a0da2970c3a525954b7e215876aa5bb19cc1f152db87fe1d6a96cc69f0eb54b5e18c86f6a5ab178426752d380e604b2968c6bb08fe1892967c1ff0e0e1812966c3eb115d4b2e1888350a4bb49743ad48b58d8222d2386c70d114d4b2618d822aa58f1064132892ea58b19441e252c3874a1cda960c6510ead4afe18883a5069d4af613482b6a57709a433f52b983060f1295bc1ff06654ad628d86f6a56714542d652b18b221cca957c4550c0d4ab61068354a55712cc35784f2a5530f4437b52a7843a4722952c4c10cfd1ba640086e8a547030425782cd0cc31e1433052a19dee0f8294fc65b0b554a1e381868b250d4a764268858a537022c017529981821f8a0c7c181031d4836381920ca52f1aac87152958d121d5a949c1370aea1562948c68923114a3e09b84750ab54a360b08140a5170c4c1f05289841a1842943c3f50ead4a162f9871b114d4a0e18983dca1871abc861528184c20fbc8ec42c981821abc1644f85836206d47c2527f8fae22e293ec30b239149ee03e80790b4d49e606086af1bcd49de42f8558a4eb086431645a1826e1c7428985a0a4e704dc8db52718cba4822937c67d056d49b609b871d236d49ae25980c10d5e13c2934c30b0781499e87583c0a4cb059c0a35263896a1752930c24b045d497e03a807903bd4976331876aa4b71b043b551d1830e06141ec91d0a4b3146c2a447c382de0ed217ac7c305e9495e0bc83c0a4ab0c4c1a85253879a0632928c1630281493e106869b0c29493603985a6a49709841e152498d8619fa923c5130a6949161e68434a48709b41ed524186261bda91fc273087148f604a80d6a47709b4819523984ee48de13c9198a46b023c87b523382de01fa918c6f7245f110c232522d8e12229a8c9d1930ab1207e40f8844a4570eec301522988de155a913c62f0e65214622a86850e0a144c29a885110960eec41686030aae18bc2378624a43f18dc315c6250c56198c35e903f243e08a2912c51d0a8d488e0f9820ea4431d5c42988c2a43f07bc308521d887e120290dc6850ae61c1428984550a6a133c41a885090bf217c44d521984ea032c1745215849a08a2908c3e50eb5483e8a1833f025548361fb875688bf1a6422f90cea413460444d51bb88aa46ea901c093019d47fe08681650281477e12a83ae911f12cc28b8889111e45f48ef885f0b6213cc0de855aa3f7155c8fcc85b10e147c60b5812aa3db09cc1ed51eba31216ba8f4c3070781475e04980d6a39b450c09551cb8f161fbc17951c78c62439e34290e6a3774434858519b841a0d3a8c6c8cb231745f48585189a2b21d5a8c3c68b0ead45e622a85730a261c1429a4fcf9f621ca47e7479b8ef21e6a8b0c13d09d61df28aec46322a7146c2c08546a2a3024c854514f812603428a5c62f0ae21cf2850c1d1214145063018535227f214c44251358d32118c86748c98a062322896c265225944ce34b91e0a25b0fc43ab91d5078544ae41f8872a24f1a748f0511f8a2e446e25885aaa22712cc2d5510d8a6a43f64278870a1f704340a050f1896216ba876c78b0fde0bd2873c4550c0543863418756a1bf09941e350dd81e60352861c25d110142de21f8484a16312c4856480d8e0e20324afc5f312bd3c460258f108b671d1c2d9509b8e8a4572785c74121c13abe0268f0a9bab362c8f5418f8e8e063a6d7c16922a1367e01d913e8fc717cc3f14d5d81d6480a4ccc719238d25ce02991268f031a343c0492f8e8e430a464c6a7213522f62f98eae916f1d346d7473b8e961cea45ac74b231922ce3a78998916306846cf48af8e8e3572456c0471ba91ea62f987a8915701444b948a984aa24ba451c74723e1228601b91e8913f104c8b0489d892e447a44cc25121f9221e04690fa87871d1c1e146038be2180a090c0350241186e2f9861a840300dc10044578072115a22cc03908b102a601980a8814f00cc053413d808e)))) (q (q (ReplayFast.packedGroup 6 0x52c6013802b0a5206242de54af87d20f02a56c0f52957023487b54a98d26095c8df84da8d431a8487b84e4a94f1ac431254a58ada050aa51c16506f20502a50d1bd10ce15f2a4fc0eb220d52763478610a8bb1204a2e8484a69304549a440a78106029a85fc699217d029e06d80a685370a6c33f547d887a51f2a4dc07900ea07720eac1d5014d5266251807e810f021ca2954978e4e15faa37c5eb03c10aee0b9946e85630ac433582baa92b05c4a265493805208a418e86f6a9231834324548f804643da412c8250af552360b983b4a91712a42345489894a12129e2c20f278a084a3e0c1730e6212ac2d141d38f82074aa43c0f50165521607a90f6a90710fc2508464a903039c26680a6a8ff0214053547d891e11da4dfc14f036226fc09d547b8a3a16f2a3cc5d50bae1afc3b554778106036c06254758c7a1a3c3655473a6de050aa38c08b01de02ca1b8c3710ded51be12c83b6a8db0c4c89c546b802a007403f433d867a1bdaa34c07300ee169428d85a6a8cf4dbca2254658882119aa31c33d0425518612c8648a8bf04bc19f86f6a8bb1aec313410182aa0402a2dc3492019516604780910cfd46e62b19450873f15fc8dc839ea8af1834233534b89524d2aa2ac2c501854f0612393c0a8a713b40625423806a508a9a1c10726853d6634a8f58a8a3059c972544f81de43daa26c03b01ea01fa973c49501c2133404192e70a11512e20192d8a893110c23554478d1e25a216dc2d105b619fa148c555027502a614180a885130a2432882909d4b12943118ea4a88b059c2b18142a8870124a20c78b10160e6297fc03702a6011c24f92fea87f15a40888142a87b13dc74c543b821a35d2a1cc23f06ba0e62a1bc4fb0901436603b90d8a86b0094067543384b209443084e0b8a36160c2a54007905646f40038476916322c470581971c1d507ea0f81a3032e333aa18c2b3057203dc059542f8cee17dc2fe8ce9016601d407b8213056550b62aa8d34a85704c4096834b285305b439c5427812645d29ebd417279d33a633b8ce89b370e949eb4d15809e014499b4d139a2a35bc6cd83311a25509606e8cfc99d30ae499a82b68477053407f8138840308ec6748d7c801f003c1005423a37a1e94091542181de022c067541f9a7e065466c53358bee17f499a541d82c20414096541b83022fbaa0cc16903cd3456a0c8d150656343aa0cc32d065e35c2995c3b126560ed211dc241047635b252eca5d0342065c6844a5d9a2a064c69f4a5b94b6297251bca370c6228d2a0bc01d00c602caa0ac34b27ad034e04580d2a7c7128c9f1541380ea01cc1db541180f601f41db540f82c60772a06c1690265502e6448c870c623212a04c13b10ca15eaa03c1070261501606d91bca8073ffc03293d0a803286c50f8455144d4ffe5b38b6f08aa2d8a9fec16127f91e563cc80c283ab1e540ea47c18f8213ac09c53fd820a04aa9fdc5f70bf20964324807b076d4f5e2fb85fd27ad296e2fb85f914b618c452c53f99b561cb46f853f7a1aa1fc29fac02301654fce69e8d39065e34229f8c0e921d94fbe011812aa7db29343188a4a9abf4f846af53eb8cbe16c29f4c5f70bfa094c10953e784a60ad287ed0fd0a714506342845522814f9628b85ac9eb30bfc3674d65a24e3d626afcd5f0bc235929f1c5f90bf6158424253e18bca179c6f248e391c6239403f53d1807a4f4268fcd7d1a3e0cbc6d853df82d604ca9eec8cb21760f029edcce1033e34729eccd6719c2067c0ca8d1d277235329ebc25104254f566ab8d53065e3432184c2f70d95046e08d830906693c462768f10a7a709641d753d1820e4f3e0469174a79b1a7c8f053cb90ee47741e053c9896616ba8dac4a523691e3e3c7857a903f207c28353c78cc619ac17453c58d36433a8dac24d23694f0e21f8468904b2094433456b8ad61bda9e0c1ef041d4efe07b90f6a77b18b490a8624a777185412990cea77305b47ff53b781ee137a9dac69301ea13829d9c6b10c721b229d8c5f925694a4634892da8da74a4488f46d18da6198c3685275a4ea0db24ccc5f313314ebe0e18ea0a75b058c0a153ab8dea16dc84f83e2a75305940a353a784064dfa9d2c5b72145441e3c69106a24717e489153a3849e0c029d0c31907b54e7e31a86b10d914e763938534a7370eec43953998c06133c41bc8371109431623684a92189085e1298216a72f12a42365395860a1f5a9c9c51f0e664e462548466a71f18dc39c44ef907e13ba9c6c68f0c7a18441a5873c8dab1b6c36a86d90ff6216c1b48559071a15c439b538b8e964e2618886f6a70f07e430a538584c20efa9c1c1ef045148de37a9367246e0f82860c6a121814e0625c84c308cd4dfe18990d1069e05ac096537d841a1a6c159537b874a44f2944c69b25114de666a821d112220041b75377a6de059c0a18d750abe4dd61bf86f6a6e7191c018807ea6e3450c9b2536f8222043c37b52bb811603bc87b80b32672033c25a86c325754db60b0814122761bda9b5c0f103b94da6331867109bd1396272866909b94d9e18f827707c14d960b4812ca24311a4232869922414d8e01980e70ef94d86335867d09c1227644e80a6820304040c981228c1312a43498608a6bf1cc49aec68f0c910bc63c587ef05e14d6e03985a4a6b304e4007821ea6af129424353558cc6) (ReplayFast.packedGroup 6 0x145445f884f118220d4ac792f0ab6b0c2c38095b4893f127ca5055cf84da103aae6d4cb0ded572e38087410a265632ae4c65d0dca0efaadac5132b69295e0c1817914ad571e1d28738ab8b0f8c1ef8313081d07560d881d4ab8712743c655bdab7a3ff2ae0c1991c7156fe0c285b722ea4c7aadec3cd1fe956ee09b8f80ab7312bc44055b78d5e2202adac71d1e1556ce0c98538ab630144029862c8fa7087c3e987aea65f1c449974cb7996e141aad7c1ef045556b6215923a89ab00e401984d483ab0214071819503a956ae01a80390a7555860c19560ab1b17ccac655a9a28604c2111c31b04450c8e015802d0645569e13a8271005d56963438602a9b31ac4a6c55a38a6a214c44d55a18a461bda18ec31d005d567e2d8865f078556760ca88b0832302340c8559b88d213927f7c1812ab13c8e7f7819f1e45566684b84cd1cc9565e2669066ab2b413caa58e56a9235244aac559383263ecaac8c8110b62196c4534ac383022b0aac7c1990a75563638c88a6aa0f0c54a83558b8d72189aac4c5750a71561e3a3887110ee229c8ee865d078d56162538464911f11d44478998aa0f09aca835583888655fa220c5f70d36493c220957e8b67060c25985b2ab03009c0158188aaff493c94484a908c955f625a84e0aaf741b42668e50a21f1a4c8875579a8264422abbc0a50d1a0a32abac07900e60c02ab9c4af09a555c607b80b4aadf3ca472b819f1fe91f868be87e0aadb1a34440556b84aa0c02a51c10d294555a60d28ff4aacf05ac9a0556583363e52ab1c26d06260ff41f0523b87fa48eaab0c515096616c2aafc07500e60ed2aaecf151f56066472544d989ae136433f555b885a4bcaaa6c70508aa5534aacc5152aa5555e7d98feb032a3942aaac3bb106a42baaa9c4b10b615546a2c80b2aa9f50c404682b8aa9b4e6c3034441888219faaa5c0f70171552633195478ce2136aaa2c2550769550e2538468aa8318dc313553f9d9e3fd40db8f80a97b10a4a5e5177804e45daa9ec44108c954ee3088613094210fc34c8464aa7301dc03d81dcaa6f3f8478a81931f5554d678e8fb303323942a99c24b04551b0e17282e30d86453aa98c0f903b936b66d68da90fad54be04890f6aa5b4d240c5552b8a2a16c2a94c6f507a216f245dc74f07c61bdc9a48187117542a617290a905d940fe81f822caa4f009c0685525863e53cc1f155238b46059c0b98388aa4340fc115551f8d4e11d4447861eaa3b0ed41a953bb8c2a4eec107551ba3b6187aa8cc08d016d4cce1899519020e43449998350aa330c4c9bf821100f209440968350aa2f1a54367551584e640ca04ad1d701ae02541f05513820a050aa88c6b705ee1a5436582b30c5e07e4302550f89721a4c8e8422384e2088c0fb550d85de1b42302c6830dfe18128b8c4b922e1542e995834eaa1300b422394eaaa0f080c0fb5505aa0a07e4302862f29b1198625986610591541634a826d0565540ea799366aa031a142f881ff04ba0fcc3c387d9217153fe96f867329c953f63188cd4a9f709b49d047db8fb60182a7cc2690d2a19faa7bc4a5090121ee34a84bf10f552d635680c1296a1d9aa7ac31907c153ce0128029031547ae25891eaa9e31b9c2d854ef814a0fcc71d51d38d3e474aa76c30707d2495a9c2c30707ce4e12a2fc707102620441dd87f30c0a1ca419952a38d5e4a8a1cfc15f073d4dce3229372a5431d3c95052eb8e9e4baa8e8c74f23a1000e2488002904b125c412539382d6517a29fc53f27254a4e38e92929def1d3c77b4eff80a63bfa84dc4b12135537624f94dca48f1c04923546d8e9e51b24dfc103137d50e60a79438a9273d8ca49542f8cca50ba9b6c10526d94de638d9378a5f71c7497d4221807a08828ddc7052375539e18594e6a9d71ae49de408781c2021a054c0e50151514e07094528523054c14854b1898652c29ebc03b27ad4d7e255935ea64b0f9c99250e987ea43a2008c253002152fe1ff94bea8c70944a3154578952515a674c66519d14d461d2935093331a9c4cc539f8d1e4e7a063c0db018d4c9e1279326a653059499448bd8e2622f2456c14d11591ea638987a891570924455489f8e8e227a3cac0df05e61e543f5544f8116513a9c1c247270553a60b49340a78712849e140d381de034a90ec4a124390176333805ca073128481c500f807e403aa73c261082e0efaa72c42b2741532e18b94caa57b0bdc95e445f8c7e117aa71c4030eb5538631e860f0d62537ea418624a923205c1e2487584aa21d23bec16b2689150e24d80ed0ef900462549490800f150c37b400380961554008800700061ebc09e4f07808e054c3c642e184ea0b8478354dd848a536e0af878ca9b31a5436654d781ee52aaa6ac0f32405534e0108468a68705b49a154d18cc619cc15954cf8136026433f40ad815a00baa66c16d2689532e18a802ea99300b410854c78d6a12d4349867ea40f1a2425884ce86df0c2c1b79207077d20964128456a4831d3c92054c585b6530e0798eaea98312bc267527fa41a0c1493f535b82d207725eac69123c10bae03b935a85c70bac33982e2978b2f142e48bd4a97f40cc335875a8d431a8426d44dd89ba138434c93c2a97b0c648f654bb8bf617dc23454b5a96a0712a5cc07b08d152de078914ea96b1ef446854b382d204b49a0810b0b79)) (q (ReplayFast.packedGroup 6 0x12bc97d885d10b20eec41f884d273a13cc6308475273e318a2accd491b4e1e8c634842d165a2a9420886fd0d661a4c2ac8c550a2a0b2c624857524e621648be884d101e16ac9598535185a12b40bb844d214a590c9db86c904ae36fe136830085971acc2e88c2d101e1abc06088730fca20fc8ed92ab0d9e1b2423782ef0c5e0b2c66a82190c5a318a2acc6b31a92369c2168b2d154a1d3c38884110e3e14bc2e68a250b3a31242e785130aea04dc6168559018221644308dbf109a1efcac4819b0391564655288bf1172216c8d19273101e58cc62450c78a2a1c442ba91f89e3342ac5764d498e22369c20886fd17d21d1c1858f1907ca28946a48c550a2a0604ac395912b3d3c66b258be906161d1c3888da708221bf48728c610be228946a48c550a2a3c626a4ca252c9658ac5f4830b1b4e104455285cd02f2352440890c7078e1a7cb124d49954a0c2c3a3871113b61bf438f852f0b3a31242898575026e229c69890351a91592eb158be91b4e104437e8c67144a0fc499795b50a2a31242e68c54ac572fa463496492c960f94512962b0dfa449c60d964d279a2bb2b26d63b04c258b4409564b8eba59263d18c68ac5f12d4b174e4dab0e5644726564784ca475255ec181157959161c9811f07d20cd2b21c74f07c21bcca63539d8dfa4e72939c7110aea49ca497c30b0e8a24bab20c10f029147568ea83bea5030fbc94091d5a3aa1d5a8e9c6b123a558fe3f98332ac0f4bf40bd96071171562637e9588a9070c4c1aa810726fd18ae86794830c5558f614392f0ac770fb4a735637843a20443fd8366ac2300a40c4529f917e22e445391a3253d569e9b78148aa37546c42e53eba8e20ad2951c711043a335439483669ae7227c6b98cd4a4bb0fc4ada51d38d1e569a896c265225912fe25f94f89f5f08749514f198302229cac388111b9539360c08dcba7d60f1a6d3c9db175e39346d38c6908462a926d3c71f2c22372c8e98a25297e2db408f89db175e0c141c983b10dfa14bc92e91e30b9a0f94631859d18920cd42f985130aea369c3f84e4d8e3e58446e58a25297e2db408f89db175e0e4c1d8852f2c6e3c64200940d280e04c40998fe51f5e008c039819521ee3932b1bc71f2c22372c51289db175e14bca5f8b6d07620e4c08f8f19280e04c419083dca3a7372cb0889db175e1bf462a8515297e2db41c98305144a047cb1b87f1066a0f941f991d315d958de3a291a3253e4e528fcc13702f646dc8fc85acaadb1d1c13094e3895e55b28e3c6fd238d431e90892689b972a945f4874713b62ebc38f852f218e16746e58c48a18f2a9437e89db175e1c445f4963718d258e462a830b2c221a4451290c70b9630b2863c6ab27ba431c1f48aed29c62db2b1bcbe913b62ebc38886fd154a58e462a85cd0e8e1c7c297859d2c6e3122b1cc41506161d1c28a892f830658d42d8865b8cbe196c67f892eac235844633563793b62ebc5528dcb861615d428987110dfa10549498dcb10bd58d620a830b0306561ab19c5d1185958c68078386a90f0234a43562f8d6a57449e184daa7bb1aac0bc841d27ba1d9ab16c3bb0fba439cabb862f2a193c260ff83f31e1158ae8998c60ac5354841c349db97aa276ab13d4cf031147ce37e85130aea1f5c8f9518da31a4c32b12c26115d9588e453962190e216aaa2fc30707ce4e140ff945ea73b11549ce90e6ac3f403c1c4561d81760bb2b0dd0d510fd58660c18747258e561cac8561785de1b3a4edcc670eda585cb0889db18d144fe22a90e7227e491a896c6af095e1e1a4edc4110dfa22d4b0c8aa5165a09942e68c490a2615d4387961b16da28940bc83f1225a0f0c345868310222bb4630884f13b6493ab0dc3eb060e3c2ab0bc76d2c22585c634961988562fa2b0bc76d18d2104445a8b2d18aa2a941328183256621dc8ee83c32c2b0fc451255b7896656dab08c76d2c21584e3b586bf0ba958464458c688a73145408f86fd060e06041f485390b62197c32d8cff0789583e28290ecac1b19cc15b560b8d1e433ab04c69505691c8634a82b68c3f1a9430f4539860e1bf443888772302213c3f991dd0a720cd41e287210cba226ab03d1a32565581686a92b8ac07576c03f560181e2034218ec5f1218621ca18dc31b06395446134951094b302dca8c80910b7928ce519845514b157fe4008860ab930c2c97d85132b922162afec1931e4d544e3a6852327113f7601f803d06a93dc60b095129d773f747b881b71d75537e35894de972311545c854df8c6a537c86755fba30242c2afcc21d0c3d57263a390bb2b9155f67b5957d0b795746ae887e0a2231d3435b9110abef1adc8d354f98d6e53e2afac249060157ce3a586c1234d57b63a586c122213b36208888a9b7f36fcaf68ecc9b4f369c9ca55f188ea42529fbd3f729d957be0bc87baabdb48f488755cfab9e0f8aaf5c3d30cfd5726ae488a4ab4f18d4366557d8a5214acad3867e8fc31a4cabe42c98fc20b22af4ced51f0e06dc7fe55e7896a137aaf2c1791f2d387e0d28e1eabc709b4a7255e1885a47b29cac7112729577e35c8624abbb129c23650d7a1ae5302aedc041007e18528ddc515237556262899588abb31a4caebc4b909c157562668e568e1b17cc38650cb8d1e1b348658610aba71adc21c55d1a89e13faac7d459016d556645c91a32ab2) (q (ReplayFast.packedGroup 6 0x1d3488750e78e2a3c62850c705255d187e389861e9fdf1a4caf34da78e0a439a6b1c687259d07ce0f9946291371c0c93f485f806e510a37ec6930d9517a631a91348a7317a429c82cb0ee6170c18e45e98596217c1f8889f0bd21bf461286890eae22e486a9257155d1fd634293f6859714e42f486fd0a5e1c4438f830b0e8e0ee46b18fef059615e46d38a2d184617342ce8c511bde144c8f9889b0fea047c4298c6f16ea14d4226924f08162bd41f6907e9b4f0b2c29c871106161d1c2e692111b4e144cae4929f0fea44cc5534da7a4e217a460b8aa11b4e05e492b8b69102a512c3da90a115d149c651095c913d53fbe6b185c30a71393618596371b0d358e44f887d97aa31f2386c5bf18a514e643e85390ee60c742f486fd113e0c2c3a38c5f144630641f885c70d121d5c62388bf0a2656d4386841123c6316243ec7110dfa14e4b1c85e9061627ac54d83f124e114e65ea8c5d0dfa1c4418587470a2a14e46b1818110fa4aca6b1c7110dfa145449789ea8f234a143c8453987ca14546b186fd0e220c2c3a394910fea572c29c8e4d1fde0fb4208887123c61c345b88c7528962bc2ae5ca2721ca28b2a48c5e90e221d1ca48853907da2b9c2f48c2328962d8aa48c5e9143549c628a874703023fbc93894909ac7572c2f4889f0e220c2c62f8c7d184a358c5bb944b145e0604b1f8af6ab9717a444f871106161d1c1f28c5f18fa309428a90e50fea31c2997c41314ed4a7e2f48a9b2b92305a44bc39316ed1fd637e85f10fea11543428896a15b145494f87570c9a193c45388712159369e20a8da6a52713842729355096e522c8d94d638e8e14e4517485f913e28ba3c1d1b30da21adcaba45e9a65e0b2cb2696452b961dcc2bc86fd0a5e1c4438f830b0e8e07842f4859d224e2ab46a38c511ac6144c42f92928bd30ee42e885cd185631740c68aa30d3a1d6c20a81d102f20f947d092570ac220547ce87830f7a17a427681c4ac9b4cbc1658773224e28b2b22d5cb0dfa1c441858515125e27ac726841123c61454497830b0e8e2aa494288712c89572e99782cb0ee65932997d6512ca6572c37e85c70b86288c6238aa307e2144c20a932eab971c4437e8515125e171c55085c92b95594eb28889f2ca628bc62f8aaf07e216fc20a95b518a5594e37e889f0e2214544978aaeaca3449cb2696510b863172b28c6fd0e2214544978aacac9f129c2d1487d90e221dc45391dd0cba21f2b26d127113e31f2b25c6930d9252a436755c9882a1bf438895c8ab97144c1858747125e2a7440788712b96229c55485f1273e2a9a940c68b250154ee9c1953aa45348a4aef564583024acaaedc6972bb5590e037803f007a01b41da8356a7ef11549fb524d80ee493286bc4af21ad4fde28194c09b4f4fdc6d352578616105492b563f84c252423c2c785059958ce1c98b04925f10544974d878616361a090c0ff02410efe85d8265077d58ae334875aac4b10fc2334dcba17645f46e543098d2a1adc18454e38d6a13faa04c6ab29c54a9635a92a4a2ff054ca0444618a9a1524230917ea95f0604a5755b98a9215342c78466ab671a24adc55918be21a149cec7470d5a09944405395ac7e2042726c1811c9948ae7fe81a31cb5227e915876d2b2231743b88c67082e1c449ce889f23ba4f744698c510b8a4e5244fd22b0eda56449ce8a2d2c76227c57a8b352b471a54acfc6b705ee1b3a726c7470dfa145472655918eda48ac3b88c67082e1d841dc8359145a10d455681790b7e314409b8f87206a3f12aa3c6930956129caa391b2a6bf09649af5273889a1532908c691242148ae915875ca4d309a435b82f705c948ae5ea87a30eda2f541f2841724561704934922b0eda2f5438885c118ba105c516818124e64f768ee88d3102a460428b87670cae16c2934d269273b31740c08a2ca4571db45ea871106160f9461a922b14594e5678c8c34a5c71adc17352a3ab0e16c23acc6910eb149ce2e28c50a4574f745564897912e1c9c915518b8cb21d9a863c6b523653c6635587669b4f1bf41859644909b1ab44264d49a8e20b9a4edc293054619fa426c6ab16891fde2f9934d19a91fd62f884552b4517d62fa830d0fad0c764ed8baf0597369c20886fd0e223524165884d085a2a94596831d07ca0ffc5128b6d07260c1408f83350fea1fc441f91db0fee4a8c1b4836718c604dc10c86b9189218b42e885cd08de30b462a8dad81824aaa426c2cb1a921c444ed86fd0e3e213462a85150d224b6c5b683b107260c1418e83e5144a047c19a8dad0fe121366348743059635244ed86fd0e3e14bc512869125b62db41d88393060a047c18e83e5066a1fc4853884d0b3a312428985751b4a4e52426c5cb185a4a5c552431d8596352434892db16da28948728c610ebe4ba478c8c1a859735246d384110dfa319c18e83e50f4631a42168aa5165a213462a95910eae1a041658c49218e2892426c7a318d235246d3842d165a2a9420886fd0b9e17346168c490182144c2ba813725f62164430884d0f7e071c0e495b3144915661c992e2863b319c6a48da708221e8c634842d154a2cb42ac8c1b0d124e7462a84b1063a3124939918b10b10c763a085d1059630b43478695101e318418e8aeca73b1e8c63485591836173462485131a92369c2168b2d154a173c61686af0182) (ReplayFast.packedGroup 6 0x435e22a868521ad448e38e9638a1fb145422a853aa1b71a54a6886cea1af140c86b50cfaa36156a67fc743061633fc8b150cb8a2615cc3a3830b026e1c7493b488f8e32223a85ccda713761d5a850d0bb0efe4b041e1509b8d6e443a824c3d923a2553c101917a9c9f1b1c33f42c98592203a6d4c873107e4aaa6d2c2ef22d935263499210973b164439b489ba14e439a44bd3bf0d9d222631e86d084ff09fc26948278a0612bc90d47f18d661f423f7d0b110e620d425884550d0a4b548dd47dfa1624e6c85047d9894612123ebc09303111f4634792128ef3160c2ea470d88c61392351c68d014a426a326c80f023e145487e461b860a1c24452451997364b445ce4501907e13ca239c7ad0fa24d6222cc0830185114e14f93c0876703cca6186b501a90dae9b78140866b129c020804d01e621d2199c2a529ad0a360b48ffe85131adc8d94263816e546413c83e084bf008c0fec073025507ee10e8c768143028443e41ed8e8a447c28b9208835f029457b40a1814228ba08ec0ed1c95028e139924881431be49f58bf30e9e0d64050831301463094344811d18ee17e40d78af707f21d5c46083bb106a1f740fd81fd18e2369c62293b118a61b4c0f641fd814a1a3c31a81fc83f7029431781fb18e21a3c0fed0cf0c2211340fc90da83f718bc05281fb0c02134c32f950d2aed07ee052950d051106be35885f9184a1a24189874f136a26c41fe923b2ac61a54136912502ee553ca6781f9041a080c638917b18be553462293b118a6145caa9887307761814a82862f228a18a44b48445098d047605180a127d62fcc1ac8617023a2bdc1fe95630d2a09b4aa781f9041a43cc6388d490c62181459b887f10ae53f208ec0a3184a1a24a2185df27d62fcc05086f9136a26c44d989af0e220fe40528757118222fc46183bb106a1f748ed88790f6a07f461b86b5023a2cdc12f8c710c6218140fd95a508a6170462f84b109a206bc6b080eb066606aa0d7c711072e1cbc0ae8159035d097e13980a50e9e17dc3479211095a134c268844d092a185486781f9040e18bc14490b9254a03b432c826304be03f4286861b108a10f43bd41fd8df2028c612868907f21d5c46091db106a0eec0529443095e134c226828d18e21a3c0fe428d8c62471c4cc8335188907f60518c250df21a241fc8757118220d405284af09a2141428084d3089a1d042f990c323b61f74a21871103fa31141468c710c62266419ad15318a50cce0bd8aae851b113435385ff0c2a433c0fc862f0512186c30e8473046e116417987ef104d07f637c86890eae230441a84af09a6113445c91a323b611544078c7118be433c31789990e19046e28b91128147028c37c871f27d62fcc08d80a0823b0974a7e8cd518e218bc865411b95ee0fe434587410ea2046c33986a30cda1ad435b86b1186e2cdc63b825d0be608749aa811d0da218bc66a88890efe0ecc97e84b3188a07b662f851d2481047604f825d05de535c14695c50fb210443ef82c682372bdc1fc868b0d261d3c4da91b30d9e18bc08d82fb03da19d425c84b51b3e317c61b8757118222e41dd91a3101e3114272844d08c604720f6c6930d9e0bec8d98257242217e42fb864900f6592a08dc2570c5e2bdc1fc868b0d261d0459b83010eae23041dd91db0236335433e8c77276e18d4226811dab4a31c208dc62f0d26476c66a8c770bf2448c31a867f186e31c425692ec81471a4c05093eb17e60d6491d80a30d9e0bdc21c40a386b24fac5f995d324750286a2193eb17e61d44a25840f16ee0fdc182889706b21c7c1d886f90e2207f461286890eae230445f88350fe60cd4199811d0c9a317c258811b18a6028405184d10a0a171461b411b8df21b4a050c711112e4fac5f986f906b21c7c1d88b7728961d4420781fd184a0fdc3448757118220d445f8879060a1fcc19a8333260e311408e864d18be1f5c08d87fb0bbe26cc4d78c530b0202843c7823506d645fc0bd91ea81431c4444b93eb17e61be41ac871f07622ddca258751081e07f461283f70d121d5c4608835117e21e418287f3066a0ccc08e864d18be1f5c08d869504fa1d044d989af0e5e36943178241113625a43c490ed0a3230dc82482f7054a2cdc72795b7014207b43bc47d78df21f5c397849d0932481a3ebc4970936481a326c26d0d2a26cc4d785c1186e193417b82a5166e39440cc8fb3079a2abc20f90648c9b12bc0fc827d20960ad411e809f09a6134424a960e83fb1d3c1ac81fd18be12e46d591a929f24aec21c82a5166e3b1c83282c3209507f62ef83f7060a1d044d989af0c9a31146d4906d0fae0cd4199811d03f242fc638868303fa226c28b8c530b0241bc24d878f01ce03b472882a520951f5e3a087f10fe61f5c45f8517241a314c341915d18e119361fb8741260e14543f887f30fae22fc326920ca8972ddc1fb889706b21c7c1d8905ea8871dcc63453eb8e3e0d641dc889f17aa31f49f583b1112e102451783f120bd4fae44f8bd518fa1be49f58af725022aba9f5c89f17aa31f451783f10df214e462295a3166e361c8ee88c50eae1a0c3448c7121823092967c18127914abe35b826905ee4aba6a4c6b704d20bdc6a482b6a55f4fac173529f8d261b3a93fc0ff284549c62588880a4af0fac5bb52118e9e57da8f9c19f2ad144d613b9524a21f))))) (q (q (q (ReplayFast.packedGroup 6 0x102c5f984372cd605e416e93d1039f348467581b71a6d0736517967b0de634d41a98d990286345433b8665155e07346a98d55039e34dc9e882b519a20a0c57b41cd945e07340e7c17702f63dac62f41cd945e0744634967b0de634d41a9941d1ee216040e681cf0a5e26c468a810522ea0c944d789b31b32050c110967506b219b433b86650bf217f46a582b515ee102c69d83cd01260e0c21382e91aa309341154d3b9a7234ec1418cce9a973dc42a893d11a7634f46a582430f1e126c6a24d35936259ec6cc814304423454b3a86770cca2ddc204840f056a2abc15993fd27aa34d49f9810d279d34d65178d0d83263472159c6f30bf217f41c29337079a10a4115824d1ad634d40d88d5084431bcc2fb834f18e20acc63e4143acf659bc0a186f3069e4ff46898b76828759bc6cc967b2cea0f940a182a505fa08841fe93fd1b9e2dda3fec7fd1a19373e9ea8d1f145e2abc33a86f10bee19940e88c7118fa31a434186ff241a23041dd8603089a137c61290b9188a152c0eb8db189565412110c1432cf659da0a1c40b2cde59ec68a96750de6050c207835304420f341c182491ec5088608288932aea19dc37983e304423bbc99082571be9088633a80f72a9652a46fa4143a5ea59bc08681772cc2235c17d967b1a2a1bcc20793f706a645d41108187028631f42fb8c71186e317c57b8a2f0dfe12cc2d791592aed3666b3f966f02c654c2683c2e7086d339603b80752a09206e6cb8d7b05063382213c27d1b6236646be8d6b1b9e056c88c82831a0e200c672881b289e596c213567b8cda1994b3d933527d21b2ab3dc1f9007e3454b3a86f30bee17f4b4083512cfe59bc1278161020a08448fe917505ee3d8c1c1967b086e4a848d08093028631f463881770c0a21fc8d18c5f279230dab40d65f2cff19b433286ce856719dc33282b316ee33be6778af6a3fb17dc2fe803f049e47f4108567d8bf217ec2b28484acf759bc37993352cbe3dc41a856798a8a598ab3bc6f305ee0bf41528f632cd60e0a677c3f519dd59d63179670ace7074451756718cda1994364566f8de617e42fe838511564cdab36c71903d959ae33b8665056a0bdc21b5669806e08fc883566783fe2bda89fcc7118fa31146298c250dfe44fab32c24d1ec5598e25394baacc31bcc16b82d50705597e2fb85fd053e59761278210a84f35ec3008dd29a0f06ec0da8d071aa20434a13565b9a0e373c1618d9888f317e42fd84e7018211d42448cfa828719b433a807b028611e427f5659865a0cbc81347a38f4631a2657ca69172e047c6575005a00a179c2f29096a00b40142f09002acaf047c5bb56558cd619cc36556538d6e3972b24c7712ca14cee3d1964918c91e8e3d18c790ede31ea3d1c7a32675594618e8c3cac9b12c42598c12ac971dbc62e55cf98861dbc61e43ddab9e0f72b22c76d1345238e1fa83f911c558fe28d931eac731a6c31b86109193160c39947c791921f1c4cc56378c8a191c03f562d8d6a014c02695a0ab631ae4ad8561d8d6a19a4364560f8c72189297ec63725f94e9e8ba874d0dee14a428e93a7005d52d616d8eae93071094a5a49819302260c03f55f7816602e434a9458a51b0414946549980a65262af3d0731cb6069479753f184864fc268cc2431a3152be18394aea4970fb492555cd84325872ae5c96322d557260b292e4ab6f41dc794853120fd568625a84fe858f1aa416352c5a58a4832ac8d1a30dc6444aabbc68b07f21d5a93ec41524f944ae259811b225613ca9eec76f18c9462e28b93dd1b960f1c465918aaad30c1c38191d4aaa71c543b3554d826e0dba8b5c71922d554ee3a68675098a5732a92d591119d5476389876686373dac3a685bd0986131418d86f69c9b1c6c726522d8a2a48b2a8dc6e30dae1b743728f0a8f0309943c055058bf217dc32454fd8b9a169236dc3ef0d16098440a88c303021d5c36d83c49a0b1a1437f8756888b18b4313844529ed0b1e2098d87043a34141635395860e4b341f58703272953c61298210a9a30c7c13b83e2a987516405854919d923fb40db8f7ca8c70d3c125932aa6370d541a882510f853b0676081b71ee91b7e8d190a70b5e16b432b86df0ecd45ae353916aa55b04c4a03931aa3371a2490650c187fa558c18992ad23364304ab3544b811a00ba608c3fd1821510e3a695a0a7ef00fc01e8352814302845dc535980de00fc01e806d2a394c1e1a7877d06a930461898fdd18214bf635c95df2a76189a86bc5c315452ffe2f890d6979b2f3429c8bfea58f1d1c96352ed8d6646ca96ac63113314ae60c192b90dcf1b9c2d652d18a2e060c2d852c7830612cc8b1881310e653c49634c119822558a6d4c0c11b52203a8bfc5f122fd20de34288371b4d4af634a92bca25b1d1c89652c182f20f12955c69324ef12e426d5249852e4efa8bdcbf320930fc45174f2384ba45ea608d04924752f762f58eda859730441658bdc9ca73c8c729521b8c621ea2903c41b08422e628f5c76d1559369610c8da4a3a30a3c072828aa38f15e418e517f8d0e430a58cc6ab0d5a2c6241bc83727ed1e0620c83c284ff4bf48bd8781118220d413f517ba5fa45ec460503d8d6e0bdc94f4b1da09e3b3c160903c856f063499f826d056d2c4e5898417163909fe32f827ea2f70fe4b16516384ca56da8a9d189101d) (ReplayFast.packedGroup 6 0x34860758de89a1b34346a649bf9a9a065c6e140adace2374c2fb85fb0952522c6c280ad00f205ac6f09504815b17dc2fd8dd30952119c264948b0a5e35549f085f91be205740569039216e139c2a88de90a0f126c28392010af502b66ef8df10bee17ec6e984a908ce1324a45852f1b0a35549f081cb0de202b469089bf1a8a346c9e8856f1a5a15542f689d09a431244025815d00ce08cc12993d11a7200dc3c785510aaa3dc469040ad9be212440258d5502ba17dc2fd8dd30952119c264948b0a5e36149f080ad032e37a46e1913f1af600dc4df82330f1e15447b88eee937f541438f8d5c815b05dc248804b1aaa05742fb85fb1ba612a423384c9291614bc02085fd24ce441ca82871f137e013c08280ad237d441e1198253220e35e2933c491009635540ae85f70bf6374c25484670992522c29785f90a1e3574422871f139e1924008857b046615442aa878d1ee200dc6925107806e441a043c1b3010d26fe6ae8d451bae26fc69652578aaa1e3a6c4c04b009236228bdceef1bbd334e01b803319a537ce07594249a1f00d401b8d0e994b329c3188ca49bc737cca168de2a26f096489b513f869a4fa2472cd1311c944660418794a17319d433284e0a093053493f4f638922536a777cdf10aaa34ca6edc3ef0ead14ee289853a9b331bc42fb85fb08d636642334dcf82d243e26cdc66d0cca0ea43674d7d82c64b9268dc04f021a346a6aacd7d1ba6359c6aa95392975355637885f70bf6366c23385490cea19942f581711aaa13826dac0652a61366e3788d99894e15226c2c6f10bee17ec2a4948a9afb374c6b386750bee19942fd81691afa119c87c84e09afb05a46be49bf8aaa26fa6bec07703b935be026929a9adb19d433284da946f17dc2fc8a369aa701346a94d6382d2355607a81e69a3717f42fd803b289533b612482d51ec5339e342939893cb0b5c901496781ea4422459c0f122110bce07682f28707039c3c442e582de54c210dc1692a6108564cb8d63125907ee67681b10366339a0a1c143116607ec2088383166e086c10a8d1b0cda19dc37982e5155e10545f9896707b52706026805105d90e0e68d838303f5086e68d81fb04360e0e20f8aae84372cdc0fd8411028619b433b85f9043643cc17282f70705086e0fd8411028619b433b821b05ee3664172421b8286086c459c9e51b36361210dc21b0de60d4c1a7821503f61044336867705ca0bb40268d53084d085668d81fb0822086c0a1866d0cee1bcc2fb85fd279a35545f98413042a4fdc4da80a1166e1cd44f294f105ca0bb41a980f3116508562fe93cd0bee08544e081fa9aab17f49e685f703f61044a5f82151383346c10d81430142270439a862f1ade35f41ad89e51ad922ce39a873702da58da213c8b3081507ee0a180a103f62cdcb3f8221084e26d433282f71aaa086c39a87372cbe1bcc9b9816d06a6103a6cdc5f90bfa09241164d2381e24d6a676cd23037a33b26ccc9e51b0b19b433286ca9aa700f42fe85fb0126041c0174ac3879a102252bca57158627c2694c18324cd34261858ccb84c24752406d0d5101927a69e6840493cb17e42fe89d7849a08b2213c4271b8527065bb966718e1109e21389c1279a2ddc57b83f3145d27065bb8c7d07ee28ba213c1fb04361bcc2fb85fd069e0d4459b89c129e24f3463e8427257927060a180a104361cd20fdc5f90bfa050c15e823103f610e46c242cb859632c24b5c07b00fa0ed24afc07b00fa0eba46ec5552941086e10d96708eeb0d249ef40a1814231ea2a9cbf3209231f20e6c7050399086e6a985df1a121cc438f85f9028617f412c822d0c5e36640a1866d0cea1bc42fb85f9009e013402988dd12d627944f484ff0ade27044eb84751996375c6c48cfb1bb634a424d821b01c2154c783895f11aa1bfc3ba4d99acfe342432282591b3226c44b04d999a12354c6b5c7310bd907ee0fd8bb89aab19b433282fb0d9d354e6348d090e62357c998967e9a972fcc69dc413177134de12c89612cfd346e0a18bb89a1317e42fb82590286192403d83b499df358cb0d93848ffb51ac87b47a389560ea22f7c7fd0a97067c0ca8d088753095ca8243838bee17f4b2e41438286088633291e0828719b433a86f10bee19942fc9675028659c412c8c7118fa1a0c37f85ef07ca0ea43248221265a01dc255854b188a42e461284df07061b3a1d4c5ef07ca31f42fb8c710d0626c44da9671028659d43368665074a0ea4b1b8b770d9e0bbc17f82fb15ee2cdc0ff8d6304ba346a2f7c9b118fa26d42fb8c712ce2050c2f78d9b074a0ea4b1b8b772cfe0bfc67745ef8cda19943679671028609642fc85f70c9212ac11093fb18f631f4b3a86750de619942fe8d370f4617bc61b85c518a634ec6228575227e137c993842706a934ee37885468bdf34dc2fb85f92ce2050c12c86490956129463e8c710d061bc433b85ef155e34ec629856f0b7e0de462f93a117e60fbc9638af705ee2cda69dc5f918ee11d46ef4d378bf217dcb38814304b2192425587a300ee34d48848d589a6b072c2f64d1598fa33ae92b8bf2884f26d433b86f327a20f848bd42218bee17e412c822087070a94199956b25ea102a159ccd91b6a13346dd4221895219220e6c6832171050e55781cd266e1bcc1c28a2f2cf634d41a98d990286088468a96750566)) (q (ReplayFast.packedGroup 6 0x1a544bb88938d4624b2405c80b00de051400c835904521d4401d803f00821db450589a32556183c030803112ee265c4ce869508aa0874449892d2022390c141902c9417051449b480b90161c5c3a8874300821db44d1898d128e183c0188515060a265c34a890d125a273e45f92869017273c3808751028a01043b68937134625bc018860f10161a4c4cb892d11da3c8c4bb49cf8e021d444e780310d021a54684892c939f227c4d1497b860a2432499c7010d12462485846a388aa273a13fc6930061079e341870108aa55620a2c27f028a4f34496414584fe3494351814503ce256a351c27f2bb6265c35183e511da42ac1f689471b2625ba0f3c6a304fe576c4cb8cfd19f224ca0a2ca0b12de0984351827f2bb6265c22a80430e0a17c467e81450e8601b4035803d0076010438b94e719fe204c2898515077650244c3898d1b4e42d44bd862f128e1704a21873503ce23b419d8e5294171a8c13f95db132e282c499c947215623b213fc6a319fa051402089ab0e02349c3078031125a24cc4cb869312ee11544e7894719f2256c684896f1b260f9413f88ec9a13105c1f78d08939f4a1c4dd90b48d4705140208cfd007a273c7058d39111a255caed8997224e3444036806b12b6261c4bb8991131a447c43b8d270d22477449681e711da1a8cb1d81ff12de4b6c4a34d3999fa273c0a2888d1a71351637f86d291e700f401d88f31b463bec01e803b2b3934464e78cfd111a05146888d398a1626aa688ccfd111a255c8938041007a382c67c806d00d634444a38d27125a079c0ff89910d4700ec01f898712ee26344768517014a1a8c2f38e2a9a5f08640304d2d8c721cca692d12712ed3446aed89969a1f1cac394909899fb05144d1876d19bb2f544d54cd3808e4582665d2f5063246741138dd4996f00fc02089d58d1e18524abc51d007a01042a6490d8be22752473c1ff29dd05160a289b111ce244a47cc51d0a99239e473875100da01ac00b801503ba23b48c7896f031205e41f888f31a4e102a479c03d007634ba473c03d0082239c4c889ab23c215343ae888d116a463c34f86f526b21012473c8ed03a223b4036806b0bbe077c01e8017002a01042a6851d0316239a3e2c7c52c8523a67e983311fc5237e7cc8ea31ead05164ab8145136116b69e585ac828b01c4036806f00d62604036806b002e00540a28cb711be079c476818b1322239c0e8891291cf00f401d853291bf1b043b585c70b921044216842f121a237c47c88f311d2239cab09123026e1b54438490d921a4acc4388913130e25bc4ad9123026e1b52486c18102f6243265bc145131914ce78295c11f45051603685c300e222d48c785cd0b3e01b400b814512de256c4c389130a662642505c3ff1b25255e4ab89b093cb383c77d81951dd514ce09b803d008215cc6988ee31f1214cc86549579a22255c4e7c06d00d601bc038898092af268c4b788b50a72256a4a6c47522bd24ce341868b1265202e1fe8d928fef1a2c66547d38e0a45023e2c3111fb91e96028804d0cfa19c4176463f8d1e18fcb0140a7814e13b465b44a1894258923d0c033008a5012245cb370733107458b41d38362053c0e9437b8e921d3c20443358a821bda11ac89f1415048e1978f2a82431c6c3fb41179b2e037c681410196ea1db45b940fd807617f42fd8d6e815b1554627408b887a11da02cc7d30271010eb3f8dd3015a59e46cc86750cca13846e980ad2cf2347402183331ba602b4b31852f1aaa01646f48d031a9a04049f187a11bbe1e6404340599aaa0554021833301ee374c1bd80ad2cc614bc253967900821bc4379804d011633b48ba80fd022e059cb3e807f1b12377c119825700b2508c24784931bd901666aa815506f6374c05696630a5e0134020808b22ea03f409187a710160cd42fe85f7264e03ac02c8d79065e3682021c0f70bfa17dc9938dd306f602b4253804109160e6419a88750cea19b402984ff00a2010c0278d551be605546e980ad2cf21bcc1aa85f91bbe08d46bc8dbb19fa34b419881b70242255c23a894c846b374c05696630a5e123c6bd8d331b2208d482443999aaa122c0aa8dd3015a59e42fe85f7264e343c1bd96630a5e344c09287a50f4e202c02c8de91af636ac11f93e31bbe012c24791bc80b303dc6aa805901d637cc6d0808b19da0e646c6835b019e0b5c6e3448b9ba602b4b3c8d1c86f7374c05696791aaa4f6c1bd83331a3a35540d08dc286f7374c05696791a1a355211dd0cd0475090607989e484030654a3f40ad9be2355466e80eb1ba617dc2fd8665015a19d427084670942122c235852f1b324f840ae82010af6219c4e787c504820dec6708ddf006606540d1804b1a9a370c8de945b048a36aa1bdc0eb03b509066e985f70bf6199433a84e108ce12a46fa42019aaa33746e985f70bf61994056867509c2119c25084a9091601f4235852f1b3215441008f711bc508066698245048236ac2fc85fd282a08046bb822d0aaa0dec6924cd39a8a4f842fb85fd1a7200cc66994150426335c192872d073d35160258dde9a73057407593e1237a219ca4b4cdd9ba617dc2fd8665015a19d42708467094212a4245846b0a5e36646aa93e11bca33746f68dd702ba00cc071804b1a8a34e43c74d45848a09046d094151af134e62a885551ee234b2056cd55015a) (q (ReplayFast.packedGroup 6 0xe34400836c8ff3185c31c8c1e8c2f107c15e8359026e1c7430b821d0ff2547c9368c130ae2331466a889110020db41c68ccb0e6e3082665c71d083e0d6409b82bd0c2e08743fc926d2a3e304c6628cd511222004395836c998b15c42a885b10c5e331421c85c90e66306c2bb8c20998b18bc2b88f6924c21ce47bb872d18411fe610e841f026e1c7442e886123b6200466a836d071a18bc39a872918411c962888cc52522308a2d8c6f10dda569a1b4c415061604dc288871d030627646e58c250ff221641b4926d071a15c439b8c210aee1c9460d95870b9259342d84cc58e3a1dcc610806119fe18e439a821908de0e342ad95ff06d9122629485230911141e0a9855509da141a65bcd7d29d2146c9b64caf8e8242b25cbc41f254d23b6476938283a7040c0e944cb860e132a581c04b1ec511e62a8847893c70facab449d98e2a462a4eac74522c5274e34a92ae93231c744c8498d8d6a26322ffc6ed0bfd028e3a780a2873310941cc49cf8d16376a222c6710889272e38290fc911f1a9c44749c98826393229fc53f2891022e246808a82770c4c09d49b18852332a22cc0db08b1141628d8504935705aca1446618e8a19824d1c4192c31217e11e885e933b533c88b49978d264a4a4c8c51723f1263625a95d0930f1a4cb174981a97644824bbc7412b6525be34794de8007054c001495b802a12ac12b921688a70d3422949598542535a100c4cd0401255e5568a8f07de29ba4aacb97195e2c0c5348f091989031606283f907ee2b5a32ec65f0cba1d1428a922d2c41254e384931892a344ec19a494f9f9a3b6c0de8f90928f06cc74249438a36160c2a4493f8cc619a427f493d936a264c3b7893b97aa26b249bce3920061334800450580a6013c2c1856e817f12bc28280bf09e124b6858939b1b4d244e9f58aaa91e7431c85282570d261ad425a87e109b603dc22680432322484418048ed8d6e43cc31c83090fa2403a471c4fd09ee19fa449c40b081e0f441a9483d8ac649921bac165287e0dd41b5482b86224ad23cfc693276511de31d883c866b05b419a9344818b43a44ff400d8f3e20ac062800d08ed0a4607f8290911b00cc073878a8f13125401c80eb02b61e22419c74f06264ec23e2c0150e661cdc12c92328e7f0e2496483848c33421476a84ed210d080607182008bff05b42a093448a7b0e9418c92e106a60ff4807453785860b0482142159d7e3ae415f8ed483af14848824145802a1bbc8f291a682770ff41a7412381be0394704407182ca0daa037c37906d501b60a9813a80d714f436c85368083005403f887504ae1cd201fc68f0c7a184201ec38511560e1a01dd0871cb61334841401b8e024624a9540178cc619cc15c401583ae26c401d801b0f8a0f9400a896f028a24dc1328cdd002e1bfc34187571172468c86a803d0b86263495c8912807b00ec4d1807119b900ee00d8cf9002a075c0a289b1003310c44454017807e0104091401583ae26c439d806d002e050400d806b007a00fc86881dd002a0514067831326b201bc00c822907fa00ec49b892d11da256c4898061042a2674052821d1bfe38b40db8e1889971c0c1f5964684ff19f426f41e5a8ba13fa018c1bb03863d4200dc94703ae26c4037806d00620edc01f804119ba006c091c9d5132d01c63b989908037268c091806f00e217fc32481e512de1acc0a28019003601c43b9873b1322172426593bc83cb051449b83eb1d9a4b348ee88c50c3234144bb412384fe265c34181e512de048c766869528be24b20f2c27f132e1acc0a2806d002e006403781e5133a201c312822908560c64a52838483cb051449b801900de185c11581e512b60e4c41941238d661d2c00d80711d9a048c3b9899d13221894309c5c90997171c2404123828a24dc966826504fe265c01e803f0d5218c468f8cef125a1a0c2f8874110260eec4408605095a048c33f82952ca909fe01f80410c250796215873e80632f544d581e50082183c4cb821517aa00c434a806d00d601bc0388893130108565ea827f12ed07960f2806f0082183c5ea80311b661a54317892d09960852406d38503fe20320f2cbd500da01ac00b801511c600c439d869522aa101c44681e5031223cc476493580c218e468b888a906708744194931926217842f28f0092633cdc2f38f02858f0994163492986320e2a493c707256d048e091906106623c7a471c1d713611fd63fa915b101d202e19d8db283af075c66e450b879619fa147c11f1e09048e195812283af202c036806b00de01c44c08cfd051e591465b850b008200f470581d712ae1bd47ee8997131a261c1f28d44851f1db467e8145007a010449f8931196e238c1478935124e250c1fa8e0b12ae24f2471c7510d2a00c4b22428f8eda01b4035803d008201bc038828f12522564705895712a2238c3698952851f24b4356876d0e8601b4035803d008201bc038825d07ea0a3c4f18e0b12ae274c36989d8851f0fd434485f1051d24c63b68cfd0d12202c3a88743028a010449d894f13961ab4307803113921a542f8893104ba0fd4147c1ff099642d494388c10fba0a3c44044cb90d6273a147c4cb051d24fe37f870312a924f649e86d3127d33fe358960e99fb18644bb4955996e2552505c70122a5202e405895b2c8a33e44a380410c1e1d4401889970d26) (ReplayFast.packedGroup 6 0x40a4300908a878f23ac5ea88d110621ab43b3871518ea18e446c886919fe11bc6218da915590d9e3038bd511a20d9c3b38717176d0d9e1e3876311d6018410c86390c0e2f543ff8bb7061616ec1b343c78c0e2f544688831102a2f6438b87670cb20f1c531460791d62f5446888310f26181c63a479391a225fc78c86dd0d5612cc47587e70e8609944bc87db0d021e4a4bfc97f11d62f5446888310fce327c358863900c2236c10c8b45109a45b43b382ef0e2a51d437e88d9193a32043f78c9892ff2f54468897f130a1ab43b3871518a126164758bd50c0e20e65ea883892ff23ac5ea88d1106237ac63a497997aa234441888150d5a1d9c37090df0302298a475cbd511d50f1e1858181078d25d6a81821092db0604925492b906231ca475c5df0ec24cea46cc8c918a121ae67f863908de1ccc2b8855690d331446f58c34907323444188c748a33139c28c8838891310043a786b5096a431c8528257060201dc07993b7091213fc6b294c7079e442a41ccb9f233a2ff228cc63911b61462418c6a52a39181e46d8b34848f091cad7457f8e921ac4348867e816b516405a405787fa015a244c4b5276e03cc22fd0b709fd099e3a292708417041c0468fff00ca01cc017933f096e112a0e9c35f03a506b605b80b900464b4a02ac9bb132900066e589a100aa00020d3c5871c2d0156019803511d601544ca81a7041625d46b788390f6e06b40bd8910841723ac02a8995034e082c6c2897f0e0248846ae420b91b200cc01a868b125600fc31e845f04161b446e382a1053e01fc4d58e0e834f23ac1f283f707e20fe44a2896d1256015e10690c104da1a6caa7956280ab00cc01a86830dfe0154442886b0f6a214c45f8d5d0d7255dc906897f07e224ac4a2859112da558c0bb8d35034d015601b80390d06181a002c63d251100064c5899b134212242c892250b8240e42df8dcb130a1c644bc84750d4e23ac28e85490a5e1d043a885df0be60014000805500ae170c4d78dd512ea1a242578d79212a374c418857f07e20fe4853878710d2244498682669ba7266c23a80331ba5375625c869309c2373c2f64dd39ba6398269cc08d03112156262947a8913372c24488eb07ca0fdc1f883f911b2262c4a2896d12560c4cab191a1030a34e2244c9a11b9625fc4c58701091225d46ea85c112f112264bf88eb0e02266c0198039006a16fc4c2853b10aa213c3db88bf035a1ae40bb89950b8243244bc852b091200fc31e847528563cd26eac6891af245cc3ab4dd3933600dc01a855108ea42dc8158f3520f20aac1a6840e93771a0c4dd86b89b0b00e434c84631b0a41da6e8c62f111d372e5ea89a89b8f0bfc3684da18d2a37746a289689b3304dc8c990e29b2718f4a234d8d8e821454904880e8c2f108430b4d85806600e401a8463217e397c79982ab069a4eec012802903fa43fa6aec5152b5526ee4dd8d5c9af300cc01c95729aef482c12b89609adf00cc01c868925e1357601b80390c0f1bfc3034bdf97be0fac5b14165820e0622037c16500dd355684984cd1cc134de0a981591dc9005600a8d369a8b0054b1b4d39802a4e9a693c0152a75349600a94988637005418d4461802a118268fc0152549342600a957c99fb005477b4c8d802a56fa45dc015117531fe00a950e977f0054a654875802a21d25dec01527552eee00a9238967f005491b4b3b802a4e9257ec01525412be600a92ea8a4b00542924449802a1122574c0151ba10e9e00a83a692cb00544b24961802a258256ec015242d22a600a88a895a300548f24acf802a427a53cc0152145130600a84c08977005425d4a71802a4662017c015005d01fe00a807e94631d3c3a6818c8cc3054c92b4369882233f49ad94e91b9e05a40f0953100ee01d406c80f10a5e2f542c885df25864e3402e86d1251a2c4c31786392cfe4a7c7ac86cf0cd61a0468f822d29e20b9c218843907ae17242e185c7000e490424383cd06d219843f1ce4b20aa1334829466194e22a6c3308a791675198612e87e30182198473c8bbf026e32323f1cc7f17763204518813707f23dba330c6a90be6030433087e3177929c657c8add159e29c494c8afc86d31c7c5748ad106d229e653c8b3f1672223c59e436995362e941b48c1895a32b446848f8f1897133470e4ae9982e2ba4594825d18a230a45508c4b175631343a085f11f5d34260238ad10072342424b8153240a08dc11e90129a3f00b4a798d1788ce489267eccdd19fa0f340f0818d0b8610dc35b8f591a232f542054cfd99ba03d407c80f125c22c4c67e8439086a4af41ec90d105ce403c8e990f299fb4b845898cdd01f21fc43688f5919fa0782568ce5f212241dc8228ed7211e0a1427682c115a1342683f8e651db6411cacc828505822b3a67ec5c3031a53cca7890d099f31a3c1084cdda21207840ee859b0e6d332e03281dc8c2f087430b4cc5850a43b2589c6b32ba52296589842108362e7a3fcc09b098d1c96378927300851ae637f90e08c2f45ac8b790e686db08bc930824d0e790da61b4821906d90da630b8c1f057a0d64a8486b90e8a04dc288871d0aa25504316958b183a11bc252855b090221642e48c1b0e4a0da45b147258be21c1c18288a486d30da45ef8617183e107c09b872486db185c60f841f026e144438e87f92bbe11bc2ad873510c2)))) (q (q (ReplayFast.packedGroup 6 0x28541f58a029dc33d847fe81bf1f453b7ea0f8d668a6f14dc10a4edda7c635ba766c3e907ee2fc275ec08d03ad3ace0ad914c9d53199433b82b89d470a5c154867e868b05b48a18345066939a68048e6903464202350c6a101653a86a09938b2abd3a46334926e8cc7198cb064e8f9d223a3c7824e91aade068c0d08e149d1f47cc71c4e878e964d24b134e778946121a73ac16d239939c60cf8e089cdf025c06b41d9883a0762723c42b260138d61fa8ada855b3dd482c836520610a6e156829a9c4b00bc538844a9b3b367461a48e991d23bd477c832b1df534166828e251e4a0cbc8114d059c4a0cb41958f0c965f2c8c59a8d05165d389680d8f1b0662416a709c035007200cc7094373a78a4d1c72340ed86e608b2074c0e901d903ae0258e2481d303a407540ed81d603b40728e349cdb0f5c37b4ddb86ba0d9481b48df9bb6237a191c3230905074e8318fc11f06074c82043238bf60c8a6eace91036e3d1246fc8df1baa3a1c0e18f3c9cd70f2437b4e478bfa1bda474c8e9065a0cbc7ea4e2f9d8606e473d4e2d808a3a12497c517125d37ee6fd8e2c8ecb3d2c0dc8fc2818f1d9406340dd81b20374026807e9bf737ec0d981b11cd537ee76f81bd1cdd376e6ea8ddb037606e473a40eb9bf6038c0758e469bf738bc0738fde81bb037473680e701c237ea736ce3501b63aa206ec0e301d603747034e5f9dfe13fa077c04d01de01fa729ca8f082e2aba726c24f04aa0d4a721cbed17c226645f24e418956169205ac0b528b2018c5df4e379dc23be40db8e709c5b39b477381b71db938ae11690f306a938960228e828cc3011c3304e1985ba10c2706c56d029138163038b369bff1a4c8e04df382ce16926f6ce37033a3e82402c803209608f480e4803847e090c80b406f80de1d3c3a584348b6315a42d844eb82b659a2122c2452b85092616a8139849208a2007c23f06ba50e4401880509d61f34007813899fb0c6467e4d998e2a3662458c9e5034622c26f1cea11f2e06f47aa4da38336067470649e59b4627926edcf431f3206dc7474dd59baa07040da81bf1ced375646f81b3036239fa004c2c10011374e50789eb0306288a6e5ce09099a3b5a6aaceb31d7a0a0c7024c319aaa423a3bcd47b0ef12c9607a87dba2121cda22dc45b005d1d9615e84308caf145c8fd811a8b571c2497745198bf24e22254c5f70d3619fa145c4a9278611a4ad08027019d0516379814485131db4380893305121dbc1459181118623443ab86b91062192caa9851918e6313463181a718d514663b785191842306c60b81a7183914663cf939f18d90a2e14485150eda1c0440792b30b5605dc0c1817b0cbe193c32b8757118222e43f290a71062554c87185192c9a30cc61886930fb60a2a28cc751144228a42e287611bd64cea145c51905162ed45d38bab1bd62eca28ccb33164a2ca46f58b3085174bd45f6851917c10a26212841d084624cc3b6828917de2ed45998c2125ea1adc0bb929f1b960bdc579428985121c043b28caf0606109420e842308220a2c45c91a3256605dc0bd8dd51ba64bcc5cc4dd5884a27f26e9d2f5141d0a2e3ab86b91ba50a2621289330a2a00fc31e81f91baa0a243459187118222e43ee91a30b56197ca86828a85132b9c1448acc9bab1094211841106120e6458786d1053e53ea6e9c6810ea247d4acf8b2e9b974acc8ac91869b0b1bd42a346798cde19e427f4d6f8cea19b427f4d658046033a174c09301320ba26aec0f1286e13eca934d3b80a6129489b47939ee21e4c9464d27a6de4eb264fc1710b3d3276a7690bd2aa532668149065065e3cba640c5130e3a4a3a63aceed1f32067c7124c039ffa3cbc0c98fc497b30294720422d83ea08b25e4c1351b0206c40db8e9696c3295c54c4b5b8bca27ba5a2c30706162d6a55ecfbf1f8213347124a938332065477e49ef942627bc55e8a9294272d14509817b18052d160bc818314a92b8e5718fe90bc23f9a571c5e70bca41aa35dc4b50d7613fa126c051049a01fa536c1d12bdd203618383e7101907b638e81ec8c030a1c3008aee93e729b4571817b13e52c861418e54938319ac33189c0961b2c8453a84231619298e20d8d3a937750d411449b180fa01e42cf49a18d561d9c87388310e2e2f224cdcba3060a2d82326c7090c99265680f9059065e3c824c5d351201e33c24c2c4c3098a00ba4bfc315042125e6291910091d7035c06a802500ea08a246cc3a50e690f0e132841b078521a62618d2690cb1bdc2a3844d00850946983807904a24d141a843af80e60eba35ec6a92bf1089e35e82730852089c97a89b12152024c17647eba01e1fac879483984a609641a948158c1e31c23f6c46f19fd1fae31a960a8f9f12a42218468825f51ec2de810b025d002e06f87ed0fd61f3c3cc88a10016030a3ffc0f9053e4e8a3f3c54908c91e4ea0e882b27f91966076850e80db054c2be886500d9194e1f093670de60c8468f461b8cae194cb114607a40e2c3c20b8b168b7717dc37b4473abf6089202cc311069d002611b84730f3a030c004800b00b111f620d930a88f7093c1a743c78c36232a112c76f04490d9e31b8734844b20e447580610c720f1c1b38bd5166a236c11286d117e2451441c88eb00c218e467f8bd511a22edc38b8f19186a23cc476847d08f600fc2338c6f2106) (ReplayFast.packedGroup 6 0x29b459341d380d6160c61e806b205a160c62240e9a24e0a3c46f93390da21cc40748423084a2c3a074c0e91ffa07442f381d2851f1d0c8158a9b13d629dc5378aa715021aac257950080d72f5414782250a461d341f28c6918ce2a94380806b1836172c3448c2d0eae12bc46088b9214e4a5c5d783bf25ae2fa21dfc41d2a364e744188b2d11b6318a035c28f154a319c63482250a460f942b884b9077e2fa49208d4916da103c5128b2d22e2047c21286b118c620c446688cb109e1dfc03586b9089a183c63043bf8d2610741df83c323ba234c423883118c50f0e45183c315da444459643bf82f22892147c815044a148c2c183e52012379c2e583bf0ede49043a68b7503c253346a3828f14590efe3b7874317e230d461190130d560efc59a86b728ea31bc41b8bff0c5e09841848af4877f140c25780c124f2210441d86e1077d379e40a8225201242946f3876f044a148c920874d0b0653340f084b91a922dd46a38a2d166a047c2128efd1ff30f2489c4de78ede0f945f88c351a8e28b420595ef22222cd240ac2250a46079c9208b77155e1d342c181e1299a28bc0e8828e88e719a433886ce844b160c40a8ff917aa160c40a82252c963152112c58308e620541f29017201215c4144822520361ad48528c23237651d463742258d56203c4399181107e23441129297084a2edc59a96530d6e02ec6f3929f184540263b78aac902b31141f28bd5102a317a801c7010a2a444c50588710d06213c65f85351567113430748158ae231f4801870114162acc341844d102911ce80484731ff32f547fc502d8b061dbc6214473a0122f54239502b8d22220c54e447388e6315480fc3e5202f319c1448aa488e7160cb2583e5202e406c8528ccf0512404c2398c22999f333c54d501b986a0a2454e5017901e4604112876f20272ab4808c41d17e140265ea81e78b0615c40f3500398fa317c61b8933214a30927fcc5832b9d3cf679e8aed0d16319a711c63d1c453fa69b486ce9b0f0eac03f4ab38a2a443440741e797e626d41f28409081631f40028c710d7222e486a81e70e9a148ca898869177253e46c38b3683cf22e48d188bf109e311463e8701145e317c28a81e7259e14d46128c37089a37fa34bc697270d2ac64998ab115663d1e3418a0a94c310642654a3b85864462502d44f058911f685e847c93f727ec5028a3b0d462982321c05d0d1e3d1ca19864295df1a0c5774f9d804a58427adc30703521ecc3db90d5118a4b12406c68710193d1e01f860f068248c2753c63d29a6351274cc043089a35b216dce9905b53a4e74984e09cd70dec73584089d2712dcacd4e05859e0b6433f4c8398ca0c7464146078c0e352e6a58e049d073a0c7538f5b037a3e72741ce831d2606dc7a34e83836606c47414fb9896a3a627cbc10d26253d2eb288c64956f319418e8ab6814f123c0534ebba4c23ee225dc193097501be1bc806e968b1054997499b968a266a0b2c09302c93a7607a8f969cf3044c7a542bb8e620aea2bfc5f90afd029e07380a69a131d346844c8d830e3232018cebb006239e40dc8e9c961b109420e8b0c9fcf2d440c64fdf832a33820ecc1d917713f7698f836a8917122c1cc841917e53f4e02580451db13cd63f78a1e8c87190c39a4e619e6a3f240cc8e6096a31d3c95448a586ba0d6c7b644c18cfa07dc2604413914a2d44607841317b52d464528b509f7f53d421c4f7381f63dca773cfbf1dce3c140cb8ef09dcf3efc0d08ee69f7f3ca47fa81931f7937166e281971a9d3ee69c18231062a0d3a35dc3d70869117e35d845e9f5f535c7474f0f9e523c741958f0e82ab055478e4985930a51ea463c035118d3e7e7398e0903323a5a22fc4b526aa117c2724c0982f205ec6044f99a7de033a7cbd3f526c93e4608393129f13102c20482ab06a527a64f484089eff12c400d4f75999a27aa7b9d3e700fd3dbe1f683f115e93da6250946509fd3d8e5d7927d18913d5eac093909ea30c7c0174f4b811a0f440c44f458a8a593a7a1c4b924c53cf66338c2d18aa282c61e4caf8e0232ba0e7c1fb039d3cde39a914327253b2e7bf8ecb037a3ee2799cebf1ee606f47d54eeb85ae4372771ceeb1dc63fd2740cedd0ef1375607b80409b0713dca5a4d81829e34ca667ca9f155a24cc5514bc986921cd24f2cd831baa06cc0d88e808a6f013429b4947854a552a405c6f710161cd229bc0f3008114ce4f28532858b333c5e489471b01085629b8215058a4142795d5c508153c9679c8e6303323f2a791c1b9037639f21a0c34124453c7e9208e749e37188c1c34f0d9ec2070c7564f099ff23d740df8f9e9e072d745b38b550a722dca004c151001109fe335827e9e03598c6b64efb8626098a775ceeb1cae06547de4eeb832e3baa738d0f3045a0d4a4bfce711ce50d5e1ab8350897706847de445b8976116c712435792fe0d5a77bd00320fa068c7314ef5879a102a162c2c5205d3bbe3a5952c9dcf066c7d14e1f977e0d42004c35f001136f60b6934081d7011c0754da3862a0d4a668c07700e6168a667cbc91e9927966de8ef1032a3852458c8b113ca368c70f8ee6999b2a3c1f88aac8bdf2a3c0e88be88a9717bc668854b199a064c6674343866a0d0c73a4eed945627fc1c98a069dd7068c7144ee39c7206747d14a159c3a067c7724a0394ce)) (q (ReplayFast.packedGroup 6 0x272a7eec533079a3722133c5f30d52099a7eac02d090921d62cc88749f872dac5d6839318b52d3e38a8b4e9f831c744bd4fa187ee2dda0a9c15324093e5634590c29f0b1a4c27046a78d4e11d441f91db09e657348b54cb394e24c7a5a7c717169d328e5d68c3b0a72316a5e6ccb3179a328a56cc31106a50fb61f483ed15b1105e20b8bb497972ffc39b4b4f8e162f2a58ac76d18b5227e58a889f169d3e0e5f98f6f8eda2fba7b1c76d18413d7661b8f498eda30ca79fc76d16653cf608d821d2b953c7e89484869e1b4b0c4a892e0841b0834b1c4f0987d211f277ec5170e1e11d4889865710e6476c39389989dc312cc8b3811a89131a443ae93b309113aae35b8e5902893a9ea99838a93b30c1c4ec4e338e9a147428c4e118a264d326dfc0b921ee1364349809109b534361398dbe98eb1d3c78f4a5d9a1a359a457ca5d1ab111f620d847d115d2a4e63a8a931c66064c708480b91b21cd41d5880a9d2b03dc15087fc84ef09dc18f81f69c7738ec26690209c431bd4710400981be0022745d07b24313a2633486710d91397e9e391b09c934e24ad34e2197760f8a707cbbd0b79341601a80331c1d331637986f110c9211e47485e31a0906d60da8f08837f06fc76a8f87037a3f120dfc8471d2e06fc7424a7f94de2ab41fa8a808ecb1d947d08ffb037e3d7a50aca1514fd19061218cc48c7f190431f41f183e25972590cb211ff62c847d081c11d5537e66fc80df01b638826fcce8901ca37e271fc6b50c72397a6f3c1bb03823e8a6cdc6391aa1361e70284369a1317847ae41b59a1206d40d88f829a133f040dc8f4899d306cc0d88e7c8ecb3e143b24b2196423f0c0d98ed2964306d40dd8e9494d72a0455683eb151d137641b8f0d2bd1117e26e845e850b0a148128b21209927ee4fd8a6a99c71bbc1c24cc9ac5651ea52cc51d1f36296265ac60b040e58a2143c51d0a910a161428e49050e4052142c285050238fa5e7cbcf0a7232d25c3c7010dfe1c0c5c34aef836e3b1a56ac6b71a1127ee4fd8a5094cf1a2c57742cb8596332250bc3f915a908d650b823514cd33064ef8ac6897f330425f85db0086113437886f30dd621942fb8dff18c2447461e4cc19abe12fa2bcd42f011a33a22bbc577187215e46274cbfa6464c9456b4cb985063f5254cc311074a58c495f44bf8eba12fa2bbc5770ae6310225fc5d7200a12fc54c8c9b14f2061459d931f154a31245d781492b75326e6338a2507f22bb254cc5d7153212fa64acc67144a31561fb8b6c985b09c484d44bfa00a175c61684be877b0ef445344bf98d22fa4552841d20e612fc5768c69267610741308c5523b24e145d792c316d9315620e8c490e2a20448ee87fb11a64c344188b2d18c6018446d82191ec530b6633961517d12ffe1d68d8696a303145168af507e62dd2570cb511ede2b841fc8bf096a3283c4fa83ef14592c066a28732953321ec2ed44bf8e9a176c25f843684d709ac0174a8d820e589a53ac74d235d21be259886f1e3129ce3228ea694db2b2454c8a8d0a722aea534c6952329246e48d8a68942b29ec539853914e9277e54b889f1515190e35a86432149271e6b4819519c526e650a8f6092ff25fc7564913950e244c547498f9e5e3f140cc8e5a846b08d4535458b815e162a48dca51143214e450649098cda19946cd86c891c31acca8b48a382e64712423c1c103863d32326c64d1559210679f8e8b036e3e5241dc4ab0d99205640a8ee0906f20dc0dc81b71da920de7c381bb1d09205640a81b903623f1240acf4d036a3e1a2d3c16d094e15142d346e189561b42326c773155516365d3839316c9162e3498fe880d7271c4ef845513710106020822100d5010632689930c9a162c2c1806b0b1a0f94a5d866d0bee199402086c90c5e30f46338c61039a306a020c6750cca59fc9db80408c9b01ac0f0828e8a6f14dc367428f9bd2079e2f38d6680d72f540f3806b0b1a162c326828f0dc2148c920840e8dc3162c2c6806b03ce102c326c99301d10a3e5ea81e70b0630f40f3899300d6162c2c681e70b060f94074828f0ba23cf2147c1e718aa15c40f3901f051d190ea6284fe851f0f9465c8cc120062c0428a87011936461c45f884f0a6a11343078cbf08aa37fc64a41e797aa079c035858d0b160a3c29192410786173449e43c381d2103a147c1e700d616342c1858b0ae20f0c44585d1079a451c775856328da0b1420780e9051e246a1e1c1e700d616342c5946d081e24f407443bf8ede2aba0f3cbd503cd0a3e47089091232193448f41e783ce222c035858d082217343a5858b07ca0efc0748971051e0c0c89c43bf83ce222c035858d0aba10442e6874b0b160f94203938b227210c418182f905f601fc4b8828f935a245c694898e83cf2f540f3422585f20bec03f41e78b16163403581e7081603a43b789ac83a7102c074c2fd05fe01fa035c06b0e96074c5ea806b0d6603a436741d39ff2222a074c56119fe1574359947511161d2c2c685830cd219ac34986952bba101c225938b227210c419d8317062a396439a89d7005e351406582e680d7160c0358c3d03a608940f08691108e172ca2191270b061d3403585230b1a162c147924108024c7c5a88fdd07920c7c32191b10462160c0748c44851f08940e986910b9601ac2c183e523622a7c5f18a1f184e) (q (ReplayFast.packedGroup 6 0x4cea5adc66305623a448ab8212926f19fc4718e6e84bf0784457839903261cec1d8825f14b2555a12fc937032622bc8c7874f16b61a4412f4b5b83c20e645ad8695081e3b8a5adc937032622bc8c7874f04bf33245ad825e999324dc9fe839903c20b125aec0d716b70ecc4414b538eba4cea55bc68f277529665408aab07262a1a4f7c15102be3d7a4aac5d7235a176a41dc83b1be524de0f083990a65239e0f08532915f2f5499d4841908222bc74f81bd1ea522be0d981b11cf510163958e668733064c3a781e10732101244bcea707091016202875d2676222c0f0840526761acc7478fff00e6041c9fe81930e9e10b44ce92030d2a2d44a9f8dec8c2b026c2dc818a880b2f540c983cd081e1a5499d86b31e7216e47e7840f0d2a064c3a7933b0d66533c79c85b9031604341e683d303c2238c1f9c4dd1bd90e669ec8cc5280e0a6e9ed8d6683f71b14363899c823b31940fd872d1ac2039c08e41fba12e1cac8364197837224da0c9c1e105362adc5ae8405032639544578d3f289e4ff47f78ffb13de07ec3af864c832729643a48ab711ce0a6c3488193157e225a0c9c6910e9210145ae81e119921d7c7f780b9016e563c03b80752826493401380250d661adc23283f3041e10dc30a8955032e0e640c94a59956e239c202829b03c229645a98ee694b3239c52c8abf11ce2adc202829b03c23b9c7fd933b0d261d2c44bd459112d296655b829b14b12ade14d81e113d22adc5ad93cd15ca34fc6ac89ef0bde074469d4e75804a0074011826f1a3d2d6e4f492d916b534ee0c08aa296b70a6c4f48ab720922b940f08d3b263a3fd47de8b5b20fd34ee4738ab720924cec3a593fd157e40c473a90411a161744445856f015e545c14b8ea305ee13647448ea50862361469d8386a0832afc2ea8421214937b63268aa4956f41248208131004604cc039931d13d22adc059875f20892ade4f492d9053627a40f0904120924c746f6933b0b9a15dc7a5419783c22adc0cb8a80a09327a414d904783c23b9a822c1e115ca3bcc7a5504185363dac4f4829b19924cec3a6829b1f36239c818c6950d663d64aa848e793d20a6c0f08ee285370a6c202818d1f3a28c40f0875d2062041c7ff9407277238c40c48079198a0264107933b0d66589c887868f200a239a818c75d0b723ebc747951929564cec34980771212159c359867e853728c40f0829b020e4034a0393b91c6233144f492d915ca062404c8a3120621c8214dc18d03c227a474785b914621d7499d8ae50b9a0a6c2ce8f4b0aee41fa14dc75d26761acc3928ea30536436a818d00518ca41048188e68a0831b1436394cea0631ca4393905c9fc73b047f1501f9e8206dc7464fb583a23e960608eac84bf035c12f80d49efb1b449ae86ce9e4f3b247be81bd1f693ba683c907d09da3b3a474d07d093641fa423c6cf06571b443588648832f23a47748f27108e065c1958fa4a00f07446f14fef9ff63e6c5a94e31820e34e2542ca851529389e35f85d1084137b67188ded0346065c7134fcf91161762733c7291f9e399c0ca90069fb73fbc25a90b70c852afe35986b50bb12a160c08abe942b1c9480f4421855203dc66f95511e863a8a20dca1514da108420d8a84965b2cd459b876f16593c5e7ed80a09dd33ba478b502f974a2d8a815c27323dd40a636886cf094a1ac4241457d8e5615f27b3c26d24690d6e63c8b7507262eda156c35b055a3df41af903a9a171bb4378851b2b51306e81490510506396a118c2310451159e3358d0a88ef1a0c4f1423188ee08c2191c5670645239e60d8b6d15da239c63044a18ade12842a3435b855a0d741ad8f66a04b188c6a84ddba38641ca5a9c133026201cca4748a59bb622947bd4b1f9e3a3fac0d0905e9477090c51d4155963e056c0aa4b1f9fd6055c7824ad1a42a5364118489f96a6227c58f400980123eca270d36109c22b441f14f619ec238740ca8f4c9fe731948128b6c9fb71c2c38b8bb49dd33ba40d095649d6f4fec99b42bf857e3ada79cc74f2bd53c6e7ed8b6c8e733c6c39c4b099e52417cb2c8b089df3395c8158fbc942f425c79c8531212100267a68e971f5600247d449c5961e58cc59949c398ca0c744e189c50f1d1a7e34f869d2a311cb624d848f2129127e396849e87e73be47f943ed87da0fcc50b4e319fe638c47dd4f2189363c824aac955238e311216cc0f705b25542816c491092e4232790c49720e939f602380451cf9064e7f68fb503263c827edc3e917d13be6afe8fba9cab507c6ac4e31832a395265cce3119723f6a774cee9032e3be275bc2c31d6d3c9e4238f26a04b0e4c5d74fad97de0e4c5cc4ba598420e4c5d2478f89361e3a2c6c58d18653c5e7d68f1703263f8a191c4a506452c26adb8b1d16113c9e793832f204940ae0cc8f28875f01d41d7502182d2473280fc4d90a9d406e0b9859ea02f3f044384ecd83323cea65fd575228d253638c894c8caf40347d744ef8966046c32b88730bc213ba5afcc3708ea31da50bc3f1142d2d769918cbf16b91cbe387872e95cb3b345ae83f116e90fb61f983ed16bd0fce1f983e907ee2b9280ac1931ce53e867d08c7c92f71c744bd9620a027145c28a8c38a0072d9c620839317513fee05b825f01713f867f08fab032a392a7fccfeb2b263c720cfcf1d1fd6067c7284fe9909e) (ReplayFast.packedGroup 6 0x35b452e81cf2a9e5462175c253069d005639b80150e6e0bac21086eb198a559a210c73705d61bac6628775137e359a175c73705d60056210807700c60054399442183f643d2150c83906a60a841a842eb8536297426b8043089a023433a86a10cda3d62150c2ab042107ee15081fb0086113433686650bda166c2cc8d6d282e0abe6ea86ce854307ec4f781fb0dd60a6c13185911989098e6de95670e6d07ee2f5873703df05bc33686652a621b3a0d6cd4d19c2066468e4081807a064c02a81fb010206b466b873b206902060c9803d03f6015404081ad8e961e4c77340818b4e020209dc10d1a71020651887931d1d015601e819300aa07ec359813b01020c4cab183e104c6023c9df929e810301540fd813b032600f43ae86b30e964aec04080f72bee3b9c3499459277e0bdc1508ea3084212dc0d68345177e4c1a0d6c82b256a10c418a82af11be3334839408183f6015409d803d0d66020494f874b1dce40c40d6408183f61acc94f81ef010207ec3a580550d66557cafb41ef810207ec3a580552576064c01e875d271620ac1d1851d0d6622d436895172c26390457083771de654fc58e8a7c810307ec3a580552576064c01e875d03de0bac95a83150d66027c36786d12a2e222c349868f15c202dc21894f101020af4aca8ecf2a7e20143ca42eb832600f40fd874b00aa4aec0f7875d0d66159ca8b8dbf15c20bac7798c6517d22ebc5528c6715da1be494041ef8d661d2c188938b227a10bc415838700b214740f785d50d9e1b44812893e8277064c01e85a706261acc39d890929ae256417e932b0275169e04686b3031238c418b835512b224222a5c2a127450fce632831d19490d1600f806502590cce6e28d6884431b842d24055807a015477141fb807a2d4a02ac193007a0154747810716a607ec2e7822117aa0fca110d1d7012654540c441fb831a4cf48194055807a064c5188221020e2d4c2a5876917aa0ccc12081fb133a39a434a8ded0b4e01541a290048b4f326c632831d0e5230f409495451fc5152e1108107146200f45a9876917aa267434a8ded0a9607442d38ae11fe9169e0c9822114620c4c19a90048a97064c5ea8ded0d2a041c518803d1936319418e8c3d0252152c2db92410dee56043048d850dc253f22a5d3112a7d0cce215938b0b6e0632110c03d1d1d0156363868f1dee401473485e70b4e3f6471c90010c023fd201ec1e1007a015419982210162008ca2284e284430154110803c866700f402a833309c71bac1108cc51a36507452e43338cda19942a542218de21bcc375829b13de50748dc8864807b064c01e834900aa28140e7c29b0666297201ec0550de617e42fe8a05007a088402a85fd13ce222c2fc88ab2cbe138c1528333289e073a271c043089a19d433284e313de3bd41e689d293df27bc6b349d393a610c2502d67f00a927be7ef8d4c93cf332402ac1e100a924de2768e60902b4e0c6d182288e931acc7be42a7a73e3df202ac2a700aa1d244f345798b6e14b2285c17b02f22f9a202c275086101565ea88af168a0a9c0c9840b0626556c285879300aa174495a934500e60354502411d8d661a4c27b923d126d01566f6850b0f262d1440a8b45054e2d74a2781930a160d24aab88af0d660d3420583132ab60f941e5893724820d0c334868f00aa2a3420289ee80ab1e4caab8f61008e15e4401805514e2175427384fb200a0472538c51d14e23d2a5aec50b168a1e4c502c2c51bd9142e0c982a708162d142858cd70a6628146f6450b915e2d14153840b25ba342c7a18b5d2b4e142a5aec1930626556c35986930cfe09e45ae450b881637b446f86b30d26142a685c8af168a0a9c20592dd2b4e2d141538ded058a4c3c2994cdf88e6538a27bc4f70d6a53143674cd78ad2490220bc41717dd2d165a2888b115d32568028f4a968b0a9c58fcbd51de92a363628e4e94e316f42ff900493df4014632495599be2552304c6090da126a624384a52ca920ee24d902c8d3f19cc33d866b151915e60ad89ee8a97158c41d440194e215221ccce651d9a3f32157c31706220abc46f804f1c1a116a157ca87168a2a3a153c2a7054a0abc58f839880ab01544d442a783c2064c1fe83990a960a9c14a85790d660bdc20081930e96100c3c98ded126e0b12200c107080115e629986b304be06322a5c8e1073110063a586b30d2a589a1ccc19308064cea12fc74d2229064e12f84010de619dc0c9839907c2135c200819307321bcc33b83e11d3215e226bc043089a35b4a8c43998732088420041cf839e37b2200cbd50a960e64200819304be4cec0f08ee725f21da43a7869328b24a7c07b93bf1d4610847b384d71a160f849568c751b09152e0c9825f0e9e10041cc933b03c23b9c8188ffa8733097c20782af054a0e62200c25f0a961a7c0c9875b0802449ca8c4b1f8d661b3a2a5c54b03c2064c58f933b0e760ec48028c951fe6417a58fc54b03c2097c0c9874f25764ee499d8ded0d661cec8c783b11212535c7138b1f1fe616347da89c492131b3ca8b86932a31152e12f8333081e0abc1ccc6cf0d664cea12fc1930732097c48481e119ae152c9fe8d3e99af0ec452c8d571a7a065466b4d3f8cda199497a86c92cca3ada484c25f03c20e642a593fd039e064c379867707c63324216890900ee01ec7cc4cc98442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7562118b0e839f2b140e68aca835b00541ba4139827208c20cec13915a105761398eaa82b73fdc78f400f829e003a0a1c2ff0b15045e14981f0801f06e400741058e9e194a07ec6550c35029e3808d8c810f1c64867408581c2141a024c4910cc1010e7d78ee68073107464e4015802a078402440158086113401c8df5010a35b400a40858bd6012200ac043010e338405380850dd6331402494e91a9a503400a8043089a17dc0ae819d1b861dd41a693f9284e325a053cdf10dd633140218d1d0a620abc042c4cd1bd100e6021844d056635b42ef804900861bac6628df1092e021c6708de9099a039c28788451086208c4ee8039113a520468e808529d2353201cc08719c2010c6f884970dd633140248039014e4d94a0694e9020a3534699819d1e0e370c3ba834d1b5608fc6bd40a799c237c40218d1d035a14c40ac81a50dd6331400a85f90bee2f542ef85fb190e32146448c8b0df61a0c3ab88c123b6029c23794892436171c0a140a79be201240218ddf087a20942a88d7d22f5021e0218df10dd6331402486770de63a74a438d1d1ed63534298808707ca066c1f08a471422060c4f64087a8e2340c0228df100921bac6628e9d1a3a0564021931704fa125c01c8dc3128e0aac6cb81171af608f48764049808611346b6808703aa1c942978de902da01246fa8d670786005402185f70bf2029c9f18ddf02b6140c2668ce101fa51c40e78d6f1482290c3188a3e82b7010c21e8de91bea1264690866d0cca115c36688211046210c3cb850909ce13b4681915128e235341008ce0814f37a46fa80430cda199414786cd014e133467080fd128e26fa053c01518ca17dc2fc8c910c62324a024cd671a4200540218039089a17dc2fc87a303de12ac18e8d9728c2093411982531b5636440ad8049053643b48e581db10360af40538dff01a50a6e021848d27c6377a0edcd910092365c021803921da472c13e881b261e029a0eac087008611340ea8d6d078600542fc85f724f60c746fa83f31bd2010c14d81db146e115428184cd147e0a84670429b83b6005402185f71472115452f41db802a0f0c926829b1acd0756021844d1ada021c0ea83c3002a49ec18e8df5249a359c0ed829b853636f40e741d5810e0f0c00a927b063a37d42fc85f700861264926844d0de21bac6558ca9284e18cc1b98325002a27346b38d21149e0a6ca0a81d4863b00546d841db8bee17e49f641cf802a00f44df415d946e005451c4087878600542fc86eb198a17dc0438d5f07e5021e6fa8043089a35b41e180150dd633146af8c83039e17e42fb85fb1ace37c46f48d2102ba021ca4484a5236a15441d494611b22135c4e1408780860f0c3758cc5002a319418e8d671be205746ef84cd19c21bc40ed8ca10af615bc4318d1b10521e646a6947d010e139c99c8d0283b70f0c00a8c65063a1bac6628d671be205746ef8d210bf2329c8bd847509c6143442487cb03b50f0e2f696710567005433686650f461b3a157c0150bee17e4a05429b94ba4cfc14d428f802a296a0f7c01519c9074e1f88bee81bb1db4515406b87de1fda00ac06b002a12dc0f0406b80d61cda053cd971b220b04681406b83de0056159967f01ba108400a86f30bee17e42fe87350c5e029c0268edd03a60d3c99390b909be01ac2c188f111fa23ec48087c711e901ae02185f7051e01aa0e9c0a700ca007c095967f266a0acc05380dd002a2392053d67f05661cd421084ab01ba19943ad8015014e0f0c99a81d302da375415741d3808611346b68d130e4a0a3c0e943c38de60d441a7816d23f9029eb3f82b30e6a108425580dd0cca1d6c00a866d0de617e42fd85df0b0e166c3ec853723fa03a46ea834f16a2029a159c4210e6259c20eac0430072359c7598daa83a7010c2fb8b8517222dea06ec043089a35b4b3f82b3128e037439a8bc928b64ff46b3828f03a903762fc85fb084201043ec83c32cfe0acc4a3816d03a6597c00a87310956095c06e8d671af636ac14784ea83ab36040ea43c38086123424a8dd6856710843928f010e4a0acc00a828f08f10ace210967f0b32166c33291e10e4a597c00a866d0de60acc1e186c90e620d4a159c0430bee0aca26fc421096f164400a8043089a35b425b40418b0e01020e9c1d319da362226bc239046e36520eac0431ace37a46a68ce11a6613340ea44218bda357c21044b7808617dca004479808617dc5198a488843005451242b391fe23dc22a88f0814f010c22682b31b76336467b80a71b6d0abe75486770de63ffc15783e115c10abe7548043089a19d433284df0bee0acc6b88a35140207fc4fb41fb944628a44f58a21111e28720f3c97112960fac4d641d38096011467d41cf8086125424b8de4802b00540fd81e081fb010c22681071ada4f5a00ad671039e005439881fb01fa074c6ec804104c63b7a0e9c015039e03f49ec866502da12ac39881fb0cda1bcc2fb85fd0b3e049c4f791e11aa63b742ed876b0d9e074c1a78ef729e247f417b81e70bf226f44e8894113c211e449041d3879a062400e81d281fb00540b684ab0cda199407e8345055d03f6210801503f6010c2268675024e35b407e93d71d01108600a81fb0086113433a9403263a1de46b682a1a8e23b720e7c29b002a1cc437985f70bfa0a849f48043089a19b433b86650d9e) (ReplayFast.packedGroup 6 0x21d439a4067960a1b447448f8501ee1a4c26d80690042019c30884690b22442439e406780ca019c0348e94960b1b447448f850d26136c2f6859b0b22166458280670042550c74a803e960b1b442f6859b0b3203a47448f850d26136c2c880f712ca093c3088469004e4efa1b2ce53084610545f9423b83860d9411d945495e3179c7af4aeb826e1562497c71d125d19fe33f8d7495af1b3c6bb86c895a336e44a0481f891e133440f808a95971d047ca40ab85fe02ac3318f58958f19fc0a44ac582da091c6784a718c6e487c2b08732900f18d440393c129391b9e7df83de8887183c2dd8e1708861984ac246db87e243ac13086db078a46043734a578292043c5384097a47a025c06b46cb8d62201c6d286ca8e3317cc38c8e11133128661328719043a55323c8c6ed0a9109be3c88b2684d709bc135400d81c213b4006431d94ae286418e8c0a9577159c1734ab98eda310255ac1011f412ac67268300952f1d4421e4963953e258c55146c384961b0a1b3c74f074a0c6446c8a9719e225041b38cb48e7f4d4412392be8287017436686d10ace222432387311a8a250439f843706322a5c275852d0f9e0f840a1840e952f0c641d2853d12820e1a22bc45713d5185e54e8a77150e2aa45508617155d125e5438497174d2a36123838694eb24cc5588a750ca21a0c7988bf694cf45545338a749517317c4998c248d472dc463586a315e129f61f58b6a94eb1c044998757141b283445c4a71a51a4ea41a84a698d2a17ea532d5752cba55141a74a5394a62b5a530c3e51c6a1a5413690af1761297e42d851512c6297c5b48b7119022d9252fc741260a31347e08c6a94bb10c4ad1915488370a3c20d4a5b8d121a0c6474a5396ca2c148bf8b6e94a330645758b6b0d46315a527c9330d1242c4439883515ee31c422a963d0fbd1e4658b8b0f0a722cca34dc5f30f2118ae31b869b0c5529265958a6116d528368d1880f1825141e60b8c131646141c60f49639552283454e8aa122d6258c4074a47860a14322acc7110ab1197e0c18701060e0fac3ab801b1172197cb024a45884a2c8a521c1ad0e6d29064968cc6947f149437d450d8e3a143204bc0970bed125624a8a2a94734c3412e90b287ff0ffca818a38856f01d412782b69473439499993088d2f113434b4a37952e2b1c55c8539151528365548a87043a29da4f8c13717690e7631c830885eb090c17a839c8a13294c5288a0d148a27c42848a64946b1cdc19d8820835f06bc6124a33830643ba12fc17b03022a5a00ac01504bd284600a8cd6940b005473a4a01802a2a324fbc0151fb5255600a8954823b005408e469f802a1a7a02ac01500a9020600a808093df005479c49ed802a40824f3c0151965254600a895093c3005463a49db802a36fa405c0151015274e00a8f0c93a300549ba49cd802a361a4e1c0151c9126fe00a8c2c937b005484d4643802a190a4d6c0151d45269600a8a7493430054534499d802a4e224bcc0152c4d256600a8e6a929700547024343802a0d0a4a3c0151fcd250600a947292430054aa84909802a360a47ec0152b1d23c600a8f3691cb005475048e3802a3bba45dc0151d0d02d600a80b480df005403748b7802a349a455c01512f11e4e00a879284a300541284071802a01c226cc01509b1227600a8cb690f7005447140a3802a028a432c0151a91218e00a89da908b005488045ff802a17fa19ac0150669210e00a951290570054a664829802a57da412c0152985208e00a963e90430054a21436b802a0daa1d9c0150765206e00a8d1e8fef00548c847d9802a48423e5c015299d1e8e00a95f28f2f0054af64795802a22ea3bec015221d1de600a94f88eeb005443d475b802a45c2170c01505c1001e00a80068e4b0054a6346fb802a490237bc01528b11bce00a91cc8de30054a3346eb802a4d2219ec01506790dc600a83708d9b00549a2456b802a15aa350c015256919fe00a936e8cef005495d4675802a4dc2336c0152715199600a93768cc300549a74655802a3aba329c015116d18ce00a91428c6300546d7461b802a367a300c015221517f600a91388bf7005489245f9802a26722fbc0150cfd169e00a86f68b1705ec9e4457b874e2e7229bc41f1771143ead189f48a1b17cc3748b968a1332048b489988a0f11d46d4450380ae115a280c10d0add13fe5d49297184d13de20a925c89d7005498f44c7802a1ad4335867d098d138e33586730d91131e27b84fe837706ec7bb419d802a1a548928445033a00b401284c689bf269490244d7802a1d2c73644b78a1634ec547449797562eb44478bb2892b283c9f58a0681bb28b406e8a2e891b26844188a4088f31a546088b13247508ce1198a9e88af29bc1fc8aac887b2abc210d1eb15550fce28088c08787109459941058d2a09b408243a986220e1a1baccad1b4e330a1b9c6b9183905d60948174863b05ec5b042e3802a05ac90786f685b72d5c10e8b8e85b3314c62f911f18490ace8c789fc855f4374154c01501e60b6a150cc41023e2dca147c761161902e605c954b00ea0a3a14dc423176d093600a824c852700543be428fa8e202dc05c82e3004a3a2a126d54b05520b62119caab0aea2a82118c9eb083a283a100c01526ea10d20f8c9eb0846281a0f7c4a52139076e55683f71501073e55a81cf1575)) (q (ReplayFast.packedGroup 6 0x2e54258911f149e24cc439869507ca33ac136955482bb14bc010803b00621acc44585c90e7610443a88a7514d6299c34a86c927662da45b88dd116c9050e0338087007600c45bb888b0b921fc40a1893316f23d1c5be414394ba10b40a18b79160e2a6c6d487ed0a0d050e28a911b10e612c43598741085a294c1f286950bf6050c01687f926cd050e28a911b10e621c425883e50e021a5413681392aaa018452f8b5880431a3c01f863d0c1e00c402e8e171c4656142218d8f004225946e3922280cf021c01d814302ba222c2e487f100ce24cc0d38beb033a2a9a0d3d0b110e2213c3ef83311395067685888710ff621cc41a83bb126612c42088701085a1cec530830514be33fc030846f043247245948da91851019e3f8888b0b9200ec0188a9b00ce1acc5ef83f5085a1cec573819d0a0d064616283cd2a7d05760188c25010e057449983030062017419487df088631c20aec08709621454380852f0e8200ec018893307ca33ac1fa8c5305b22bdc43988710d2a09b41dd88352b1a42bc63b94e118e1050e01883eb15160ee4018888b0b9210443f88a74810f1c0401d803118be222c2e48411010e050c60b8b8b17f61a2418384cb00d62d1cad18afe82871044380852f0e82144c60c8aa317ce2dac3f8868914fa0c1cada82ad1492050c45f88b92b1a43549c28bd1073a2b7a0a1c8b502864a5446088bf117220fc86a815d17f22a4458d87f1095e1abc0608c0509e6073423784750c5e529c5f6415d8d12144c3808741060e132c9c2958d15a62d2c34a93b282872fd459e87f114b6132a043c73b111610b42e486b30a5e00ec018808725fa06745284087988e1c0429787410a26021c4b18bad18b2291c595408796160b6c5c18b8f15062d5c3578475026e021a091ce3b204500ee01d87c8815710e458982e680cf28341b9403b8b7e00ec0188c1917aa00ec0188c2300ce00c42e280ab007618e460a8a1b1826203c8c08a9b183e2344b0387131e322b9cad18a44815700c42e38c2500772f542df815d00ce050c32281a70b8e161c01885c50156048c2f6803b01f21f1201dc3e50c5e1f6c07880f5056a4604468803b0d2a103c9618191125a24cc6374191953e13fc622403b8c8a11b415a9181118611cc31c862f0d9e1f6401d8411226a2cbc6cd8214807700ec0c882bfa5862c4a15ac4b1216216bc54f817b143d064643991810776230c46882ad06ea06444188a40855b1a245c38756832332c44188cac8247050c32285870812102c5e586950e6e01cc17f83470bda159c87c82b4815716fc03380310b0e17140d3864508da050c38f86390002191c2a885df015606442f6960112c2159c09180f50e422b8410bd0772baa41f2091c5670c8a191c38f807f17964424059814b02c61f8c3908123042e2b844028e7d20fe23a4a504191831a0642154cae12b6d06462c381430bda06440b78736832319143238d45289a54c407884730ace0272055c5bf00ce00c40d3864508da050c323858700ba540c2f6819100460ab49b281ad02c649445088d452a6252f410980f10156366c5a88b088323050c2c395030b8a191431c852505520642156c1430b7e019c01885870bda072c2e2815d034e191423686390c5e171c01384830ade144437a87c522362be457e80ab10e621dc8c0841106d205dc1dd87b711a20ab45a881ab20ee133483e42ad93f620c452686a306e906462c385c50286191432386390b8e17b4b00896103210aa68bb818b090614020c8c56707c20f7c7f8831908722c4c55d415d8062069c322806708da18e42e3805d0b8a05745ea8cbd18be30ec62c8c2b18ae1a1438985f30d5612bc31787051b4e115443f8ce7214e215c3c388310f52187412d841109da086476b87ab23561b1c154415d8b0e17b2033c58700cd050e2c385ed0b0e1cdc031910881df1a4c25a86b5214a1bdc4d693be80cf146c0334031806217b40188b250321019e02e8b9d05c61522018c2970322050c03386450c8e18f43cf8693224e01742c3859b0b221cc433f80ef0a0a12e493b85c129161f3c53993b50b7a009c015802d0b4e02bc07b93431cf206244eb94f102ba0d5c1eb861716a20ab40188b55161e0afc4ca45058322019c322859b0b0e0a5c2828dd5214a1772282c2970b0e58b42ee429780ce191c0c886b3253e03dc2828ae900ca170c322805d0ffa35fc14b85ed09b21644415863111dd1416359929f03221a4c56b80f7199506460c885910bda3e1423980f922122e720c8c0670c7a265a0a1c14300ce18f40c885050286019c322863d0d263e14749847301f215ea282c50500ca018c0ee45058286019c31e819183222e744cb41919ad6019a0a1c5050bda050cb16806500a2007c010804f0a0a019c31e862f0f3e449c02e85870b221f044a89543070e4aac18183191c7a064430886318d2655247738825253d184648188fb120223fc47b88f50dfe1c620a1c5050bda164403391270a0a191c57485ed0b0e03dc94f86b30d6e01cc31e879f2a92522c3e784eb2962050a282c0670c8a191c07a850512ca0e9e1d387368a0b184494f80670c7a0084282859129165522282d2c300ba019c31880650c224a7c35990a501ea55245398505050e1772308c0670c8a191c6da89608a9705bc8ef406981ee152a033c6d11d123e1407b80670e66) (q (ReplayFast.packedGroup 6 0xc2447f880b15c23d522b7c84500f61fe21bfca710b060dfc35043238a36376446485830d4206b42b7832320720cfc705457b92061d442d685c30af516b65f38901116a16b45478137173116b6480911f10e2216c5f785ad0a2e1c3c2a891b70ab61c9c395846f10e21fec43991db116a1b043b58b991c86104493a45ad97de16b448285c90af524162e48c0c92032404481cbd517e124062bd85c717c91f1e31786390f8e2fb247fc7350e6605cc8ef86d08af715ec5f448fb81323e6a47bc17b27c9223e3178639111e2fb247ac70b0e2a313a477c3e923d123a63758d3880b30ddc02c4297852e2672471c48b19ea2aba15cd12f048e0ae21d6ccff0c7234b439a8561136243641d68d2488f31acc23c48ab8d6629a2454ce5b210e186460d8ed525ce420a43fc639256121d6970879326f518763b78aa488f3558cad6874b0d2a01443e5847911c5120e28d8dd905c6250a13fc72501de120c13f401d803a1872135c01d04d5140600e8500874f00741d34869803a2b5a173c01d05cd215e00e8a3e88f3007423c4105803a0412422c01d1795100600e8400904b00744f3481b803a388231fc01d0c7d201600e8e0e8ffb007456a47f9803a2c023f6c01d17fd12fe00e84be844b007411240e9803a03a23edc01d13091f6600e8f728983007426047cf803a387a3e4c01d1ba91f1600e8e2488b7007422d47a9803a36823d2c01d0f89051600e81448f470074a4a4795803a256a3c3c01d226d1c6600e8d448e0b0074434431b803a0c6a37bc01d1821118600e84608db7007440d46bd803a33f234cc01d1919198600e87948c87007463f4527803a2efa292c01d2899138600e8bbc889300745dd43a9803a2cfa1bcc01d16750d1600e8af8852f00742924279803a1122127c01d15d1079e00e896483bf007456e40b1803a22a203fc01d159d019600e8a78805f00740174055803a01fa028c05107fa1acc34986cf0d92095c02a80f9231e0c0202ac3130e9601942fe806500a20ff4948831301621acc34986cf00a21d2c02a40b1803a1acc34986c909561b3c12b874b104a4b7c14b948d0162478c32484e109ca18349a1889281630a5c35986930d9212ac367874b085a55d42d1866109c901962f6900500c901563498f430bee27bc02a40658d261acc36782ef00a20ff405889f903be3d0c03241df86261d2c44585d111562a9420882b30d4228f452a825d059230f2058c6930d661b3c364825700a21d2c41283fd0626222c2168301016201dc04086a10fe23a4a058c6b30e960f2c3be87250ba9014600e83130d261acc3a580630162014209cc1390bca342209ccaf11f1902c6455884515fa149c3e5818a80a3007418995e10d664b7c34980b100621e7c37d8f431d762cec02840b18626578435992df0d2602c49b3956307c204e4aba8a650cfa55142c3834f049e0c049db80110d9102c6445801d0e961acc3498c7f0f96238a032c74b0d661a4c2fb89ef00aa018e359929e80ab0f2c13c80b1003a1a4c270405381de27da028c74b00c2175466d8eff0c85013e2998e8f079a137200ec06319960072026cef1037a3b9200fc33506a1007602a88ef00ca018c00f801d009a013c028818900a600c4059891709ba0f34747812d030316442f6405180a224f202ac04d009e0b1448b405380a21bdc49d405192761d44477806500c6013c029891703be01540c080510d320ea435e89710812079caf2418191de014c032806303be222c359801f003a18540c48d7f07ae29a41e6865321ee0d14747405180a6245c35e806500c6077cad883790302014235ec8ef03a2264a1bcc91700a60194477806303be24ec3a8804f11160134216871915c2102c803899283031af44cf4053ab6224ec3a888ef00a6007c00e85c30b8e17240c5870506f2248c48e8919121e247c23a83f103023edc36d89051dfa1c644928787075210221bcc5c30b92171cad883788e0b170c2e485c72b621a6438283790f0f242c491891d1232241c79e891e86f3018c03281dd003a007c0c58379133e262423a897c80a30144026804f0f0d1e2e35985f68f0f3d3c74d81bd1f251c6613482f70d6e3962382c42d0e091a6621586988e0b1e944e087a28def26d43b689a68753014402783a884cf097413346bd92ba087449c46a38d6e2aea34cc3191b1519961b880588837106c6a546478d32575a1d4c3a507510de6029804d009e3a0a038c37900e118c638d86bc8c43148c3a685ba8c3b044c7a881888c233d8c61245fb957231122d6c77317e1074e51581d318f1161e31a958a8af71dcc5f7426b84d6493a283d583249d14163b98bb48a032efc2d344ff96d22eac1c98c4e894b2b942528a2c89f31acc3be44c78d5a554a252cae509460fac50744a395ca27fa250ce7726ae1cca241d3c3098d11b60c185170616105449787530b59110e6368b6f07262ec2147c28f1a950e760f0808084d71174135437fa4b20e741bf928c873b146c2504375808228d21b9d38f15310ca63a5888b08620e9418888d92586191433285fd070e2b142cf42e7805e117455b42db8d123dfa16cc10d24a10ad624d815f0f150ab6926804121b107b631084f926ad069e251901a833b129481286231fa9057634a8a04828717c40f6408795de3dea033c52f007600c40438067028600840ae8b81171a) (ReplayFast.packedGroup 6 0x1be77281991c39016e29980f103ba14cc0f0814b0a66058c7a68ef11c52002407f80c3027a1ec440e8171073205bca9a81a51df2016c0378082818714cc0b8839902c63d3403d80a98aa215546ae8e6080df01e4121823f1f5601bc7d3405b8bbe016c2be4083829614cc0b18f4d1de238a400480ff02e20e640198cd309363f2a037c29f068255d45ea84268013046404f819902b20022005c0f1281d002608c809f0a660024a37839880130664004800b00de3d340548551010502a60cc8119013e14cc004800b00de3d3407f816f034a3be41ac88991f4e3e7c06d8141115a1ebc97f8fd104b23c943e1849b0e3e178403640838ae2046404f8f9f0282020c2aa94771cc2139c90e8d5b0a9e13947928531099a3052041c14d0332046404f8533001205bc0d28ef906b222647d38f9f01b601143ce879901060e64792849b2a624d8c11e955c8107046404f8533034a3be40cc80351e4a442407c955f2aba1cc417895c31fa100260cc809f023254d4299800b0012503c7a6835f1f523e7c0a083592a72526c0ee81e102e20e64041879d0185020e0cc835f1f52036c022814106b2027c08c80350f5a5374456829105a5002604f81192a6a055c29981a51df2002c7cf808301b601140a08359033200d403b807501f20ad4aae8f250bbe0bc41148fa900120b0498a84590aa21e74054878d0732123c2b28e608453046404f8199034a3be4005835905e23c940ab8f9f01b601140a0803501861e743cc878d048a0bbc2a1848f1fa23d341cc8e610aca402a061c09f1e4a3e7c04180db0186514c15e8e61045210e4016861285df055c06d804502820d640cc809f023200d43d6878d048a22b424782d38bde3f4215ac09f0232239a005c119013e3e7c15a809f0232263c0a08359034a3be4299819902de077404f853301f20ebcaae8f25064a0d1c1618fa7047a0a0c00582f2856b027c08c898f02823e7c2999535056a03e451d955c856b046404f8533033254d41ae940f1e99050604f8119056a3e7c06d8140856b046404f819902b314cc07883592936077488481632a6a3d341af835d1f52263c16e89ba8283046404f853311ce05042f583988283046404f819906b2239c2ef8f9f0106011429982d305de02a47a68f25056a017caae40a98232027c299953902b2066401a816300de0504a98953500563c94aae8243093e0e0c3c78fd113ba14bc2988d5b08ca4d2c26480a91f4d0bbe2998f9f06b2263c0df8423262a1714792856d0b8e3f242768c3685a715441ac8137262a3d3215ac119013e3e7c02280e7034a3be42998199006a03e4a98910903c2052c0b181712a6a177c7a681bf0732126c39582d3294204dc15a42d3847208fc7d48fa705a60a7cafa42b5808a00d43d092051012047c1cd405f813e04640cc8f9f026a06fc24d80e7029a00d4023805f1f52179417783772a6a090c15a872b1e590bbe0cc805f1f52027c08c82ef0a66069477c81e10bbe039c07f814d006a0bc43688f1119a617be73085512015179604f8119033214cc0d28ef903c2177ca4d814d006a011c1ac813705e2528438f872b0f8654d2178c533048608f4a9a93531f4d017e04f811901b614cc0a682c1046e00d402381e10bbe17ac79283990936017c1788849014a1962006c48f0019172e30594f08707056401a849b070516b6129860d29924d2a2d0c5eb193d07f68048aae82cb07847fe8aa5032a4a340b281070b4206dc2d68baf026e312441b9311012616dc2e586fb03fa03422d6c1071c6206240498e028b432a945188e1b0cee20da0b2c195251a07840838a31154a289430a85a1020e137498881650b6e54a42d345a1813e48ac8394491829a00d4023849111b906567e28aa5144a16840f08a93251a3ff40d881951c3516860f08aa50b4219dc2d68c03144916b69468d6311bd16863a7874d0b4116ae2d58423083e2d322d5cb11084a2f5a0e0d5e71f3e3be40e08e29034a3bc22d0ca131a8515ee62a8c6689071d2c2414145abc21a4c0a2453fabc6281a295c6fb133a10d2290c1e12009135649a851d06511346295802e899f10642598183258e1b8c36b86dd0dca4a8a228c75b0ded0dfe17b82692c110cae018832b253d006e97a94bd02ee0f9400d43238a2a16aa186d1a32161087e10f87d511190ade215881b09d50a1629083210b4d08b6aba953082a709b4aa79503056e084a051c4b50145048e0bd90f080970c3445a857b00961b042f587330e6e05bc9e982590e96171c5638bd50b86177c3b5871f1a5a1914ad182250ff20da4000852501b203c42058ae11cfa2aec7c088ed1c5608b414980070a5e1f8c091823d050a3c840a94285850a27cc7dd430d8af6012c2e385c90b860c342cc859b044a1b445f28a8f17ce223c5f0430f8c72275c55d430d8bda012a063c5490a7e153a025cbe900961b042bd876b116a1d2c26487f117ca2fac2e685d117ce1fbc5f1837f0645012e2bd87f117d22a3c45a85a109ce173c5cc88b50d8215ec3b58beb17ce1a142f881370e3a10443a284b10a2e447c439887110ee20d442d86d5114e1efc936855b061e0c342f085e50096135426884cf038e1144041879b018d168654788b50b5a2fac8bc882710962e6c41685a08b5b2f8c2bd85510baa078428e88b50e962b1c3ac8b9917c2283c09b87c70bde)))) (q (q (ReplayFast.packedGroup 6 0x30a225ac1e10b92171c2e185eb088e07740789539293614941b69531096a153c90e806f031a53cc9728e47231e53ac3a4406f80de54d496e8a591f86051c0bd8fcb1f56017c1cc44b583c217ac0958109021612d225bc2911f7912d62a3874b000d12460af81571e75111e1b6840983c20ede2f5873680df10245728ef880bf0a5c02f81bd00dd017e7148ef100be3d3212fc25f08c90db6a98949b076e078415dc00105761b42198c0750d850bc60c685c1296d0b8eb2c901d0662417a15ccf151e260b0473942a98f720712147c25505f6093a11ec74b0f1508de1eb8652842b170c21b41f383c217ac2a741cf8c22308a0e6c6952b460ae2076caa7155a2a7c0e68a9a81a30d9454340c780021cda036d0731f02070c76740018bda05bc171805d006200ec00086b51b261724884807700ea03e407886d119be170431c9489035a3bfc063844722ee03b4351806d042a0aa40df8a7a80db0dc421c40018bda05bc171805d006200ec38f85df17aa127c03a80f901ea03c42b388890da206b431c8001018e01b407685a70af2073c1d28377229206fc1f1960913d6102406841cf8432222436880c70c724d5c317856717aa4f4c879836d1c56582472f840b082210b40e78509091a233c8ed88bd1451073e792955d07320a5c7308d3709da3c4454e823d05e206f47b2406d81f2222436880c7218a18e49ab862f0ace11cc07880f517aa0174351849100da08dc2bc84b50b4e112c44581f3003a1774b0488a9030e2b84147848b039d08de79282971cc2356c2768b41167211545a1406d835a03c407a80f901b21c7c10a84b52aba08dc0368fa8892306b407880f901b21c7c4f589fd042a124425ac3690af20dc41d744919e6608dc7b68eb9037a3ea211bc23705823b6c76c8e7309223a1224fd1090bd90d2e0238e2c85c717b402e829305ca1c7c43f800117aa14bc0b5805d0076177c95887f90c6627b4171864501b203d407893ad06960d2419f851d08e6159c3908eff1c7e1774445836907c22b84813904f20f241fc7c0823d009102167dd8fb71e820214746449d8e321b421e3c7430e2e0f1c87142a98a5e2f5402e80310ff221a48628f590cd61b34ae28f2b0551123e27086fa88bf3be4a428ee688034c4404994f3020e1002077c0ef0fc111662058051081d0516359814488a71dcc51544278e5649b2029c69300a5104e3b78a2487db18b4a7b862687d31a5444188e10bb90f762e08a22873f4e5c368439b86e24b2a1c1d2c30516262a1afc0d50d6a19521aec33525950d5e18582650d52087466a8d7326f222440de8784868314a422542f3895e1d1c13292790d5e2252177c689096228ca16ec41f14310b5658a8c5c85a7057c2be42b59fba3a3a153ca3112f103ce27e80f2852f000c7cf4291896e374a147c76111c50a2e0b68950850b17fc4f042838e9e0a12072c0e50c81097e25a845e84930a2c9cb4245a8ea0a9a114c7911429087e3a28ee083d70fa47ad40f381e6242205ac6ef016907a61ab863d0e6905662ca859700a9053e0c989ea829b1cdc3ca873481ff229407f413da46a276a071c6ed0dea146c45b838481a30fb498b8ef88153104c6a5828f0eda3302041ca85283605e4603405b80b6353a014c223052d000e00180290cee016e3a7874d096d00ae60480828053000c6a786768007016c6918002801f1cac1cf40038152016c6a787931e9a38a47d18ee300560c941a683491f4e3ecc068800300523f84141800f1f8a0b7447583591f9608fc071814f008e00cc6a79441093604f2014c2d521b9000e054805b1dc600ac1a48fb3069a3e9c11f8d4f0f2600a4001813c805302a47e580d100b63b8c01583491f660d347d3823f064a38a47d180e31a9e1e4c7a6814f008e00cc1ac835d1f8a0b740ac8025005207a4067807301e604b47f0852f050605344508fcd0f9a15143c48fc682b302a47e58fa31c5200cc12492151fc23f44141849d27e10346054805b1dc600ac1a48fb3069a3e9c1928d4f0f26034409ec3431f9903467a68fa906be08fc7148fa301c6053c02380031f9607ac11f849b043e217c15e90dd1f55000e7148fa301c63d342738003027900ae0548e291f46038c771805b1a9e1e4c7a680330056009c01191f1025604c47d9807b02da14bc7e680d102b2353c3c98f4d029e011c7e585e30f1e01242a884811f91034611c823f04863ea47d384531f5500ae0548e291f46038c02d8d4f0f263d34019802b23e204ac0988fb300e605b429780d1019e3f340ac823904863ea416a8faa82b33f2c0a6c5e3009204f627d8fc8805702a402d8d4f0056042c084813d1f8e1bcc00385bb297104f60548fcb1f4604f47e685e300b638a40718d4f0f263d340a680d100e61bca0a6c4e709f63f242aa881e827b02a47718d4f027902a602d80a91dc6271c0a6816b06921bca0a6c15901523b8c01e814d0e6d056605485ed029b02a44e38ee3027b0d0c02d410382da3d1207fd043114a3e1c1af906481b70f8c33591e107b9030e02087368153348c02d408384be2b02036ce4503323c4a02dc05b0a66002c03780f103ba44240f0953902e254d41cc872b010601b42df87a5189d020e054853280db01b429980f119b901b602d853303c2177c005806f020603c40ee817107323c9424d91092a6a1cac036817b18b5) (ReplayFast.packedGroup 6 0x79c0634013800a027c5ea8aad0da218bc00d80ec800b2a9400980050d1e1adc9094005954a022c0648a8f00262a7c5ea8aad0e0229dc0028a6f139e1fc401d8d9311722abc4718aa111362a72002c013000a2a8c3a68a9f17aa2ab43808741013e08349448507155218bc4ce85bf150e2a841858513024103260458aa5062600145518821000a2a8c2e18aa117aa057a045caa5011627ac5408a9f17aa2ab4380809f1536466c08f88bf109e00ec5508ab30a75022e55280138116435c002c09f15362f545568689153e1c043a085150962001400980c9029e4a541f2817d0b8e2a840bf8a8114d6455ca7f8a87060a1c742e490b101fa1974438869b109e2aa4315844515560ec49c182e32b1105fe5ea8aad00260014927844d022505f635980048193004c002874b17aa2ab404f8a9b153e1b04134844101924a548c78a6a829f027c54d8a9f01930c3445c401394de2f54556801300370fe44f540138b52027c5ea8cce800b027c54d84b117aa2ab43448741153e2abc0098a770d5a006c54788e304ca00145378957230e546c8c24005813e2f54556801b151e004c53b8a9b0d12238c2658a8117aa001421e408b97aa10f200dcaaf013e2a6c5ea8aad153e1c044f5808b0da62a843b6803b1555004e557809f153612c45ea8aad0d122a7c15e89eb029e1d3c00d8a870026022e28181da80271c5c54f8515013e2a6c5ea8aad0d121c043a0891512221b4c16d929514162a840bb817f02fa230445f88b92ab22a7400191db0bea113c3bd80130f3a20bc064808b1a023b64453847f06062aa42b5861f06c63a120a7cbd51eea2a7c5ea8aad155e027c54d868914162a7494a88bf11821c043698aa105b612c428a8741151e053c554847f233a487c489414f8be61a9438983bd1101028e0b7836c813f2f540518aaf013e402455240a3814612e40f5809f154a2a7c8938aad0b9a2a84359805114d22a045379287117e213c4a989ea814707ac04f8233029e028c0cc8a9f013e07ac0a780a31546203c8c088c304762ab402887f115022a9c341920d13d508ee54f8aa3013e203c43887f3109e21cc25981eb0466053c051874525d2463c3af89eb07fe29bc53b83e501862a048bf838d0e12047c1918aa70d2e0ce2051c5d9155e2a94804869d014612220a7c09f03d62aac0a79649155d053e028814e8467027c0f58233153a1d3c86380530c6a09fa119c4e70ba907ae8938233154207ac3498a8f013e2a9454f8aad0c9a222c3f88f4308222a9c11e868304b6278c54083ad065222d47ba95b5150d08ce0f58a8f013e2a9454f8233155a19342e885cd0fe22a745518aa70d063dd450542338b9a2a8c2e88a9d101e21dc8ee89eb11161044a57896d0eba2a042018a6e83d72abc04f81ab954a1dbc0d2cbd5155906662e88a9c813f2a7c8938aad0e02066455781a5153a170c2e3811315462a84226880f10e221dc8c0884f0f6e230c0f58a8f139e29bc01886b3253e1394555809f054a56244f58f750522063425d81aa83d7069454e9127155a2a7c0cc8aaf0b862a8c407887110f2171c550870100620144976873b155608cc52c862f0e5d06960cc85c9155d06668938761006210f20afcaad087a05462a8863d0c1e364c073844d243a2a742b8859119fe2a7c5549247253a2532073c0010e79022623a85f3095e1a2435587150a261c0446088bf117220d441f91db12ee213c42d90a72982134c279916b011214ec2ad90e701ce08ea089ca9f0e02170c2e485c715462a745509013101e21cc43883bb23b6213c29a85710466044c55387330c5e18dc4cc8aa882271a0c913860282130f94666925503b503961a9889307a2044c34882a680df13a499082d70d2a0eca023c033088e54e4a4d953108e61b442b3857f22661922022c0c1166500d601a80c1166e1db459a4035986e1db461a4033aa620774223806f06da54e4a4d8525008e039423993b5006a011408480330da207842ef85eb1e76425c248905707320694121907f1e22103c84a95171bba1a540f690290b7e45da022c43d0e562dcc63c8c7b184202948cd8af31172545cad190a70d62042c49540358212011421e80d903c2177c2f58e151cc6392c7328491006a126c12191cb01823582097cc371e9230d2084c47301e203640f081cb276a2f7421e85df0e56057c5b9812f18f23084052919b1ce63afc45c819902120aa2097c15f0e5637dc7038e01006a047c121849b09bd042e1e18c7a821331ec21182f481cb03c47638e5108e64ed478e906d2a6a159c36881a520be412c2078ac32c12545cad190650d620b0c00895971645011e037844717aa10f4a9c8bd50256042c08493fd051a0464037844703ba526c292836d2a620a84208812f08e616f47a684b50ace072c0238fa116ee31f40f581a917e61ecc1f091a3081e4f246ee8c36808f011c7d58fb302a207840e58fcb1c521b7c01987b30bd606a47e6849b01c904be0bd8473025e12d616a8c5e85430a349fe81dd01e206fa099c435239e10da037cbd503c217242e385c30bd6111c0ee80f12a72526c292836d2a62072c25a813300de05dc0c6917729e64b947238613099a29641ad8fc320064acc43b87b7054213841f28b5b16a113860d4811f0e562d544c88b6885432dcc15083f7035113367bd906920da3b1c83784ed0aaa)) (q (ReplayFast.packedGroup 6 0xddc70c40e7884a14da064c1d5166d022638e920927c9014eb0f8ad8803f03f42f6801f01da03f4073807300f602242b380c9024e05d402985ed0252007c03c852f029640cc19283b91de604e40408b131efa20cc49881250f4e20640a88119000905463b983fa824f03f400f811681cf03f400f80e7022f17b464a40e7822e03f42f680e6822f0c4c04486d1024e007c2b383e1206611cc470873b047a1a3c08b412780fa01d40898838822f0c4c084802503ae135a07ec15101f9039e00f80e6822701543c382ea81fb0224370801f06261b443a78351107205cc02a80fd28d2169a07ec31301121b4441c86e10ace40cc1aa80fd0e9e160408994ff073614741f485dd0d6a09144ba411386260224368883906a2007ca4640fd81121b8400f83130da21d3c07e83510bfa1f0207ec16d0bfa168a00fc08906261b443a7801f0112159c18983e1022e545c08983130e9e1a8441086eb01f9044e04481170d9e1a4ca8b8efb0ace40cc18983e10bda044c26b856f0af20de420080fa822f02242b39033057e0c4c368874f003f1cc400f4089811205f40af87328113045c0bf874f0112049c36386c5033217e4819419986261d3c22485a682ff0c4c3a783a90b4d045e044817d06261d3c0bf83e10ce61f4408b8293069d05fe044826302fb04840afc08902a30c4c3a78334824317b480280ed81022892044c31306a2022409086b32bc21cec0a8815f076a25acaba80570d2a03b436491030c91057e18981212bc21acc1a8808902be0c043f686952415057e09086b30626578439d81510112057c81984d70b6e1f441aa82ff12e9057e1ec888a82a30c4c1aa83510112558c1f09575022e1f441da412186260d54948812107c219cc139811700d21f4445880dc82430c4c1aa835101124a44090923b20665454aba83010ce6138c08b80770fa24e7c30683b5048e1af40a89523089215320a8c5ed2675048609081510bda057c92c8c9482bf4b0c21c82fb0add054609083130e9e17f2090c31306a202243a7812102a2169c1bc85dd02be5234147843882bf1ad41bc811504820f643a783770af218548bb858f140207920a8c3130e9e175c0a7c3790b4d04862f68112823327c4627411383c212fa084c2112a1503f6a4183130e9e062ca81825119f21f2a076c31314d209e410194632a0d039e948933a81930c4c1f090332946058492a409f824e15143e2408984aa11ea035c16d097d014e1d083a300a9006ea4d87c2800b001400d8bd50841006e002801b154200ec0d5401b800a01ac6968aa90e261a9400d8aa30a2e014c54e911308ea21cc27791db154a266431780e680a715440358d2d00ba014c54d81a500362a8c002806b1a5a2aa44f58517223646044688831118621cc8ed88710e8a1dbc8cd8aa51502054407392c3154e18bc54386ff117a0d849424005813e00140448bd5155a01ac557801315561be42e48a9d0b8e2a84359801b154627ac08d9181118655dc5378f59093d027e55780890b8e2a84002806b00262aac3878bd5155a1be400d8aa30a2e172454e874513d6046c77e887310e2460455483bb10b6230c04f862f0c6a2a9c2f886b90c0a229c1f281db03f20c0c1a7409f8e1e48a4687872720e102260358521154901ae5ea801b000a2ab40358aa51bda1dbc2c18aaf0d661fc455385d50dfe00142c18aa100ba165c2ca808b013e1f240448a9b0d261e7c4fb4089955a006c0448aa2813f00142c18aa1155a006c55190a51536022622b86d280d72ab42b880050b0216442c9858f15422aac21e806b01122a6a045c0e92a2d0226359870f155a1be400d8aa30a2e447c369887310e2476c42d8557011602242e48a9c8117115c34a8f5901d2015431f88830c762a9c54e92d5155101ae359801b1546001494f91b301d2089412b8a6f14ee0c042e4868b04ba03dc54e870d0d5e2a9c2f8821e8037006c002851d01162a3c04f87f111162a9c208806b28f60c6c38284311502568c4068a6e80d7006c44586b30e9a1bac0358a9b0d2617e2035c5b902ee006c0028759155a027c3f88aa70dfe1a0c2f886530606222c208808b151e1d0435985cf153a1d34257806b14de1a543bc801514ee096c357916521bd027e00d85c30eb237b2045c01b1116001428e808b046e16f2045c0050b7201941e48652811311bc23a95df1551006e0d28a97000a1d645568aaf0036164430e401b800a1dbc552801380022e72002cbd5155a001400d80131546173c1df4013953e00140448aa10ae6004c5ea8aad013e2a6c3b78aaf23761fc45534089803600145ea8aad0ede1744557401b8026001404f8a9b153e2a7400d87f1154e1fd44138aa30b9a2a8200dc00517aa07f2009c00517aa1932002cbd5000a006c21e4005813e2a6c54f8005154e11545528bd5155a1c0401d8aa10a26004c31787d301da369c2b888850002214c29d89eb02320422009ca9f013e2a6c5528005154e004c54e80e70ae217048dd8aa280272a9401d8aa100362abc38a8005154e027c54f8a9b00261ac431c88510ae2039a009caa500762a8400d8aaf09ce004c04f8a9b153e0014553845517aa2ab45548617011211d494a808b01ce23642cd859914fe03a4368408ba72e4d5c847401b813e2a6c54f8005154e11545528bd502262ab2009caa52b4629bc00982f905f6) (q (ReplayFast.packedGroup 6 0x3822006c7930019011675681ad058a3a5c3c99014805312cc94388c111725644565400997aa00ec02d80290012171c2e285bf096a2a5c0bd81ab045e072c7ae858b10ee1efc01a81c50822032201acbd5006a0112064cbd50b8a016c01485bf0b8e00ec25a81ab1daa340454b8009037e53cc0c6822f0b16460446180e502124c04064410997aa526c01d957922121f0c172831301ea11cc1a288971f0a0f948e98b2e81cb162c43984b3084a2b2c0738af7260248ecabc405f80be3c9202dc24b0bd600a400485c50b7e15442ef803b2b4609441a5805b031a53cca56953929360394a5e801b0212011c062820f051a052c767907d20be41fc8138d0501c21cac24d823f29410426a5e95a30d6e0c4c093810902d2089412240e597aa0634a4d953904e653ccad186b724a6103c72f82ed044a0b940b4913d01ca39c49cf965c80b72f542e2824b0b7e171c014803b04a2568c004805b00662a5c0df817b1d2e3f2c12b840b079218047e484ed025d095e5ea8fbd018a2b84189827307c10946a5b800284972f5401480090b8e17142df803b045e4ce40018a3122ee090c04995a30b0215744158501081e3a3a117cbd5152e13741629253031a007ca9f83f71569048e00182c480532f5401d85c70b8a16fc25a843d02f630d463c8c7d0e1600a459a8425045e21bc2c08515188500a65ea825b0b8e31f401d843d0012171435b8123082240443a792f5297a092cad1840f068e09441d1802904860ba4a9884dc82472f5435b85c718fa00ec63c870b0b8a30d4355843d0b7e12d40bd876710de233c46586d90a2a0eec8be8c430246073c8ae903d043a46cc637825715e9096e5ea85c718fa00ec63c870b0b8a30d435585bf096a10f40bd829b0ece21bc46788cb0db214541dd917d1886048c2c081cf045e457459a95a318de1adc10e8af52366095e226862f2b49094635b85890b0a158411281e30d9e4d7c368424b863210a41c24243a96e17b2117cd35130500260048793035b28c402d403397aa12d2006cf9712fd00265ea80090b8e16fc006871f0969003600485c70b7e00ec65d8bd505a90026004800d02c643e2006c5630bd900262b485bf001214cc4a38e8e801300cc004805b0359002601981632a6215b42b19535001a05ec0018f251fa60e64aae8e291de237e4396872b04860024463400d806615b42b185510bbe3c9414b8e6107320034396886705a500ce5ea81630b7e0634508803283cf2f540f3421d8d6e1a4c81e929f09ca136c17d952e82b722d40ad41f980824b0a0f5cbcf180107669c79520836b1a3413341a781ce032209acf1b144904765af8c5281a30d940ec80d0817b059c4a040bb8eca17840da40198176047415e83b9003102ee1dc876f023a069c53185df0ea202840028d15017a02ec03086390e6a092c6d940bb84ca00145dc91d910261f9453183b9057a10ec63b86a9043a1c6c81d82cd06de08bc05d813524be524205ec265077234545dc91d91026476c3f28b77136626bc050840704fa1a549d98c770d5208744e48357058e18c41668391071e124c05e90ec834f0474531876f0bbe07ac1c681f907ca0cec5dc80a1000a0c2c4e48d2918ee317c67f8d2d06ea194c0d341f9823a298c1dc82bd08761dbc3a881f883d7047453183b9057a10ec3b7875103d607e600285df0aa60784b398fec83d702841f28a6304ca030c5dc800518a60b7409b871d18ee34bc1b741d38b6e0b1208ec77304ca0ee43a8811d03f2222c002841103d6316c0e98f3083d707e44458411000a04742ef8265057a0ee43f8815b03d62dac53e8c570e060c1c34191d483d70ee43a88f3107d6128a0adc88b0e9619b418883a52586087c49a81eb0a82056a0fcc11d0ede177c13282bd07721d4499d8005086e238c62f8f3107ca33ac46c86390e7d056e5468352823b04743b785df04ca0af41dc8751267610dc471815b16ee278c3418c710c7a00fc39a81f9071a4e520adc74d10862b449bd411d8ee6177c15e83b91116173c2e6800508220474128868902b619b428e821f0aee30cc2ce8def05e5087e49a832882b70ee43a884a52a36095a08ec88b082200142e787730bbe0ee408e815b0fe2087a0adc75107721294132815b02f227fc23b8a2682b709943c0881323ba20fc46286b916de30bc4f186af01821eec32785e709e104763a682bd023a00142e685cf0bbe19b428e815b075a15dc619859d01823b6a0adc6930bbe0ca4639815b0aee30cc627859d2be10946445841104ca0af41dc8c210fe2094426a866c84af1a2417984cb16c909465b18477183908ce1198cee83ff17ccb36415783fe1a1c383881310221f743f98dfd23a2249c19b81571a3108ee183841d078108ce0ff86870e0e09841f38307102620441dd87dd0fe642d46fe91d1124e0cdc24c8243118d087e0c98a2a82a305447a98e9f03863f92106ccd10bd9080eabd906683fb05b42f641eb80e22b4443689d083cf17ec62141e584b252320edd30f2b46545c35a80d283ab34c486541bb883a060c4ec41aba3ae000a0d2c17b23124f920ccc76d176905fe8f3848482fb0c2c20a85170cb64b4428b963482eb48749c8862482bf0c4c3c9835282a338bc0db81ba82731e4cae48892824f0c4c98d4125a8420b4499c82f70e4a4c3a08cc55f133903f619d85a681db) (ReplayFast.packedGroup 6 0x1ad43f08ef902d23dc4a9881dd1106159c368824501e224fc7b4817f0c46361431c813323560e2c0548f2687330b443d18ef8872317040c6818101ba00ac7de407d8b82063435a807d00ea01e4a4d808b03020bcc06e802b1a8204f47714385845a007a1b7d411110602c445185ec853f0a7c0824365973a0d763988000867b18d42c3938329390c6e1d6832884e309c413a835a85f7378c674901e8593282c32886812c2e0b2210ecd110df6099a034d0bf08c6087403484e482b71cec0ad40138b22004a169c2fb01b90ab62f5801e82fb0e7405ec31b144901c636885cb0d9d006600c8a20801b05f400681e105a60c4c3a78071017a17f480240bd8e9e175caad85a7200a0ab406780271d6901c60f082d30e9e0b1450885d7158e02f42158b21143e15cc510400d83c21d3c001812306ca00346f38c0300e200f2169c74f1e962894001812306ca00346f38c0300e301c450880bd0e6d05f60be83131042078401e874f15a2048a132cac702450926189874f258623641d28285017a18f429e838682fb05f414c8a252ac61dcc50f8a2f145617343f883550b9e28845138a1b104e2872118c6ff0e02292a0efc03f01b905f62098298803300fc06e801902df05bc2e18a2480330064511416f853200fc229401980320a644f58a0f0e8e222c217803f140e28ac38e816e80330a644f58a0f13fa099420c8019144605f451285c9143a133c3aa836e82fb077c507401993fa0a6450785c3003228920b7c6f902f900fe507816f13fa00fc51281df80320a62061c05d02b24b0c18883a501860d720b7d5a305321adc3e8803f144a283c3b78a2f144e27d445a86ff140e4a044f5403f807e0a62059c0010e620eac2cc81df0da100fe0598031143a00fc50d40b38462008401d8a21006201742e486b51436289c16987a902ba1a546ee95a302de37844b480b311c6092421b85c1031a0a4455e42d38dfe0bcc36983dc846308c42f6859b0f5217041798d11031a12da118c03114360a6450e803f8d1200ec5108a0f0042289c2f886ff007e0f9417982311446046c43983bb13aa54444fe4231941e0bcc25785c305a608c4ad186ab2aa654944fe403f8d121b4c3ab8a23118222e42e1912d145e27f4355956d0a1d0086018805d0c1e00fc31e8e17094e4ac439a8021245e0cf21bcc74d1c661b321bac317062a149c21f845a86df145c2d94369879a007c7ff43238ace465c271431b88a60a6211ac23523ae0f8a17dc369003d0b6e00183650a650b46168807702d20b6c2f585a485b70b6c2c881e085f33e3c6258f8a85b70b4403b85a085a317aca0c42cb8d66022a140c2a71c6a2d52110c49d044102960528bd90502395a150c5911d7a152211ac273247907ae2e0943d229e51ea072c3250b8616fc297823508360b2c536899b03d603940648ba325f604dc43088010ab1032629780c881cb14bc16580e5181d08d62e1843b0b8216fc11a82db06460dbc54a42358b7e170c2e0876d169e106c17c831b05f60b4498685130aea232c6cc90bb054253b411a42db969e0c9420d837506de0c6c23e8f0905b50dd65cf8bfd1632144c6e683c686df2d3c1f5847d01ca2d221b6c79309b90156255817300a90d963c982c486c7127438c91df0e790d8621a886508710d6e3a684d10a010d5e2da870482732f5409c412f97aa04ba1aacbd508b1073e5ea81ce86972f542bd40a997aa02a21a2cbd509450cee5ea84a4846b2f5411a433997aa0d6a19bcbd523ed0c8e5ea8a3686432f547d040dd97aa037218ecbd516a10c6e5ea889e861b2f54572430b97aa2cb217dcbd517990b2e5ea82ca85f32f544ef42f397aa2b82175cbd512b10ba65ea8d9c85c72f547c442dd97aa3caa16dcbd514050b5e5ea8ac285ab2f54449410197aa0402169cbd50aa50b465ea884c859b2f54ae242c797aa2f12161cbd51a8d0afe5ea8c6e85532f5457a42a797aa2eda150cbd517410a6e5ea8b3485332f54516428f97aa30d213fcbd518a109be5ea8c5c84cf2f54207426397aa103212ecbd516e9096e5ea8bc084af2f545bf424b97aa2e4a117cbd5178d08965ea8c42843f2f545c44209a112420c2988f2e80ff01fca68880507c6130c26281d5864200ba0d5c5ab1549068e77388e91d1d05661d281ab03464b2c1fe829902b2075445a821e83ab1a544aa415982b20e946f04159a58606ac1d281a325960a7c0ac86e10b3d05660d583a503464b2c1fe82090622194c0ac8ddd02b6174a0d1c1a3258501ae0b4806a83574b0c1d2831106a6068e02e828a83232f5463c418f8b860d64380852f031e06440029123194506468c78bee831f171c62741098212154429785df0b3a1c0409395b507ca0fac5b98a57000a15cc09b81d4824f2a24072812707e22822093c1270a0a3192093c5c30b922f4c5e18f310ca2282a084cbb5082a0012072c7010a5e22bc0728109082e0c2c5448a0907e2063c0bc90a117a6232c87385c11785042606487010a26039438a8417021228241f88f0a8213039420b925d092903965ed8ac909ee246a064c76d014203243b985c31e95032629c870f0e02144c65180c907de2b6c54389a32b4609ba064ccaf1945023e1718f0e8107159c047924880572f5418e802b0eda020a02dc19109b900360d68ead008a063400684dd032206840d18e731f22))))) (q (q (q (ReplayFast.packedGroup 6 0x345a084c2a310c61da44e641058cc60ac4254821281cf28c40d140e5800a379c022402b93d200ac19d8067000a3b8c773833327fa19dc17d40bf82c6011a042c473276900ae4f481e10056222c3b485c30e960cec03380090bd6177c0029539008e01cc0b181691df219dc7658ef9010604f44148695099208a426c85f72b6e44c461d817b010900ae19d8067017e011c03981691df2568c015861a819317ac06340bf867610dc47190728113176400485dc80d3019c00281d105862fa4033819300d200140338179026a1fc4445841116da23bc8ee88c50d723182034cbe900ce04d45b68c69000a05e4381841d05821db411d881323ba1f9446288d3233620c403487630e2e022434786930d2a32444db823315f502265d78c6311b618e4365830a80d31d9c325875680cf077c01fc03f0032171c05e40638d2a220c1b786db05fa06ba025c5c700720e345ce85c90ec2170c3f8804b00c6019c3a28c271872404c5b38ba9187e405c08d406380961d1401c85df0fe200c41c68b9d0b92018c034964d20260afc4bd827e80d308bc1638bb104b6203c3ef8871065e3fa2031c24b04ae087c8dd914b1259012e01c85c3071a2e743b08c3b00ce09ba01cc00500c602840258fc3115e17042c686ab06721db45da80e50d6e16fc27f8101252e232c3bf80dd0072466c7b781cf04e61df2031c17d0096170c7e1404b80c6012c45785c500c6028419c876d176a29642118f170b1a3c64465917d0b160372031c04b0b8e05f2025c4ff011202fc02580a1026604040dd80048097022405f84ff0672012c7f987730a0a2fbc23680048097022427f80c906720694025902f00c601a42218683020a2962064c0e702fa171c0848fc3026e0322084c0e70b8605f2064c17701ce2964801833907723c0c18381831f86173427f80c902123fcc44580e50822063c09340e78672028478b876d176a04044578a59200606641448fc301ce071c2c641998672028408083f701b905de7d68f02826f022405f40e7860a0ce40d2874108464a5c46688cb0ff6216c8be880f1f8616fc07284ff0d6e144c09b8fc12b1a47242ad8c6d18e6086423786350c5103962e0858d138a29642e1843901ce05dc072819901ae475c42a4199867603044f48ec881cb400c0728f0282ef16fc27f8a59138a170c050825911a21ef42c6843901ce030419c807f02ee072409b8198838f170445741a58df20a6a05fc17d09fe29642ef80bf16e604045aa894512920d140508395072e04dc42e885910c2463c44585c9107e45f43df89c5082216346d6926b11ee0304238949f038d02fe27f8a5906721c0c3698ba5017e463c44586b30b92018c4e284110b1a0b24801806908861a0c082c1a51dd902fe27f83390e061b4c5d285a911e61772044c4ff0a2e296404480bf02020d1405088590b9245f4889858c817f0ce41fb8eec8113296419c875303b60f9427f85170b521d044578ff3231e1dcc28289c516e60c142ea80bf0a1a04144558c7302ee587431a80890be2110a05fc33907ea2bcc1c9828080970ce43b086890bbe222c208804b0b92463c2e3858d14b2271427f86af223e03044398871225620d441f8d79017e0bbc19c885b09fe145c52c85a90e820d1419383a90eee2ed446a838f160649b21d4c7fb0e1e1ca4575890d17624e7c24b434596e6109c5aa42ef86721b4c391829b8e062dca025c04b03b70ce41a283eb1f59012e44584110672296421882ef0095049609281da83ab3cfc14d41b9863e0752036d0731f0201b40dc94b71fe90e8e18c80da8293051c0a480731ac90e8637d80650a3a0032198d4f304250a16142873684ab0954198415f8e9e057a0f2c73103c9096621284c680ab096402a434189860d021c4d19b095e0fca1c1d33905f5060e0c1865f07d60c1c328864f078a205ca95434f823e3c14a038fd702450a3ea79853284c3028c39b41af821a04546719493071106a6021801883234ee42f6415786260d3a05cc191000a02e443e876b24b61afc14d828f083e106406082a712060c6411a81e105863ab205cc0b911160c2c0c88005034e238c02e83990632036c0bb888b18d228bc002967303c22ddc0ab86b50fa231c435c88c30f6a06a408f8c451046194c2eb4157800a30dc11a8fa481730644445805d2b46055c0688273017226f439285d8817331a4002967303c228bc0d780b91c71055e445805d2b462bdc35b82bd000a1c7c1ac87d118e20e0c5f9826107322ddc1838157258228ba1c1c6b7070506463b08005083a1094211819107462fa418583a1175d0e8e3b088ae83231dbc3b88191000a10743b78423084a1d84481830b054e0e8635b95a3070752f41c1826687334dec961811915a10e0e91d874f0fa20e0a058c0b11cbd066e8398f2f03363f121c8c8b100310abe566842515ed03ce07982ae85831db49ee42b9963a0ae41968ec7206e0b04825438ba6621b420bfc66f0cf6341a099cf8312050166807805881e305a40b8807b0a921f9c054d5b703cd00ae3a7874d00ba28c40158d4080fb1ad403e82f3015217b42c9858f011502a603e82f30d2a25a435a95171bba44240ee879502d217148d2801906a20c3203ec3912a7201f42e0818d0d6a171400c83990152020c6e780f50f2208a441440a98b82063403e83912a72171400c8399000a) (ReplayFast.packedGroup 6 0x169c34786fb00660a0c18f83d505ce13142fb40b5816a005c080851d11160bac0324101816a005c11b888a81f7020405e40f38cd203cc23940b58a3a1c14a3d80b50a3a03ec2a6851d0b9a0b442a340fb8a3a1bec081874b0e0a169c18b81010252170c3a585cd00321f5c69c869f01021cd438c8a0101f5040e05a88f8820302d43a5851d0b4e0cfc2a640b58a3a1c1405a947a81e31cdc1ce40b58a3a1d2c2d380b50df63d5c3a5851d0b4e02d437d85c30b9a03c401384670032467c695808081e314743a585a7062e1bec0c440b586ea23ec27c409d8a3a1acc3a585870d1e18d419e85e92c16169c22e80f1251202d4280870504e21f2c170809c81e318d4184880681d74c5492884390076043c0888273006608741f0402b82ce00ac4a040e19f723e12060cd112b4610c2005d315275a04446be81632a62002c3a7956313a2159c166400b82c6077407a800b2a624c549d681111afa3dc400280190182070468884730b7a0fa2060c66d04020e040bf408fa586005a045ce791462169a02bc1ab032900d61e683d107fa1a54019826d0e9e19dc0938671006a0d7ca6a91d700ea51d4b0489a5066100d617b837f24d251d48a440338066015c1368035000a022c0c9800900720ec4043953928de03e498a809b011e463c2e48695047a40647bd8ec720d241bc2aa8b29018230a2047c08f0066034ead1843881331364036408f80ae00cc01c83b1000a568c832888b034d022e01a808700ae011c039809b00ae00cc1d88039000a09b434a95a3110611cc11e80631d8d021e02b8033076200e401a874f03260024045808f010e3faa047c005108219dcaab4087811e00147ff9407020e01cc04381eb2621023e002874f033e3fe433b81511c6e0f340d08ec081174ff481a8ff880db470493b85dc80cf27fc0909383011d00d605e80dd00ae00cc1d8803913fe1d3c359918f0b92171c44585c30d2a025c00289fd0822281c14c8a1d1456288c51083050e221d040d280c10a2e2bac67986e880671cec06e803500661cec0444063820a04ba01ac73b01ba04d4031873b00ae019cabc95392936011c039816902c6022c0808035023e01b40f3403580c610a401980050e7604bc01a806700ae011c3d581691ce5022e0338057008e058c09a80050e76018c019812f085200d43d5816900e6526ca9c957900da05dc739406d863214740f98461070e4e0453485bd0d620f3403681cc80cf018c2148033000a1cec0978035026a022c04c85bf2bb24aacaa380d30206019c2d18167015b016c75681a11ce502660458063085200cc002873b025e00d409a841100ae02649dc82b5267e01b42df820c8133001404c80d300890266002874f05b5022e2f68134806709b44d281350b8a1cec002805704da1d3c34a89a102ba1ad4392887b09ea0264abc95390bd6022c6ee816902c624840708137129e03740198e612a6a05ec39580ad1e990386136874f0d2a21ec4d084f5013204d435a95390116058c07586c90c5e1c946ee892102d2052c36785eb00ae55e40e584bd095a05742e285df09ce018c21484110e7600144c08e1301ba00cc0e781e702f616bc1018a1710e621dc39691db0f7e07140708d61047e08e409d83cd031604540a980f1273e0c8447a88bd231a2cc209dc29f1f4d0266136874f0d2a04d439286b500c6104439d8057110637742f6809912424c7415a80dc826f062c0eb81070a9104d639d88ae80c704dc15e813504da0c641f1873b000a015c031812f046a00d409d8b7702fa060ca0381e7023e39ca0c1c00516ee0af409786af006a21f40978695115e022400a86b1023a0e240e7806d2bb105f600488ae82ef595c0f3413b884a3b5209bc1372b460752031c73b0e9e568c457831904da0f8c02b8063134a44d209bc73b2b462cda09ac73b01b9038e0718548824f09b43a789a10ef208d2090c9ff057227f2084c26d07fa40ccab1874f08f210e4a79818b04f2041c1cd405780ae0ff408495392936046408dc2e52a6205a492a41198d2a211a084c3fd003d0416273803481371a543a795a306bd02662c7859301d101b603385ed01ea4d6c14340678b7e14742c785910b260264033806d011603a436890db0d6219cc0f682530c9200449be82050416153204cc5eb0b26163c2e0874d0132164c2c7947b0ce2022a04cc5b901161a543bc80e90da219cc8eb87d880db17ac00285c30b8214743a6933900ce0aac8dc84dd110e0b5c922810706e22b62033c5930b1e1474a3d90c9098a19c4239808b2ae100ae08c867e803b5244791809a802f005c0f0806d0056063410a802b002e0bc4033946f00da028c4f4830d008e0264a9c949b2b0206342e180090b8210d424081e3003a058c1c382df018e3df204cc2cf2b0206342db85c30e6e26f4078401d803a0df404c92e280db00ac00b806713d20c34023806982c607840c680050b8201b200bc01713d2019c18680691fe9005e015818d002e27a403385c1061a06440028e8f027601b204dd3af1ea9005e0158a31002e19dc033830d027627a4a9f800480f710dc21a838125c5005e03389e91d1e00ac0838067061a27a40c681890136501c7ff807927721a7cac08f9d14623bcc00b820f00f617b4033830d13d201a465c8aec80f7026c50089ab0241005e03c807b2352041408480170952)) (q (ReplayFast.packedGroup 6 0x56dc10b8c148153005c3a783d90e4a002404383e92a3210440c882b4810f005c1e680690152021c17f82fd049d02a6a6b80a903223a3a054d4d703263a3c32b93b90e6d01a60548069002e02d418c854b015201a400b80b5063254c40b88737014102d600b91ed248608b2034c0a92a62046c03440a981f244249ad81e1015249541a892cb031a170c35d40a9aa6205c407c91090e6e02a2058c11f1e5102a600b80f9221209040199183045a235c050c03920bd0276189950b0cca0f6a04bc02d012e01942e085eb018e00cc00285bf0b860274a9c8267262e002c05481e70142357403740a9a45e54f42de40a181ba04bc7928937052d025e2f580c70b86025c00b94b1013a54e4abf84651a220bcc0544097812e17ac06385c303cd025e04b809d82d252cca988472812f00b42e085eb000a16fc00c8017296211ac005825100dd00b62db94e90b8252dc2f580c70b7e170c3a6809d0066526ca9c802d014204bc04b831d1dd1025e2958313012e1862050c5eb018e16dc04e8033043901860f38209039e0be40e18dcb142d00b601994e9243a12042438061005a4e7c28c933304221f0c16a409da96216dca7485eb013a54e43f3409d8b6e521c2e094b70bd6031c00285bf0b861d3409781cf026654e400b84810a56186461880d1083a146408e4097aa7200141a880b105ca159c1ed848a80cf393441c86d080c3099c18e80a880b3000c00282db1c52382498a81bd1c39006e17e8331053d004e0508bb50eda0a9a007c5c700aa1acc3a5800f0e7622d400980590036259c03040599116003c3a586b300aa171c39d8013293654e406480170cda172433a81690a3e54c41658f7d048a344402c83ec80c300640c6801b05ca0fa4688804b85e63be200dc01706222b641a88d110ffe545a009c017062200640c685ed066a14cc0d18d11066e545a007c0050b8e004c025918f00660354007801b00c255d40a382c480c3006c007804b00260354019888b231e171c3a58061251a4ca42d889c3043a3b9c03340618036003c025801301aa02d200dc00f0026012c06a8033000a171c445805524a640d400f831d00c1003e009804b0066463c02a9539293608b43a4800f29e645dc30994ea801f004c02580330d66463c116929f2a72526c12285670e92006c2f585c7262a03542e480050bbe1d2c04b8267043a0c94a8481750c260fb49c188150cea14bc04e8803129e20ec007409780660f8404b83130639012e2e3888b00aa006421880c12b460bcc0c680050a163ef2009c0050b8e01543a580c90026063413280188027463c2e48013000a171c44580550e96035c065804b0df62b1c39a852d0c5e18e409181fa81af00140008731265205cc3688eeb23be016c1f2801e81ab17248c7873b0b8e1acc06a90dd11d6035c03b8075004e0fb47be40cb800a3fac0658ec723ae05247d981b11ef5032e00281b3036e3ecc81a8f7a813b3dec76381bd1f65025e7c08fbd037a3b3a037c0ed0201018602583b11fc501562e181e100de01842db85cd00aa02743a580170032020439b80fd2ace068a037c0610b7216dc04e86b30df629a4a0381e104ce01bc747888b011f190ca8c406f80aa01842db86fb03c21acc2dc8a69063a099c7798a2480c3001404783a100de173c2e68055013a1cec8c780971e9600e406580fb262a15dc03040cb8f562b8a04bc06f00aa1cda047c06f00aa03c40b7406f80de1cec02a808f00de1acc3b5837701f6173c359933121ea497c1c5807711ca1d240f7862c80df032c25c84f90d26173c359874b020601bc3fe809682074cc42b340cb800a173c06583a1075e43d48c780d500dd032e065955f21ea03ea065c1e1019504067c58fc7037a3b5a076c94f0a623b9473981bd1de1032e02a85cd0b9e222c21881010e9602743f890c5075a12841a0856f052601bc138812501da032c1c8835b0a4e0d1c0fb4101a7520ebcad190f506c605ac08040b5858a0012037c005058a03ec3a58055148501867bc8ec5037a3ec202ac06125da018427c888b0e9601541e583d5029d015604e85cd0b3a26c486c8dc100c21d2c37880550e3205b408185cf0fe2222c2e6874b085a1e5c4df94f100de169c1a985b7020101be4458797085a173c34985cd0dea01bc080821d03d101be35988ba80c3027435985cd0b3a173c44590d90e96018405a88b500de1b4408285b7229e169c35181f5061d041604e85cd21b216742e7806f044205b4370901b1116018405a88b5107a568c2168dc11362040468881e88203001419d826307060e42037c09d0b9a167444590d900c202d4216874b059e01bc5008357002d01be04e85cd0b3a43646e080051116018405a842d116a568c41e89b100de074c3a587352036257c478880b0351018631c806127661b4434a9182816b02742e690d90b3a173c06a87f12bba00146e0888b0e9639dc1a080b50dc2088480d816702da074c2d3810102070c6c00b410189ae0f246fd884113ca0bec19686fb27fd02d604e86b30b9a167486c89b10e960c0405a801714d213142da81b90b4d02d634a809d0d661144194409d91161d2c28e80b50b4e1a3c3f886b30202005c382866d062a0c5c11e809d04d6040c280827b08ba252c22585cd0b9e26a2081c0b50d1e14743a586b30fe2040400b8705047a19b420241018a3a) (q (ReplayFast.packedGroup 6 0x220c038860900c6073c0528af715e61db415440638fc6073a028ca3125ca043409c807919f21b6a024c6b51462513ca8c94d71f2e3974392898d0dfa0f640ce8928802316dc017821d002217042db803f0e760c64518802f000a52f404a8049045a018c2b383db07360c7476740498b8200fca5e8319012a00440c2873b000a17b4a22806301590046004803f005e012400885ed003e4ee2008c02f007e002402485b70bd605a4a749531051a151c1bc805100221b42028ca31051a05a4a98949b0ace0272024ca310f2617042dc85b70e7600141338b1f069a0d2428c80512a7252dc2f594ad02d253a49ad95310a5e036401bc5c1090e177c72f806300d63ac47698ed11cfe3b0c01b823f009101ae03182af02163554174876d0239014651882670a320d341f287930b82061c00285ed1b7a39dc04f822323ae016a017c0a700a200bc03f806a805f029c035802f007d026e2bc85a6805f00bc05494fa80d701ac00b8319015e208c329809a815f01ac0f080af000a02c41a5832103a21dbc12e834f044902c60358017005e029c0f094fb0822001405881d12b7902c6035801704da00bc9568b6d016230f2035c0a71462267403580c3006501ae0f080af014e00bc0c680e7108614740359340815f029c01795e3007d029e053800f014e00bc97b801702b60e72053d5a3005e029c13686e6814f005c01795a3007a10dc43a8005014e05e409940a7ab4610dc4718fc4807b1d3c3a5874d11c610dc1488d42805f00bc01e8051806600fe0288016807b00bc0198017000a00f4004800f007e002cad1843700f7000c0df403f805e00f40078009006600140d682db0246000c07282a5053a3dc403d8c02805f00bc01f80a702b2005a053c03f005e026c39d87750bb5026ea3c842b0bad00fe01f807f8bd64b0c130403f80fe0c641fe802f007e036c0c0857909d500fe03f83fd0e9e00bc38f827d000a0d641e6809b0a660a9433b9537007e037c05393290245029e7fc815505e9026e00293fd024501fe017801700a2003cad1843711c64dec7b88c0280a328c40c680458b6e267201fc045000900be0fc8017104600ec39d807f06321884291837b00820f940178051280e029c01f809a814f078405c82b4813707841f282a5073e401461e80b9041100be29181e1002e00141e685bd098a130c0918411002e4ff409f8381056a00bc155827680ff078434a801704da0c641bd83e5000a02244d0887b00b64ff409f86db051e44d41558381098101be34a856721a60462032c343258501464ce83a3002d00fe15280af0da219141d3402985e600863bc8432803740d4981401981820f8a00ac2990052104c0538019004200cc018826d0d2a0054002874f0052568c4fe803f084a1ea46ee815d1342364c441896919b6166c04d8109097a119c00d835d0bda27fca18816902c60d9464c8a1f079a01ba010c0290ec2037400a8a230062029c00c805104e627d401480d50e2a145c0108a1b223e21c48c0885b11862344943806513fe289c0658d9310d607c42464065814e006401487610e821bfc35c88a707ca031418183e105a60f6a028c0a713fa02f40188051144200140148259119645f488f8a1a80a30054511403f8052029c00a87610bb9005602880a7003200541f2803f144a00a43b080c5055a031c06e4051814e006400a83e5007e28940328185030e170434a803304da568c9d98031018e27f48eb94310b3616641568247025603a44ff82bb057100560148413002a170405e803100a227f435b807f1452035c3e88a2681af029c00c82730d6e287450d84af14421bfc35c80d711821044353407f8d6e00c405380190052089c43f81f10fa208c406b40218be2008451340518052287450d84af014e288438a86ab0d1600143a0842514721b5c06b401580a227d42e080a7003200cc01880152ac601fc4ff84110e06035e01480a7143a288450d86ab0d12554c3f48756802b00cc13686950b82001400a86b7018e475c2cc85910b42514402d40d5814e288205eca2b0eda00a2053c0290ec2037401d841280a3289401fc76f005328bc01f8a2f001e02f4517802914360154511800f144a035c3f884831e6a289a014ca2f00aa288c06b805113fe035451485f30d6600a401987f70e76120c50e8a07143e1c6c18280a6805328bc02a8a2301ae01444ff826713ea05142e8802913f9035e02889ff01aa28bc02a8a231442035c50d869301da099c4fa814512e627f44c6802980522872076c00f1e8622aa06bca2f00aa288c02889ff0e06035451481ff0da60c141f2853f01890146517805114361bec28880d514520154511847913ea446c43981b50565035651780551446003c51280d500a2286c06b8833143e25bc3f78a2681af28bc007805501aa28943a587731456222c67f8ad1000a078423c801f0baa13ec58f82c481ab28bc00789ff0e06035405e8a2100aa288c39d87f10f3e281c5138a1b060a050a06aca2f00aa288c00280d519fe37ac159848308de28746d48a1e81ab28bc00780bc819700ec12440c1ac82237a054c009146202a405ac5ed030236f2054ce8f054215e42d383d70345021e00b83d9079a1d3c00780890e4a021c18e80330d2a364c0a94087802e1d3c1ec87250d6a00241e69177010e0fa4a8c80a9051a51bc36786090a9e) (ReplayFast.packedGroup 6 0xc0058033003a0084aaf94ab1d1e2c7c1e9801b229e038404980cf0b8221ec011825522ee1a3c08a948d2b72045a010c00d0042000c019801d24aa0f4c58f874f00361bac011c0030126123c0c5401b800a002c0278a11003500860068033003a49540018b1f0016513ca558073000a43ec26e401d80160ec400cc03904ce0c7482f400d8006002c21a80d1031a376c6e485b70115000e00695a30006008c00680192ac6003c00e4019801a000cab18023001e002c0048005262a568c21d807a8007008c00780210016005c0048003004e009421c8018804f003400b803328de0982011c1e10045007600e800b0051008e011801d1dce003400e82a50a65008e012800d003a002c01180272ac600a630384331805009e040805d0046009400686950042002c00b86e712aa10e402b8041148600fa012d5a30019008e470800d801a0074473800d005200740648532801b00a401180210016344416e874f162604f403980f706d600340188042801b002c011802105ba2c4c0148d110e9e04f407b947500ea01dc1338313000a007400686a1008a02dc013802508ce08442a7802b06a501160058f4306aa0d82015c1e50da100a601180210052344416e802b00463444024874f00420b74014800b073a00240758013000a00740058059052e05040264029803a14cc02488af289e008c1338d1106261d3c01082dd003a002c0048b13087204f4022824d25c6557c47e83530d1e403a011c02100524a2c00e804b0042011c98b8693290a024411e800b00464944a27800500524a2c179836101a23c9a014c01700420f7c014802b008f0074773402b8e9e002c07a8b13027900a600e831d1df1008604180290042007433e8673008e29a400b802b0ace4cc40a6404780a200ac0238d1104e632fc2b340518ce619ac00b8273045a1b3a023c02b0206497c0f4402b81660eda010c67d0cf6002c0108047005600cc3bc86070093003c1ce402b809219cc335802b01f21b3a015c01d0056099c68883cf04e62ac42b3402b80920144010801d1df200ac18e405181ea48d2024c083005300742994021873a002c0078021247e003c024867d0cf600740058433005209d422f40218cfa19ec00580330041012600583cb086609a468840478ce619ac00e8c030336526c36780f9052a3434688403f8176001200ec03f1b9e0072022c00f0d26026201fc00b000a4a34091401d803a1f84005928d007e014410d8085283100fe00795d90111007601f800b251a007201fc00b251a00fc021c009001e0014005812300f6000c368856708e6017c0448cdf201602aa01fc00b251a001410d812280330064002403d811a005cac0852705c61f3a017c4e508d2119412f8647011100ae94182f280233b9c0028e8f0cee3e5ca9f400b807a004401592e1002e1cec01f800b03c200bc74780432a32023402294f301122afc4129475130d011601f802b002200f49708699002d00fe01580110016411a015c00b005e344409a8d110e9e099c023874f0056001400686530d420adc2eb4011805e00441338d110e9e0194017801104ce0d24688834d02be391c01f4011802200f201fc00b115d00f6005839c8023002c0f08011051628c41994011805600443c98f7102c24ff43a5874d146200f42b695c7011219e432280cd022500ae18c8311002d0046008800b003b07840284011801607840178a31020e00443298045026100460838a31031a53cc99e94e5297a0044098829326664dfcae383870c160762008c823097d002e017800b002228c401f8319003a00aca74889d051a0a2c329937b074a571ca7983cd08520e1c1b98d508057004401f8699002200bc0058a310056099c023cb1f073100ae00894f3003a526c005803f063252f4970946f014602fc1c3822b0e7233fa00ec011005e00ac00e8093289e475c2e0818b022a041c10e8e8e8057002c008803f146200bc21494bd0732099a00ec02b0016004405a800b002200fc518802f000a002402782a10af2267410e831d01520072015c011237217b2008c0110012002c01781810bda166c01580171a220ccc4e9402b805e1d3c97a86cd1dce0d9c1334011801600bc2f592c3008d002e008802b00a601240b495311b9e1b44691800b001200bc007856708e63e1402f808919be220c03086670cea344403e406186224bd41f08349033a0e1a02fd47b012d014e017804784ce005c02394bd06320f840398322809300bc008802b00a6002c2f580050006253c024805f2ab9014e18882e5045a0d4497a8d1080930044015800f035a54e4a4d8009005e4c5ca4280f50a4a03bc349806d004a008c884878301121f6c2d68ad8801700ac004800b017d00ae008802f00923b9c1338d110e9e014c01585ec80a70044028c12300090126008800500123dc40914011807e1cec008808929e645dc0048a31005e0014479804900c601ac13383d300a2018443d93110d1e045408395b900a611ac45989b9056a065c0e74061805e002400894f3007e1cec044806300d60f4c02883e500921ad4479917700e2526ca9c85eb00c23df466f86d10c4624a2030d5391462001407c82e526b6038c4c0806080e3016c002406b863200bca5e83db267a159c083822d0085018e017803f0e760024008808900921ad447994f322ee0f342148087070a)))) (q (q (ReplayFast.packedGroup 4 0xb4406381e0800b007400b801d000a032400d401d800601540c6401783c20032002c011000a003c0f04005802251bc005800300220b6400b801d020e05a4a74936b0a5e0e7430a8009000a373c10d949b2a720634ac0843526b648947c2806f0da21f0c06c94572722474c01b401d8022000c00581e1293654e40c6958105e216fc3e18287007a00bc01640118092006c1ce400d8016004421a80110006003408387d700164a34011400d801a0046005801d01a6006c4578003003a0f3400f8011201a0a12008c003003a0f3400f831d00162c4c00183cd082228c4008808f0569007600d801d115e000c0058021004a50ec8ff8736804b0014001802507ca099c01a805a804b000c51880051d1e19dc26e40218036007445780032772501c8068dd90bb6175c25f877504cd0076001801f07a648ec189801d1042000c00d89550d26546404083e5001602e46e490871ffa179c0b2401d8036000c00285d729e6284442b809309b9006e001801b020e002c946801d00421f5c011c4dd0009008600e80030036041c010809303161704121802327710086002801d000628c41b6801a803b002c21a801b000607f41b4401b8006002c006801b006200ec0029035003a013c26e80d32a310076001803b0e9e19dc74783d10302026a00dc00d0e9e) (ReplayFast.packedGroup 3 0xd4c00480f9156252b4a98817100365764143809680371adc00280330e9e002c89a82110d1e4e7c81f85f701e60bb200cc0090006099c18e8068802f0024000814c8013002400084088013000400580050066006400280332a72526c0f086d10002004c001831306a60024a78832b29e600b4a3782868013004c000800506260d4c00481e1001e159c3478207110619842ee400980120782000d46f00160784a4d80010f85004e00b800500060a340838169043618549b581e12056003c00486d10026123c04440138016526c3e181e1001e000c16c94e3033a03fc0094017800a000c1468313020e05a4096874f0d42)) (q (ReplayFast.packedGroup 2 0x2c00483cd07ae0f640f08001001e004c00c801724aa055c0838169025a348c05580070fd50066004800b03c2003c0694017800a000c004831d03c251bc00083cd0016031c0504013800a000c004800b03c2003c21c83cd023601a417b831c8013078400280030026000400b8033003249541e9831300ce) (q (ReplayFast.packedGroup 1 0x260048001002100260028001000e00343a780031116104426b86eb1d7a0ad48f88284800f000400680050002000c00f83cd11150006002874f0006) (ReplayFast.packedGroup 0 0x540008007001a01540048003280e00143a7888b08220ad404686eb0315)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32887 : (runProg 6 (evenMask 217) (s32887,get4 s32887 0) p32887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32887 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R (R Z7464 u46 46) u110 110),(R u1 Z4 1)⟩,⟨Z885,(R Z4787 u78 78),Z885,Z885⟩,⟨Z1535,Z5558,Z1535,Z1535⟩,⟨Z2576,Z6719,Z2576,Z2576⟩⟩,⟨⟨Z175,Z3778,(R (R Z7764 u46 46) u110 110),Z175⟩,⟨Z1087,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1087,Z1087⟩,⟨Z1813,Z5661,Z1813,Z1813⟩,⟨Z2753,Z6909,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z392 1),(R Z4032 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),Z5177,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2031,(R (R Z6085 u46 46) u110 110),Z2031,Z2031⟩,⟨(R u57 Z2952 57),(R Z7076 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z609,(R (R Z4430 u32 32) u96 96),Z609,Z609⟩,⟨Z1384,Z5362,Z1384,Z1384⟩,⟨Z2269,Z6406,Z2269,Z2269⟩,⟨Z3333,(R (R Z7253 u46 46) u110 110),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7523,(R u65 Z27 65)⟩,⟨Z948,(R (R (R Z4829 u32 32) u78 78) u96 96),Z948,Z948⟩,⟨Z1571,(R (R Z5595 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2645,Z6767,Z2645,Z2645⟩⟩,⟨⟨Z237,Z3830,Z237,Z237⟩,⟨Z1114,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1114,Z1114⟩,⟨(R u68 Z1848 68),Z5754,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z6936,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z461,(R Z4096 u79 79),Z461,Z461⟩,⟨(R u121 Z1280 121),Z5234,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6170,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3062,Z7128,Z3062,Z3062⟩⟩,⟨⟨Z664,(R (R Z4457 u32 32) u96 96),Z664,Z664⟩,⟨Z1422,Z5429,Z1422,Z1422⟩,⟨Z2291,(R Z6510 u104 104),Z2291,Z2291⟩,⟨Z3412,Z7302,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R Z7599 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z4854 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),(R (R Z5614 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2705 120),(R (R Z6802 u46 46) u110 110),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z301,Z3877,Z301,Z301⟩,⟨Z1135,(R Z5034 u79 79),Z1135,Z1135⟩,⟨(R u117 Z1913 117),Z5852,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),Z6982,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4228,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1319,Z5258,Z1319,Z1319⟩,⟨Z2166,Z6256,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7178,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z719,Z4552,Z719,Z719⟩,⟨Z1470,Z5452,Z1470,Z1470⟩,⟨(R u111 Z2429 111),Z6552,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3469,(R Z7364 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3724,Z7695,(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),(R Z4893 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1752,(R (R Z5632 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u53 Z2736 53),(R (R Z6865 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3976 u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1174,(R (R Z5102 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6014 u46 46) u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2922 57),Z7042,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4336,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1352,Z5339,Z1352,Z1352⟩,⟨(R u111 Z2220 111),(R Z6328 u104 104),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3211,(R (R Z7198 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4656,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1498,(R (R Z5510 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u64 Z2471 64),(R (R Z6640 u46 46) u110 110),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3538,(R (R Z7430 u46 46) u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R (R Z7484 u46 46) u110 110),(R u1 Z12 1)⟩,⟨Z901,(R Z4810 u78 78),Z901,Z901⟩,⟨(R (R Z1549 u78 78) u96 96),Z5564,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2598,(R (R Z6727 u46 46) u110 110),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z187 1),Z3786,(R (R Z7787 u46 46) u110 110),(R u1 Z187 1)⟩,⟨Z1097,(R Z4963 u79 79),Z1097,Z1097⟩,⟨Z1817,Z5669,Z1817,Z1817⟩,⟨(R u53 Z2761 53),Z6920,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4060 u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z5198,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2053 u56 56),Z6106,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2956 57),Z7085,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4436 u32 32) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1392 u123 123),Z5380,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z7535 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z964,(R (R (R Z4833 u32 32) u78 78) u96 96),Z964,Z964⟩,⟨Z1590,(R (R Z5599 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2662,(R (R Z6775 u46 46) u110 110),Z2662,Z2662⟩⟩,⟨⟨Z251,Z3839,Z251,Z251⟩,⟨Z1118,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1118,Z1118⟩,⟨(R u68 Z1860 68),Z5776,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R Z6940 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z482,Z4126,Z482,Z482⟩,⟨Z1293,(R (R Z5238 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u121 Z2126 121),Z6206,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3070 64),(R (R Z7133 u46 46) u110 110),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4461 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1430,(R (R Z5433 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2295,(R (R Z6517 u46 46) u110 110),Z2295,Z2295⟩,⟨Z3422,(R (R Z7328 u46 46) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,Z7638,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4861 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),(R (R Z5618 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2716,Z6824,Z2716,Z2716⟩⟩,⟨⟨Z307,Z3881,Z307,Z307⟩,⟨Z1153,(R Z5055 u79 79),Z1153,Z1153⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6992,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4263 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1326,Z5282,Z1326,Z1326⟩,⟨(R (R Z2185 u110 110) u122 122),Z6273,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7182 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4566,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1474,Z5476,Z1474,Z1474⟩,⟨(R u111 Z2435 111),(R Z6580 u104 104),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3473,(R (R Z7379 u46 46) u110 110),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R (R Z7714 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R Z4902 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1762,(R (R Z5637 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u117 Z2740 117),(R (R Z6879 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3994 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,(R (R Z5118 u32 32) u96 96),Z1179,Z1179⟩,⟨Z1978,Z6036,Z1978,Z1978⟩,⟨(R u57 Z2929 57),Z7057,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4364,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,(R (R Z5343 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u111 Z2228 111),(R (R Z6336 u46 46) u110 110),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u111 Z3257 111),Z7218,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z811,Z4708,Z811,Z811⟩,⟨Z1506,(R (R Z5514 u32 32) u96 96),Z1506,Z1506⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R (R Z6658 u46 46) u104 104) u110 110),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3543,Z7439,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z7493,(R u1 Z16 1)⟩,⟨Z913,(R Z4816 u78 78),Z913,Z913⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨(R Z2608 u122 122),Z6739,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z208 65),Z3792,(R (R (R Z7804 u46 46) u104 104) u110 110),(R u65 Z208 65)⟩,⟨Z1102,(R Z4971 u79 79),Z1102,Z1102⟩,⟨(R u4 Z1827 4),Z5687,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6924,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5215,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u57 Z3003 57),Z7098,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4442 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1397,Z5397,Z1397,Z1397⟩,⟨Z2280,(R (R Z6434 u46 46) u110 110),Z2280,Z2280⟩,⟨Z3357,(R (R Z7283 u46 46) u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7578,Z35⟩,⟨Z969,(R Z4838 u78 78),Z969,Z969⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5603 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2668,Z6783,Z2668,Z2668⟩⟩,⟨⟨(R Z275 u78 78),Z3860,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R Z4991 u79 79),Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z5788,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6950,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z491 u78 78),Z4150,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1305,(R (R Z5242 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2151,Z6213,Z2151,Z2151⟩,⟨Z3098,Z7143,Z3098,Z3098⟩⟩,⟨⟨Z706,(R (R Z4466 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1442 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2320 u46 46),Z6526,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3430,Z7348,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3712,(R (R Z7656 u46 46) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4867 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1718,(R (R Z5623 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u53 Z2725 53),(R (R Z6835 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3885,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1158,Z5062,Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z5970,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z7002,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4278,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1337 u122 122),Z5311,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨Z3158,Z7190,Z3158,Z3158⟩⟩,⟨⟨Z762,Z4596,Z762,Z762⟩,⟨Z1479,Z5483,Z1479,Z1479⟩,⟨(R u111 Z2444 111),Z6612,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3501,(R (R Z7393 u46 46) u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,(R (R Z7728 u46 46) u110 110),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R Z4909 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1770,(R (R Z5642 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u117 Z2744 117),Z6890,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4004 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u56 56),(R (R Z5122 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2001 u47 47),Z6052,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z7064 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4372 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1368,(R (R Z5347 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2242,Z6362,Z2242,Z2242⟩,⟨(R u64 Z3270 64),Z7229,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4750 u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1510,(R (R Z5519 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6674 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,(R Z7447 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,Z7512,(R u65 Z22 65)⟩,⟨Z917,(R Z4825 u78 78),Z917,Z917⟩,⟨Z1567,(R (R Z5590 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2623,Z6751,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3806,(R (R Z7844 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1107,(R Z4978 u79 79),Z1107,Z1107⟩,⟨(R u4 Z1834 4),Z5715,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),Z6932,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,(R Z4080 u79 79),Z440,Z440⟩,⟨(R u121 Z1274 121),Z5224,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6136,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),Z7119,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R (R Z4448 u32 32) u96 96),Z657,Z657⟩,⟨(R Z1415 u32 32),(R (R Z5418 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2285,Z6486,Z2285,Z2285⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3679,Z7586,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z4846 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5608 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u120 Z2697 120),(R (R Z6789 u46 46) u110 110),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3873,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1127,(R Z5019 u79 79),Z1127,Z1127⟩,⟨(R u117 Z1905 117),Z5822,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),(R (R Z6967 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z514,(R (R Z4204 u32 32) u96 96),Z514,Z514⟩,⟨Z1314,Z5247,Z1314,Z1314⟩,⟨(R Z2159 u46 46),Z6238,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3102 u122 122) u123 123),(R (R (R Z7159 u46 46) u104 104) u110 110),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z711,Z4488,Z711,Z711⟩,⟨Z1447,(R (R Z5442 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u111 Z2336 111),Z6544,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3460,(R Z7356 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,Z7688,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z4883 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1736,(R (R Z5627 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u53 Z2729 53),Z6848,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,(R (R Z3922 u32 32) u96 96),Z334,Z334⟩,⟨Z1164,Z5086,Z1164,Z1164⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R (R Z7018 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4302,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,Z5321,Z1341,Z1341⟩,⟨(R Z2212 u47 47),Z6310,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),Z7194,(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨(R Z783 u32 32),Z4626,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1487,Z5501,Z1487,Z1487⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z6632 u104 104),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3527,(R (R Z7407 u46 46) u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R (R Z7750 u46 46) u110 110),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4925 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1796,(R (R Z5650 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u117 Z2749 117),Z6905,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4014 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1215 120),Z5127,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u111 Z2020 111),Z6064,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,(R (R Z4425 u32 32) u96 96),Z602,Z602⟩,⟨Z1373,Z5352,Z1373,Z1373⟩,⟨Z2254,(R Z6378 u104 104),Z2254,Z2254⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z864,(R Z4761 u78 78),Z864,Z864⟩,⟨Z1520,Z5534,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6715,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R Z7455 u104 104),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R (R (R Z7475 u46 46) u104 104) u110 110),(R u1 Z5 1)⟩,⟨Z895,(R Z4796 u78 78),Z895,Z895⟩,⟨Z1544,Z5559,Z1544,Z1544⟩,⟨Z2581,Z6722,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R (R Z7772 u46 46) u110 110),(R u1 Z176 1)⟩,⟨Z1088,(R Z4944 u79 79),Z1088,Z1088⟩,⟨Z1814,Z5665,Z1814,Z1814⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4044 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5191,Z1235,Z1235⟩,⟨Z2032,(R (R Z6086 u46 46) u110 110),Z2032,Z2032⟩,⟨(R u57 Z2953 57),Z7077,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,(R (R Z4432 u32 32) u96 96),Z615,Z615⟩,⟨(R Z1389 u123 123),Z5365,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2271,Z6412,Z2271,Z2271⟩,⟨Z3337,(R Z7259 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7525 u104 104),(R u65 Z28 65)⟩,⟨Z954,(R (R (R Z4830 u32 32) u78 78) u96 96),Z954,Z954⟩,⟨Z1572,(R (R Z5596 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2649,Z6769,Z2649,Z2649⟩⟩,⟨⟨Z243,Z3833,Z243,Z243⟩,⟨Z1115,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1115,Z1115⟩,⟨(R u68 Z1853 68),Z5759,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,Z6937,Z2806,Z2806⟩⟩,⟨⟨Z462,(R Z4104 u79 79),Z462,Z462⟩,⟨Z1282,(R (R Z5235 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z6174,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3065 64),Z7129,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z666,(R (R Z4458 u32 32) u96 96),Z666,Z666⟩,⟨Z1423,Z5430,Z1423,Z1423⟩,⟨Z2292,(R Z6512 u104 104),Z2292,Z2292⟩,⟨Z3413,(R (R Z7303 u46 46) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R (R Z7601 u46 46) u110 110),Z88⟩,⟨(R u4 Z987 4),(R Z4856 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2707,Z6810,Z2707,Z2707⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨Z1137,(R Z5035 u79 79),Z1137,Z1137⟩,⟨(R u117 Z1914 117),Z5855,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2848 117),Z6983,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4242,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1320,Z5262,Z1320,Z1320⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7179,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z722,Z4561,Z722,Z722⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨(R u111 Z2430 111),(R (R Z6554 u46 46) u110 110),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3470,Z7365,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R Z7699 u104 104),(R u68 Z160 68)⟩,⟨(R u53 Z1033 53),(R Z4896 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1755,(R (R Z5633 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u117 Z2737 117),(R (R (R Z6870 u46 46) u104 104) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3986 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,Z5107,Z1176,Z1176⟩,⟨(R Z1975 u110 110),(R (R Z6016 u46 46) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4340,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,(R (R Z5340 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u111 Z2222 111),Z6329,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3216 64),Z7205,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4682,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1499,(R (R Z5511 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2472,Z6646,Z2472,Z2472⟩,⟨Z3539,Z7434,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,Z7490,(R u1 Z13 1)⟩,⟨Z903,(R Z4811 u78 78),Z903,Z903⟩,⟨(R (R Z1550 u78 78) u96 96),Z5565,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2599,Z6732,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R (R Z7792 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z1098,(R Z4964 u79 79),Z1098,Z1098⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R u53 Z2762 53),Z6921,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4064 u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5200,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2054 u56 56),Z6108,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3000 57),Z7086,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4437 u32 32) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1393 u123 123),Z5382,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2276,Z6424,Z2276,Z2276⟩,⟨Z3352,(R (R Z7268 u46 46) u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R (R Z7548 u46 46) u110 110),(R u65 Z32 65)⟩,⟨Z966,(R (R (R Z4835 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨Z1592,(R (R Z5600 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2663 u123 123),Z6779,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z257,Z3840,Z257,Z257⟩,⟨Z1119,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1119,Z1119⟩,⟨(R u68 Z1864 68),Z5780,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z6941,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4137 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1299,(R (R Z5239 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6208,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3071 64),Z7135,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4462 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1435,(R (R Z5434 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6518 u46 46) u110 110),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3424,(R (R Z7339 u46 46) u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3707,(R (R Z7639 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4862 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,(R (R Z5619 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R (R Z6825 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z310,Z3882,Z310,Z310⟩,⟨Z1154,(R Z5056 u79 79),Z1154,Z1154⟩,⟨Z1931,Z5927,Z1931,Z1931⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6995 u104 104),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4264 u32 32) u96 96),Z546,Z546⟩,⟨Z1328,Z5287,Z1328,Z1328⟩,⟨(R Z2186 u122 122),Z6274,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7183,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4578,Z758,Z758⟩,⟨Z1475,Z5478,Z1475,Z1475⟩,⟨(R u111 Z2438 111),Z6581,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3475,(R (R (R Z7384 u46 46) u104 104) u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R Z7718 u104 104),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z4903 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1763,(R (R Z5638 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u117 Z2741 117),Z6884,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R (R Z5119 u32 32) u96 96),Z1180,Z1180⟩,⟨Z1983,Z6038,Z1983,Z1983⟩,⟨(R u121 Z2939 121),Z7058,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4368,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1365,(R (R Z5344 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨(R (R Z3259 u123 123) u128 128),Z7220,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,(R (R Z5515 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 Z2487 111),(R (R (R Z6660 u46 46) u104 104) u110 110),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3545,(R (R Z7440 u46 46) u110 110),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R (R Z7497 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z914,(R Z4819 u78 78),Z914,Z914⟩,⟨Z1564,(R (R Z5587 u32 32) u96 96),Z1564,Z1564⟩,⟨(R Z2610 u122 122),Z6740,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R (R (R Z7819 u46 46) u104 104) u110 110),(R u65 Z212 65)⟩,⟨Z1103,(R Z4972 u79 79),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z5688,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6925,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5219,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6126,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R (R Z7103 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,(R (R Z4444 u32 32) u96 96),Z653,Z653⟩,⟨Z1398,Z5406,Z1398,Z1398⟩,⟨Z2281,Z6442,Z2281,Z2281⟩,⟨Z3359,Z7294,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,Z7579,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z4842 u78 78),Z970,Z970⟩,⟨(R Z1601 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2670,Z6784,Z2670,Z2670⟩⟩,⟨⟨(R Z276 u78 78),Z3861,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1124,(R Z4996 u79 79),Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z5814,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6952,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z492 u78 78),Z4166,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1310,(R (R Z5244 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2156,(R (R Z6218 u46 46) u110 110),Z2156,Z2156⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z7148 u46 46) u110 110),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z707,(R (R Z4467 u32 32) u96 96),Z707,Z707⟩,⟨(R Z1443 u96 96),(R (R Z5438 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2321 u47 47),Z6536,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3451,(R (R Z7349 u46 46) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,(R (R Z7663 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4875 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1724,(R (R Z5624 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u53 Z2726 53),Z6840,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,Z3886,Z330,Z330⟩,⟨Z1160,Z5065,Z1160,Z1160⟩,⟨(R Z1949 u46 46),Z5974,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z7004,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4282,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1338 u122 122),Z5312,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2193,Z6294,Z2193,Z2193⟩,⟨(R u64 Z3171 64),Z7191,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z779 u32 32),Z4598,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1481,Z5485,Z1481,Z1481⟩,⟨(R u111 Z2448 111),(R (R Z6614 u46 46) u110 110),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3503,Z7400,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,(R (R Z7737 u46 46) u110 110),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R Z4922 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1777,(R (R Z5644 u32 32) u96 96),Z1777,Z1777⟩,⟨(R u117 Z2745 117),(R (R Z6897 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4006 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5124 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2003 u47 47),Z6057,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2943 121),Z7066,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4416,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1369,(R (R Z5349 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2243,Z6364,Z2243,Z2243⟩,⟨(R u64 Z3276 64),(R (R Z7234 u46 46) u110 110),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4754 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1517,(R (R Z5520 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6682,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,Z7448,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R Z7516 u104 104),(R u65 Z23 65)⟩,⟨Z926,(R (R (R Z4826 u32 32) u78 78) u96 96),Z926,Z926⟩,⟨Z1568,(R (R Z5591 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2634,Z6755,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3808,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1108,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1108,Z1108⟩,⟨(R u4 Z1836 4),Z5737,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),Z6933,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z446,(R Z4084 u79 79),Z446,Z446⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),(R Z6148 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3014 57),(R Z7122 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z658,(R (R Z4449 u32 32) u96 96),Z658,Z658⟩,⟨Z1418,Z5420,Z1418,Z1418⟩,⟨Z2287,Z6494,Z2287,Z2287⟩,⟨Z3384,Z7299,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,Z7588,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z4848 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1605 u79 79),(R (R Z5609 u32 32) u96 96),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u120 Z2699 120),Z6796,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1128,(R Z5020 u79 79),Z1128,Z1128⟩,⟨(R u117 Z1907 117),Z5836,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),Z6973,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z515,Z4214,Z515,Z515⟩,⟨Z1315,Z5249,Z1315,Z1315⟩,⟨(R Z2161 u46 46),Z6246,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7163 u46 46) u110 110),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z713,Z4520,Z713,Z713⟩,⟨Z1455,Z5443,Z1455,Z1455⟩,⟨Z2339,(R Z6546 u104 104),Z2339,Z2339⟩,⟨Z3462,Z7357,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R Z7691 u104 104),(R u4 Z154 4)⟩,⟨Z1023,(R Z4884 u78 78),Z1023,Z1023⟩,⟨Z1743,(R (R Z5629 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u53 Z2731 53),(R (R Z6852 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3923 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,(R (R Z5089 u32 32) u96 96),Z1165,Z1165⟩,⟨(R (R Z1971 u104 104) u110 110),Z5994,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7027 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4318 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,Z5326,Z1346,Z1346⟩,⟨(R Z2215 u47 47),Z6314,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7195,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4628,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1495,Z5507,Z1495,Z1495⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6634,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3530,Z7424,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3762,(R Z7754 u104 104),(R u68 Z172 68)⟩,⟨Z1070,(R Z4927 u79 79),Z1070,Z1070⟩,⟨Z1797,(R (R Z5651 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u117 Z2750 117),Z6906,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4016 u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u120 Z1218 120),Z5131,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u111 Z2021 111),Z6074,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2948 57),Z7072,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z603,(R (R Z4426 u32 32) u96 96),Z603,Z603⟩,⟨Z1375,Z5356,Z1375,Z1375⟩,⟨Z2264,(R (R Z6386 u46 46) u110 110),Z2264,Z2264⟩,⟨Z3321,(R (R Z7244 u46 46) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z877,(R Z4767 u78 78),Z877,Z877⟩,⟨(R Z1523 u32 32),Z5551,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6716,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7456,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,(R (R Z7479 u46 46) u110 110),(R u1 Z6 1)⟩,⟨Z897,(R Z4798 u78 78),Z897,Z897⟩,⟨(R (R Z1547 u78 78) u96 96),Z5560,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2582,Z6724,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3782,(R (R Z7778 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z1090,(R Z4952 u79 79),Z1090,Z1090⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨(R u53 Z2759 53),(R (R Z6913 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4052 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5195 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2034,(R (R Z6088 u46 46) u110 110),Z2034,Z2034⟩,⟨(R u57 Z2954 57),(R (R Z7078 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z644,(R (R Z4433 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1390 u123 123),Z5375,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2273,Z6414,Z2273,Z2273⟩,⟨Z3339,Z7260,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7526,(R u65 Z29 65)⟩,⟨Z956,(R (R (R Z4831 u32 32) u78 78) u96 96),Z956,Z956⟩,⟨Z1573,(R (R Z5597 u32 32) u96 96),Z1573,Z1573⟩,⟨(R Z2660 u123 123),Z6770,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z248,Z3835,Z248,Z248⟩,⟨Z1116,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1116,Z1116⟩,⟨(R u68 Z1854 68),Z5768,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z6938,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z466,(R Z4112 u79 79),Z466,Z466⟩,⟨Z1288,(R (R Z5236 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6178,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3068,(R Z7131 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z669,(R (R Z4459 u32 32) u96 96),Z669,Z669⟩,⟨Z1424,(R (R Z5431 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2293,Z6513,Z2293,Z2293⟩,⟨Z3417,Z7315,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R (R Z7608 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4858 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),(R (R Z5616 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2709 120),(R (R Z6814 u46 46) u110 110),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z303,Z3879,Z303,Z303⟩,⟨Z1146,(R Z5046 u79 79),Z1146,Z1146⟩,⟨(R u117 Z1917 117),Z5861,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2892 120),Z6987,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z543,(R (R Z4261 u32 32) u96 96),Z543,Z543⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨Z2177,(R Z6270 u104 104),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7180,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4563,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1472,Z5462,Z1472,Z1472⟩,⟨(R u111 Z2432 111),(R (R Z6556 u46 46) u110 110),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3471,(R (R Z7366 u46 46) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R (R Z7701 u46 46) u110 110),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z4897 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1760,(R (R Z5635 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u117 Z2738 117),(R (R Z6874 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3988 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,Z5113,Z1177,Z1177⟩,⟨(R (R Z1976 u104 104) u110 110),Z6022,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7049 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4344,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,(R (R Z5341 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2224,Z6330,Z2224,Z2224⟩,⟨(R u64 Z3218 64),(R (R Z7211 u46 46) u110 110),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4692,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1500,(R (R Z5512 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u64 Z2473 64),(R Z6654 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3540,Z7435,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7491,(R u1 Z14 1)⟩,⟨Z908,(R Z4812 u78 78),Z908,Z908⟩,⟨(R Z1551 u78 78),Z5570,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2602,Z6733,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R Z7797 u104 104),(R u65 Z206 65)⟩,⟨Z1100,(R Z4965 u79 79),Z1100,Z1100⟩,⟨(R u4 Z1822 4),Z5675,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z6922,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4066 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5208,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2055 u56 56),Z6110,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3001 57),(R Z7089 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4438 u32 32) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1394,Z5389,Z1394,Z1394⟩,⟨Z2278,(R Z6426 u104 104),Z2278,Z2278⟩,⟨Z3353,(R Z7278 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z7570,(R u65 Z33 65)⟩,⟨Z967,(R (R (R Z4836 u32 32) u78 78) u96 96),Z967,Z967⟩,⟨Z1594,(R (R Z5601 u32 32) u96 96),Z1594,Z1594⟩,⟨(R Z2665 u123 123),Z6780,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z258,Z3841,Z258,Z258⟩,⟨Z1121,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1121,Z1121⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R (R Z6942 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4138 u32 32) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1300,(R (R Z5240 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2131,(R Z6210 u104 104),Z2131,Z2131⟩,⟨Z3072,Z7137,Z3072,Z3072⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4464 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1436,(R (R Z5435 u32 32) u96 96),Z1436,Z1436⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6519 u46 46) u110 110),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3425,Z7343,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3708,Z7647,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4863 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,(R (R Z5620 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u53 Z2722 53),Z6830,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z317,Z3883,Z317,Z317⟩,⟨Z1155,(R (R Z5060 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1937,Z5958,Z1937,Z1937⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6996,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4272,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,Z5297,Z1331,Z1331⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6278 u46 46) u110 110),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7184 u46 46) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z759,Z4579,Z759,Z759⟩,⟨Z1476,Z5479,Z1476,Z1476⟩,⟨(R u111 Z2439 111),(R (R Z6585 u46 46) u110 110),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3489,(R (R Z7388 u46 46) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,(R (R (R Z7719 u46 46) u104 104) u110 110),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R Z4907 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1764,(R (R Z5640 u32 32) u96 96),Z1764,Z1764⟩,⟨(R u117 Z2742 117),Z6885,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,(R (R Z5120 u32 32) u96 96),Z1181,Z1181⟩,⟨Z1984,Z6042,Z1984,Z1984⟩,⟨(R u121 Z2940 121),Z7059,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4369 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1366,(R (R Z5345 u32 32) u96 96),Z1366,Z1366⟩,⟨(R u111 Z2233 111),Z6350,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3265 64),(R (R Z7223 u46 46) u110 110),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4741 u78 78) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1508,(R (R Z5516 u32 32) u96 96),Z1508,Z1508⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6666 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3547,Z7444,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7507,(R u65 Z20 65)⟩,⟨Z915,(R Z4823 u78 78),Z915,Z915⟩,⟨Z1565,(R (R Z5588 u32 32) u96 96),Z1565,Z1565⟩,⟨(R Z2611 u122 122),(R (R Z6744 u46 46) u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R (R Z7823 u46 46) u110 110),(R u65 Z213 65)⟩,⟨Z1104,(R Z4976 u79 79),Z1104,Z1104⟩,⟨(R u4 Z1831 4),Z5692,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6927,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6130,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R (R Z7114 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,(R (R Z4445 u32 32) u96 96),Z654,Z654⟩,⟨Z1403,Z5407,Z1403,Z1403⟩,⟨Z2282,Z6450,Z2282,Z2282⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,Z7580,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4843 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u120 Z2693 120),(R Z6787 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1125,(R Z5001 u79 79),Z1125,Z1125⟩,⟨(R u117 Z1900 117),Z5815,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6957,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z493,Z4190,Z493,Z493⟩,⟨Z1311,(R (R Z5245 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2157 u46 46),Z6226,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R Z7154 u46 46) u110 110),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z708,(R (R Z4468 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1445 u96 96),(R (R Z5440 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2332 111),Z6538,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3715,(R (R (R Z7674 u46 46) u104 104) u110 110),(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),(R Z4876 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1729,(R (R Z5625 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u53 Z2727 53),Z6843,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3889,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1161,Z5074,Z1161,Z1161⟩,⟨(R Z1950 u46 46),Z5978,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2914 57),(R (R Z7005 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4290,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1339 u122 122),(R (R Z5314 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2198,Z6302,Z2198,Z2198⟩,⟨(R u64 Z3173 64),Z7192,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z780,Z4616,Z780,Z780⟩,⟨Z1484,Z5492,Z1484,Z1484⟩,⟨(R u111 (R Z2449 u79 79) 111),(R (R Z6616 u46 46) u110 110),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3505,Z7401,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3739,(R Z7742 u104 104),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R Z4923 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1782,(R (R Z5645 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6901,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4008 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5125 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u111 Z2014 111),Z6060,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2944 121),Z7068,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z595,(R (R Z4421 u32 32) u96 96),Z595,Z595⟩,⟨Z1370,(R (R Z5350 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2245,Z6368,Z2245,Z2245⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7238,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1518,Z5524,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6694 u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3568,(R (R Z7449 u46 46) u110 110),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7518 u46 46) u110 110),(R u65 Z24 65)⟩,⟨Z935,(R (R (R Z4827 u32 32) u78 78) u96 96),Z935,Z935⟩,⟨Z1569,(R (R Z5592 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2635,(R (R Z6760 u46 46) u110 110),Z2635,Z2635⟩⟩,⟨⟨Z225,Z3809,Z225,Z225⟩,⟨Z1110,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1110,Z1110⟩,⟨(R u4 Z1837 4),Z5741,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),Z6934,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z452,(R Z4088 u79 79),Z452,Z452⟩,⟨(R u121 Z1277 121),Z5232,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R (R Z6154 u46 46) u110 110),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3015 57),(R (R Z7124 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z660,(R (R Z4450 u32 32) u96 96),Z660,Z660⟩,⟨(R Z1419 u32 32),Z5422,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2289,Z6496,Z2289,Z2289⟩,⟨Z3385,Z7300,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R (R Z7593 u46 46) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4852 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),(R (R Z5610 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2703 120),Z6797,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨Z1129,(R Z5029 u79 79),Z1129,Z1129⟩,⟨(R u117 Z1909 117),Z5837,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),Z6975,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,Z4218,Z517,Z517⟩,⟨Z1316,Z5250,Z1316,Z1316⟩,⟨(R Z2162 u46 46),Z6250,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7173,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z716,Z4528,Z716,Z716⟩,⟨Z1464,Z5446,Z1464,Z1464⟩,⟨(R Z2346 u110 110),(R Z6548 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3465,(R (R Z7358 u46 46) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,Z7692,(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z4886 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1746,(R (R Z5630 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u53 Z2732 53),Z6854,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3970,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,Z5090,Z1172,Z1172⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6006 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2920 57),Z7037,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4320 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,(R (R Z5327 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2216 111),Z6316,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z7196 u104 104),(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4644,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6636,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3531,Z7425,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3763,(R (R (R Z7755 u46 46) u104 104) u110 110),(R u68 Z173 68)⟩,⟨Z1076,(R Z4930 u79 79),Z1076,Z1076⟩,⟨Z1803,(R (R Z5652 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2751 117),Z6907,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,(R Z4024 u78 78),Z387,Z387⟩,⟨(R u120 Z1221 120),Z5133,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u111 Z2023 111),(R Z6078 u104 104),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2949 57),Z7073,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z606,(R (R Z4428 u32 32) u96 96),Z606,Z606⟩,⟨Z1378,Z5357,Z1378,Z1378⟩,⟨Z2267,Z6394,Z2267,Z2267⟩,⟨Z3327,Z7248,Z3327,Z3327⟩⟩,⟨⟨Z879,(R (R (R Z4771 u32 32) u78 78) u96 96),Z879,Z879⟩,⟨Z1531,Z5556,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6717,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,(R (R Z7457 u46 46) u110 110),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3583,Z7481,(R u1 Z7 1)⟩,⟨Z899,(R (R (R Z4800 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R Z1548 u96 96),Z5563,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2585,(R Z6725 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R (R (R Z7783 u46 46) u104 104) u110 110),(R u1 Z186 1)⟩,⟨Z1093,(R (R (R Z4953 u32 32) u79 79) u96 96),Z1093,Z1093⟩,⟨Z1816,Z5667,Z1816,Z1816⟩,⟨(R u53 Z2760 53),Z6917,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4056 u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5196,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z6094,Z2052,Z2052⟩,⟨(R u57 Z2955 57),Z7080,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,(R (R Z4434 u32 32) u96 96),Z645,Z645⟩,⟨(R Z1391 u123 123),Z5376,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2274,Z6416,Z2274,Z2274⟩,⟨Z3341,(R (R Z7261 u46 46) u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R (R Z7527 u46 46) u110 110),(R u65 Z30 65)⟩,⟨Z961,(R (R (R Z4832 u32 32) u78 78) u96 96),Z961,Z961⟩,⟨(R Z1578 u32 32),(R (R Z5598 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2661 u123 123),Z6774,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z250,Z3837,Z250,Z250⟩,⟨Z1117,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1117,Z1117⟩,⟨(R u68 Z1859 68),Z5769,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),Z6939,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,⟨Z1289,(R (R Z5237 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u121 Z2125 121),Z6196,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3069 64),Z7132,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4460 u32 32) u96 96),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1429,(R (R Z5432 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2294,Z6515,Z2294,Z2294⟩,⟨Z3418,(R (R Z7316 u46 46) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,(R (R Z7623 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4860 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2710 120),(R Z6823 u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z304,Z3880,Z304,Z304⟩,⟨Z1151,(R Z5054 u79 79),Z1151,Z1151⟩,⟨Z1919,Z5862,Z1919,Z1919⟩,⟨(R u120 Z2898 120),(R (R Z6988 u46 46) u110 110),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4262 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1325,Z5277,Z1325,Z1325⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6272 u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7181,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4564,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1473,Z5471,Z1473,Z1473⟩,⟨(R u111 Z2433 111),(R Z6578 u104 104),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3472,(R (R Z7373 u46 46) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R (R Z7708 u46 46) u110 110),(R u68 Z162 68)⟩,⟨Z1044,(R Z4901 u78 78),Z1044,Z1044⟩,⟨Z1761,(R (R Z5636 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u117 Z2739 117),Z6876,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3990 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R (R Z5115 u32 32) u96 96),Z1178,Z1178⟩,⟨Z1977,Z6034,Z1977,Z1977⟩,⟨(R u57 Z2928 57),Z7053,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4352,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,(R (R Z5342 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2226 111),(R (R Z6334 u46 46) u110 110),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R Z3237 u47 47),Z7217,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4704,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1505,(R (R Z5513 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u64 Z2474 64),(R Z6656 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3542,(R Z7438 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7492,(R u1 Z15 1)⟩,⟨Z911,(R (R (R Z4813 u32 32) u78 78) u96 96),Z911,Z911⟩,⟨(R (R Z1552 u78 78) u96 96),Z5585,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2607 u122 122),Z6738,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3791,(R (R Z7799 u46 46) u110 110),(R u65 Z207 65)⟩,⟨Z1101,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1101,Z1101⟩,⟨(R u4 Z1825 4),Z5681,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6923,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R (R Z5209 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2056 u56 56),Z6114,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3002 57),(R (R Z7091 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4440 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1396,Z5392,Z1396,Z1396⟩,⟨Z2279,(R Z6428 u104 104),Z2279,Z2279⟩,⟨Z3355,(R (R (R Z7279 u46 46) u104 104) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R (R Z7574 u46 46) u110 110),(R u65 Z34 65)⟩,⟨Z968,(R (R (R Z4837 u32 32) u78 78) u96 96),Z968,Z968⟩,⟨Z1597,(R (R Z5602 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2666,Z6781,Z2666,Z2666⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1122,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1122,Z1122⟩,⟨(R u53 Z1874 53),Z5787,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z6946,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z490,(R (R Z4140 u32 32) u96 96),Z490,Z490⟩,⟨Z1302,(R (R Z5241 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2136,(R Z6212 u104 104),Z2136,Z2136⟩,⟨Z3076,(R (R Z7141 u46 46) u110 110),Z3076,Z3076⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4465 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1441 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6520 u46 46) u110 110),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3427,Z7344,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,(R (R Z7648 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4865 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1717,(R (R Z5622 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u53 Z2724 53),Z6834,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3884,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1157,Z5061,Z1157,Z1157⟩,⟨(R Z1945 u46 46),Z5966,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R Z6997 u46 46) u110 110),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4274,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1336 u122 122),Z5310,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z6280 u46 46) u110 110),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7189,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z760,Z4584,Z760,Z760⟩,⟨Z1478,Z5480,Z1478,Z1478⟩,⟨(R u111 Z2441 111),Z6594,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3491,Z7390,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R (R Z7723 u46 46) u110 110),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,(R (R Z5641 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u117 Z2743 117),Z6886,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R (R Z5121 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z1998 u47 47),Z6044,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2941 121),Z7060,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4370 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,(R (R Z5346 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2239 u123 123),Z6358,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3267 64),Z7228,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4744 u78 78) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,(R (R Z5518 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2507,(R (R Z6673 u46 46) u110 110),Z2507,Z2507⟩,⟨Z3550,Z7445,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R (R Z7508 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z916,(R Z4824 u78 78),Z916,Z916⟩,⟨Z1566,(R (R Z5589 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2613,Z6746,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3805,(R (R (R Z7833 u46 46) u104 104) u110 110),(R u65 Z214 65)⟩,⟨Z1105,(R Z4977 u79 79),Z1105,Z1105⟩,⟨(R u4 Z1833 4),Z5695,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R (R Z6928 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,(R (R (R Z4072 u32 32) u79 79) u96 96),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5222 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6134,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),Z7118,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z655,(R (R Z4446 u32 32) u96 96),Z655,Z655⟩,⟨Z1404,Z5416,Z1404,Z1404⟩,⟨Z2284,(R (R Z6478 u46 46) u110 110),Z2284,Z2284⟩,⟨Z3375,Z7297,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R (R Z7584 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R Z4844 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2694,Z6788,Z2694,Z2694⟩⟩,⟨⟨(R Z279 u78 78),Z3868,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1126,(R Z5014 u79 79),Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z5821,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6961,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z512,(R (R Z4202 u32 32) u96 96),Z512,Z512⟩,⟨Z1313,(R (R Z5246 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2158 u46 46),Z6234,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7158 u104 104),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z710,Z4487,Z710,Z710⟩,⟨(R Z1446 u96 96),(R (R Z5441 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2334 111),Z6542,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3458,Z7355,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3716,(R (R Z7678 u46 46) u110 110),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R Z4882 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1734,(R (R Z5626 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u53 Z2728 53),(R (R Z6844 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3891,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1163,(R (R Z5075 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u57 Z2916 57),(R (R Z7012 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4296,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1340 u122 122),Z5319,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2210 u47 47),Z6306,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3183 u46 46),Z7193,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z781 u32 32),Z4620,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1485,Z5493,Z1485,Z1485⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z6630 u104 104),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3524,Z7402,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3741,(R (R Z7744 u46 46) u110 110),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1787,(R (R Z5646 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z6902,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4012 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1212 120),(R (R Z5126 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u111 Z2018 111),Z6062,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7069,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z599,(R (R Z4422 u32 32) u96 96),Z599,Z599⟩,⟨Z1372,(R (R Z5351 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2248,Z6374,Z2248,Z2248⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7239,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z859,(R Z4756 u78 78),Z859,Z859⟩,⟨Z1519,Z5526,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6713,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3572,Z7453,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7522,(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z4828 u32 32) u78 78) u96 96),Z938,Z938⟩,⟨Z1570,(R (R Z5593 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2639,Z6764,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3823,Z228,Z228⟩,⟨Z1113,(R (R (R Z4981 u32 32) u79 79) u96 96),Z1113,Z1113⟩,⟨(R u4 Z1838 4),Z5745,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),Z6935,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z459,(R Z4092 u79 79),Z459,Z459⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6162,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3052,Z7126,Z3052,Z3052⟩⟩,⟨⟨Z663,(R (R Z4452 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1420 u32 32),Z5428,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2290,Z6508,Z2290,Z2290⟩,⟨Z3386,(R Z7301 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,Z7597,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z4853 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),(R (R Z5611 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2704 120),Z6801,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨Z1134,(R Z5033 u79 79),Z1134,Z1134⟩,⟨(R u117 Z1911 117),Z5842,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2846 117),(R (R Z6978 u46 46) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z535,Z4222,Z535,Z535⟩,⟨Z1317,Z5253,Z1317,Z1317⟩,⟨Z2164,Z6254,Z2164,Z2164⟩,⟨Z3105,Z7177,Z3105,Z3105⟩⟩,⟨⟨Z717,Z4548,Z717,Z717⟩,⟨Z1469,Z5449,Z1469,Z1469⟩,⟨(R u111 Z2428 111),Z6550,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3467,Z7362,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3722,(R (R Z7693 u46 46) u110 110),(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),(R Z4891 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1750,(R (R Z5631 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u53 Z2735 53),(R (R Z6859 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3974 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1173,Z5094,Z1173,Z1173⟩,⟨(R Z1973 u104 104),(R Z6008 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2921 57),Z7038,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4328,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,Z5338,Z1349,Z1349⟩,⟨Z2219,(R Z6326 u104 104),Z2219,Z2219⟩,⟨(R (R Z3208 u110 110) u128 128),Z7197,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4652,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1497,(R (R Z5509 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2454,(R (R Z6638 u46 46) u110 110),Z2454,Z2454⟩,⟨Z3536,(R Z7428 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3775,(R (R Z7759 u46 46) u110 110),(R u68 Z174 68)⟩,⟨Z1082,(R Z4934 u79 79),Z1082,Z1082⟩,⟨Z1808,Z5654,Z1808,Z1808⟩,⟨(R u117 Z2752 117),Z6908,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4028 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),Z5157,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2026 u104 104),(R Z6080 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2951 57),Z7074,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z608,(R (R Z4429 u32 32) u96 96),Z608,Z608⟩,⟨Z1379,Z5361,Z1379,Z1379⟩,⟨Z2268,Z6402,Z2268,Z2268⟩,⟨Z3331,(R Z7251 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z882,(R (R (R Z4786 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨Z1533,Z5557,Z1533,Z1533⟩,⟨Z2560,Z6718,Z2560,Z2560⟩,⟨Z3578,Z7459,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32887 ok32887)
