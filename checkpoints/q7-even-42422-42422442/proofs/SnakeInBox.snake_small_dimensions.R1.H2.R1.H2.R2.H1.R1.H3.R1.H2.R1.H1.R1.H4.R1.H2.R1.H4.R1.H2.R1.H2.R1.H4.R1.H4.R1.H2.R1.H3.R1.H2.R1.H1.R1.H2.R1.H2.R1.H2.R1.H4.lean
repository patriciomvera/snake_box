import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s39187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 8707709954294892953608) (lf 57349)) (node (lf 6641602578041397330052) (lf 105564055650368) (lf 855787287454646320) (lf 6641602578041397330052)) (node (lf 94902964506261946789871642) (lf 7084333437505344225310) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638241477) (lf 1144019866924613690) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325701) (lf 3309923) (lf 846753699786588172) (lf 92919001325701)) (node (lf 129204361715851) (lf 6641584554839210524696) (lf 129204361715851) (lf 129204361715851)) (node (lf 1144019320927797406) (lf 783718698031890472) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69826438094895) (lf 950362884595482632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1543675923) (lf 954870333587488792) (lf 6567779561946705330196) (lf 1543675923)) (node (lf 96218744414351) (lf 1143997876692123672) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 954857684640153644) (lf 1728595) (lf 1728595)) (node (lf 8121131065) (lf 1044951123033391140) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520954912905) (lf 107213658619944) (lf 882808891795603516) (lf 88520954912905)) (node (lf 134702322573477) (lf 1116991671687872540) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007691) (lf 819754092120686644) (lf 1007691) (lf 1007691)) (node (lf 3522833) (lf 1098994320709419076) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3547567) (lf 6051198665889813790732) (lf 1204363)) (node (lf 100617059360903) (lf 136347495530531) (lf 8707709977384637136946) (lf 100617059360903)) (node (lf 35738221912093) (lf 7084369466302363254814) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577798375) (lf 105558217130048) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3178869) (lf 720657313769357326) (lf 10403045515)) (node (lf 59926403964941) (lf 774702703892070424) (lf 59926403964941) (lf 59926403964941)) (node (lf 565315) (lf 9371765736944066543656) (lf 565315) (lf 565315)) (node (lf 7852679219) (lf 950340894765252622) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 105564055535644) (lf 7010609506107596963860) (lf 46732801155093)) (node (lf 4362477615) (lf 86865311154204) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 1116987273641558060) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 950357389318963242) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537050976269) (lf 1116999921515298860) (lf 846766893926055972) (lf 33537050976269)) (node (lf 34638307680295) (lf 139646432919580) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820701) (lf 864790089736650804) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 8781280757807751200776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 1062937482385784844) (lf 9463472261)) (node (lf 31338833174537) (lf 1144030864524427348) (lf 9003074060844199149628) (lf 31338833174537)) (node (lf 69823350956091) (lf 864777995108745246) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904835915945) (lf 136347495530568) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 94567463469188) (lf 3359103) (lf 747675606690611214) (lf 94567463469188)) (node (lf 130304812884139) (lf 7084360455804573614104) (lf 130304812884139) (lf 130304812884139)) (node (lf 1026937276495052932) (lf 1116985074618302504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905641320661) (lf 950349691261059092) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954862087049461892) (lf 878294296917508126) (lf 91270202916902) (lf 954862087049461892)) (node (lf 1089971177462849698) (lf 92364211552284) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974871) (lf 9371756733043346669614) (lf 974871) (lf 974871)) (node (lf 8523735103) (lf 846774592051052594) (lf 8523735103) (lf 8523735103))) (node (node (lf 105014166282383) (lf 954862087988478004) (lf 9003056033251550101540) (lf 105014166282383)) (node (lf 35737953558581) (lf 116553870327836) (lf 35737953558581) (lf 35737953558581)) (node (lf 827459) (lf 9371900851529957670964) (lf 827459) (lf 827459)) (node (lf 3227943) (lf 855771899257929736) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 765688906225369100) (lf 11208302727)) (node (lf 128104447402121) (lf 1143997876691763224) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216607263) (lf 9150539910550412492830) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040943819) (lf 1144050653250650190) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 878297595049787416) (lf 1098956382189060110) (lf 783713206178758790)) (node (lf 61026184060971) (lf 83567716024344) (lf 61026184060971) (lf 61026184060971)) (node (lf 128656485138570) (lf 810742496027377708) (lf 128656485138570) (lf 128656485138570)) (node (lf 8523800631) (lf 14161281072) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546503) (lf 89620801503262) (lf 103364830920752) (lf 10671546503)) (node (lf 33538930286613) (lf 819750793317302300) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901705) (lf 864786791201767470) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 134154579509304) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 1116992771199623222) (lf 846770192460939306) (lf 1368227)) (node (lf 35737953443865) (lf 9150341752166807830558) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 1116992771199664182) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 74770549178376) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 9003074032256896827400) (lf 155659)) (node (lf 8412526040113556504708) (lf 1116998271643877440) (lf 1071960072789655600) (lf 8412526040113556504708)) (node (lf 1548349) (lf 9150368773764572102686) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 136347495497786) (lf 15906676901) (lf 15906676901))) (node (node (lf 92369178402950) (lf 3228009) (lf 1098955282677432332) (lf 92369178402950)) (node (lf 1053936882281627786) (lf 756688305114120216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 4362592313) (lf 810740297004122152) (lf 4362592313) (lf 4362592313)) (node (lf 16040943791) (lf 1044951121154342920) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 107212987154460) (lf 9002749779680795328532) (lf 10403094675)) (node (lf 131403384971407) (lf 1143997876692156440) (lf 131403384971407) (lf 131403384971407)) (node (lf 1745107) (lf 864785691555921964) (lf 1745107) (lf 1745107)) (node (lf 8120901689) (lf 950352991003951142) (lf 8120901689) (lf 8120901689))) (node (node (lf 972861642219094152) (lf 810742501865848876) (lf 1098981673909780540) (lf 972861642219094152)) (node (lf 134702859460757) (lf 100060390408220) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 819754093462863924) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1071986467847127148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3260741) (lf 6936642381429482881036) (lf 1597587)) (node (lf 8486322024707362447522) (lf 139646433067043) (lf 882808885621522488) (lf 8486322024707362447522)) (node (lf 4094074909) (lf 7822239229252087496734) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 1144019866924679232) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 747685508603494414) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 9371720692151699734552) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 1116985074618155048) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 950357387439915022) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 13086818332) (lf 8781496937186935144468) (lf 83418980840614172431630340)) (node (lf 11215908654132681343016) (lf 86866653331484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9003002018649834406036) (lf 1144008871808450604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654823035114) (lf 950367284923760682) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10478164998020038606860) (lf 107214061125678) (lf 801730897383931940) (lf 10478164998020038606860)) (node (lf 93696104730989123407757334) (lf 954868679756480540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810645) (lf 98961147363380) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 6936615357632695353352) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 738667307924226060) (lf 10000375941)) (node (lf 26940786647049) (lf 756688302966538264) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356146207) (lf 86866519457822) (lf 35738356146207) (lf 35738356146207)) (node (lf 16712016041) (lf 139646433083464) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3473791) (lf 6936741461720796839950) (lf 1171471)) (node (lf 130303739076749) (lf 7822230218754297856024) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181895) (lf 9371900844932887904296) (lf 5302181895) (lf 5302181895)) (node (lf 136905641205941) (lf 950357387842568212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080579607) (lf 810737553727979550) (lf 93469226172458) (lf 2080579607)) (node (lf 1482805) (lf 783720896249823260) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 7822239238048180518958) (lf 2023641) (lf 2023641)) (node (lf 140204511772910) (lf 1044951123972915250) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 855771900802154638) (lf 1116991671687995444) (lf 1044926379994775590) (lf 855771900802154638)) (node (lf 35737953558569) (lf 1144030862041055260) (lf 35737953558569) (lf 35737953558569)) (node (lf 876611) (lf 100060658876470) (lf 876611) (lf 876611)) (node (lf 3375401) (lf 1098966279136378888) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 8560054939110678544396) (lf 13355835527)) (node (lf 1044928033423917192) (lf 6641539518842936737816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691307167) (lf 6641602578033813061672) (lf 106115691307167) (lf 106115691307167)) (node (lf 9224444023324234301610) (lf 630578720192692232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95668115988614) (lf 878301993096364056) (lf 8707709957593427836942) (lf 95668115988614)) (node (lf 34637904994319) (lf 1116976278525132824) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551661581) (lf 819749694074175532) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130743) (lf 104464342736958) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 954849988058832926) (lf 129753110380592) (lf 1253401)) (node (lf 64325255864341) (lf 95662612267036) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885013) (lf 95662746697774) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 1062965523153518652) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 10939367482) (lf 1062942977795948586) (lf 88253503491431971867082756)) (node (lf 94298575369917379513745432) (lf 6715389548831227346974) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8929278100447367282850) (lf 1116992771199696950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 1062924286098276360) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 639588116658765836) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 13086851144) (lf 1099005860212703280) (lf 88859811120685952419553314)) (node (lf 4362575931) (lf 7084360459103108497438) (lf 4362575931) (lf 4362575931)) (node (lf 9003074085041038983332) (lf 136347495530554) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3195245) (lf 8707709956493916209164) (lf 2885787659)) (node (lf 33538393350187) (lf 9150341748868272947224) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362575921) (lf 9371756729744811786280) (lf 4362575921) (lf 4362575921)) (node (lf 140203773485231) (lf 87970326142988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 107213926793244) (lf 882786895388868628) (lf 1220629)) (node (lf 131404458745999) (lf 9150539907251877609496) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9371810775139363586092) (lf 1744981) (lf 1744981)) (node (lf 136905708437736) (lf 950362886608748582) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2080612379) (lf 94568939356204) (lf 6936723459416915230756) (lf 2080612379)) (node (lf 1098981675319574676) (lf 1116992771199516700) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 864790088797077556) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 720652915320127496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 747685508469276684) (lf 2483101701)) (node (lf 1384489) (lf 116559171977294) (lf 1098981670956531768) (lf 1384489)) (node (lf 12886450356) (lf 86866250907678) (lf 12886450356) (lf 12886450356)) (node (lf 1908841) (lf 1144019866924712000) (lf 1908841) (lf 1908841))) (node (node (lf 1946263557) (lf 3187075) (lf 846764700405825550) (lf 1946263557)) (node (lf 59927477723173) (lf 7084333434206809341976) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336097181701) (lf 864783492666884136) (lf 42336097181701) (lf 42336097181701)) (node (lf 8121131123) (lf 855762000096509966) (lf 8121131123) (lf 8121131123))) (node (node (lf 117110136283283) (lf 13086867484) (lf 747687708834709540) (lf 117110136283283)) (node (lf 92484965266054652776169490) (lf 774711497837576220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 729159) (lf 6715425586424339398702) (lf 729159) (lf 729159)) (node (lf 892989) (lf 1098994318964588586) (lf 892989) (lf 892989))) (node (node (lf 10551960965571011592206) (lf 954870335063883822) (lf 846766893926121508) (lf 10551960965571011592206)) (node (lf 105015642742935) (lf 5235081244) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810649) (lf 98961281613876) (lf 1810649) (lf 1810649)) (node (lf 3178789) (lf 7231790284410349322248) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 7010501415318493364236) (lf 13221666949)) (node (lf 57727112224777) (lf 819738698689249304) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148511) (lf 1144001175227007006) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315742763) (lf 116553870327884) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723143) (lf 107212584484888) (lf 846754799298150414) (lf 5301723143)) (node (lf 1062944631225090188) (lf 7084369463003828371480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259986953) (lf 783720897994670124) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117027414004498612) (lf 950367283447365652) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3691241495) (lf 89620801339422) (lf 855777398426681386) (lf 3691241495)) (node (lf 64325255864371) (lf 864785690750451740) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728663) (lf 95662343929902) (lf 1728663) (lf 1728663)) (node (lf 1148555360443678910) (lf 103359663538232) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12953329823) (lf 107214597996598) (lf 6936777503711955402790) (lf 12953329823)) (node (lf 66524279136297) (lf 6641584558137745408030) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 864791188845625398) (lf 1925349) (lf 1925349)) (node (lf 3260715) (lf 6936714436824497684488) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3473755) (lf 846753699786522636) (lf 1122313)) (node (lf 32438747504683) (lf 711652308840333336) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833775) (lf 774711499716657192) (lf 140200551833775) (lf 140200551833775)) (node (lf 13429720636300764741676) (lf 116009215262728) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3288457225) (lf 878307490654584856) (lf 9002893891570336563214) (lf 3288457225)) (node (lf 61026049810471) (lf 864774696573861912) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153036) (lf 819749695416352812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114783927) (lf 950350791846445092) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428896601853558792) (lf 1116999920575774750) (lf 855781796473192498) (lf 10330428896601853558792)) (node (lf 64324987297813) (lf 1144009971319816220) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711884953) (lf 954858784151928878) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 950367286265937982) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 116561319460922) (lf 8560136020396645777450) (lf 88255274414894044026257412)) (node (lf 94300641436780481642561560) (lf 774706002426953758) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7047258149) (lf 1144014369366589494) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 855758700152291336) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 8559928838321111941132) (lf 1138823)) (node (lf 96218610196615) (lf 139651063988296) (lf 855781789896474674) (lf 96218610196615)) (node (lf 4094124077) (lf 7822230222052832739358) (lf 4094124077) (lf 4094124077)) (node (lf 7449927719) (lf 139646433083450) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3244399) (lf 8707745985290935238668) (lf 9597722763)) (node (lf 24741897609229) (lf 6715389545532692463640) (lf 24741897609229) (lf 24741897609229)) (node (lf 12953567420) (lf 819747496258879528) (lf 12953567420) (lf 12953567420)) (node (lf 1958125) (lf 846753701330124812) (lf 1958125) (lf 1958125))) (node (node (lf 15944596496389) (lf 107214597963804) (lf 7010564470111323176980) (lf 15944596496389)) (node (lf 1071961176664227982) (lf 774706000279355420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 1116987273641525292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905574121688) (lf 1062965521677123622) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3959676955) (lf 954857689941966892) (lf 6936741473815424745508) (lf 3959676955)) (node (lf 1499191) (lf 5100748828) (lf 1499191) (lf 1499191)) (node (lf 1126020867216195738) (lf 1116991671687921716) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3375389) (lf 630578718380752904) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 87970325921804) (lf 4630618117)) (node (lf 57727112241189) (lf 1117009263874179107) (lf 8707746011679214305340) (lf 57727112241189)) (node (lf 1564735) (lf 1116979577060016158) (lf 1564735) (lf 1564735)) (node (lf 13282196222757367775272) (lf 9150539929242110165056) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 42334217805837) (lf 3416479) (lf 1062937482520002574) (lf 42334217805837)) (node (lf 103915460059301) (lf 9150368770466037219352) (lf 103915460059301) (lf 103915460059301)) (node (lf 125358554259650) (lf 954855485617012776) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528305913909) (lf 1062965520066510862) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136283269) (lf 136352529055772) (lf 90170691354660) (lf 117110136283269)) (node (lf 100617462112403) (lf 92362869375004) (lf 100617462112403) (lf 100617462112403)) (node (lf 974931) (lf 810743595539005486) (lf 974931) (lf 974931)) (node (lf 2089087) (lf 116011093688368) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 878307492533633076) (lf 7231970443788607258660) (lf 86441664369572064459407374)) (node (lf 1107989974220161174) (lf 5235114012) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14765719712) (lf 954862082686828596) (lf 14765719712) (lf 14765719712)) (node (lf 3309861) (lf 87970057420808) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 747674507178983436) (lf 2617368583)) (node (lf 57728185999369) (lf 83567984214040) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216705567) (lf 1144001175227039774) (lf 69823216705567) (lf 69823216705567)) (node (lf 16846266603) (lf 1144030862041055308) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 756688304778575896) (lf 6936777490517815869454) (lf 43432789794823)) (node (lf 1433647) (lf 7822239225953552613400) (lf 1433647) (lf 1433647)) (node (lf 12101532535098123534344) (lf 9150368781461153497132) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117027413064843444) (lf 1098994317488193556) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10268893319) (lf 89620801454110) (lf 1071950180540858410) (lf 10268893319)) (node (lf 29140480991253) (lf 954857684640038940) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1116988373153038382) (lf 1777753) (lf 1777753)) (node (lf 991297) (lf 116011630624824) (lf 991297) (lf 991297))) (node (node (lf 319523) (lf 107214598144054) (lf 7010609516003201613862) (lf 319523)) (node (lf 66524816023605) (lf 756691603649003550) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 9150449851752004452406) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 6936723444023752441864) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899151881) (lf 3514795) (lf 1062926485121531916) (lf 4899151881)) (node (lf 90068884532267569981440010) (lf 9150296712871999160344) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1144019871287656622) (lf 9150359772062875484200) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1957999) (lf 116007603929096) (lf 1957999) (lf 1957999))) (node (node (lf 1225005487863463944) (lf 107212584878104) (lf 801728704534691860) (lf 1225005487863463944)) (node (lf 61026049777679) (lf 83567984574488) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322848423038629232654) (lf 864785690750566444) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66528440393785) (lf 846766895469658148) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028832560988168) (lf 878296496611885096) (lf 104464342564920) (lf 10330573028832560988168)) (node (lf 103915996995749) (lf 98960878764060) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 1116988373153202222) (lf 1007709) (lf 1007709)) (node (lf 3408145) (lf 1098994320306765886) (lf 3408145) (lf 3408145))) (node (node (lf 99517145063557) (lf 105564055601216) (lf 103358120001584) (lf 99517145063557)) (node (lf 34638576115755) (lf 9371720695450234617886) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852564517) (lf 105558217064506) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 1071931485487300616) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3227961) (lf 8781496930589865377800) (lf 90117)) (node (lf 8412526040113757855906) (lf 107215269249088) (lf 882808885621522480) (lf 8412526040113757855906)) (node (lf 94905178124558541550665770) (lf 783713201413275678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15638241445) (lf 5100863546) (lf 15638241445) (lf 15638241445))) (node (node (lf 756688309476966532) (lf 3342691) (lf 855760899175546892) (lf 756688309476966532)) (node (lf 783720904639398026) (lf 6715371531134182948888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1581121) (lf 7084333443002902364200) (lf 1581121) (lf 1581121)) (node (lf 13503584176538450182190) (lf 846751503112175624) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1812111379) (lf 1116999920173121560) (lf 738671706507608084) (lf 1812111379)) (node (lf 131403384971431) (lf 83568118824984) (lf 131403384971431) (lf 131403384971431)) (node (lf 696403) (lf 1116987273641410604) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 1062965521542905892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720660063086346376) (lf 954870334661230632) (lf 1044938478381236284) (lf 720660063086346376)) (node (lf 134702322573461) (lf 1144013269854748700) (lf 134702322573461) (lf 134702322573461)) (node (lf 614427) (lf 7084369478396991160372) (lf 614427) (lf 614427)) (node (lf 3178773) (lf 1062977069569114216) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3178821) (lf 6272559594774731063308) (lf 1335435)) (node (lf 127005875364007) (lf 136350381572172) (lf 8781496953679609561138) (lf 127005875364007)) (node (lf 4362575917) (lf 819741998432305182) (lf 4362575917) (lf 4362575917)) (node (lf 15638257863) (lf 105558351347776) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3277173) (lf 6936642382528994508814) (lf 11476787339)) (node (lf 33538393350181) (lf 774702704026288152) (lf 33538393350181) (lf 33538393350181)) (node (lf 614467) (lf 864783491727310888) (lf 614467) (lf 614467)) (node (lf 16577896691) (lf 950349690858405902) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 105557613084700) (lf 7231970434992514236436) (lf 46731190509573)) (node (lf 3288703017) (lf 864777994168942620) (lf 3288703017) (lf 3288703017)) (node (lf 134704470204565) (lf 1144008871808434220) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332411) (lf 116009885696042) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478020865789331144716) (lf 819750800632234030) (lf 855774093315014692) (lf 10478020865789331144716)) (node (lf 93694038668630720082395158) (lf 105557948629020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761933) (lf 7822284277342989189172) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 720654014831771656) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 1071944681640542220) (lf 10000343173)) (node (lf 57728185999399) (lf 1144030862041055299) (lf 9003056047545201262654) (lf 57728185999399)) (node (lf 35738356211759) (lf 7822284265248361283614) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016101) (lf 139646433067080) (lf 16712016101) (lf 16712016101))) (node (node (lf 11543879818) (lf 3383707) (lf 747675607227482126) (lf 11543879818)) (node (lf 130303739125901) (lf 810731500642664472) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 1144006672785178664) (lf 1630279) (lf 1630279)) (node (lf 136905641320629) (lf 950350790772703252) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087250813060) (lf 774708756708950046) (lf 91270202982438) (lf 954862087250813060)) (node (lf 8929043885775664726162) (lf 954855485616750620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038938879508502) (lf 819750793585803310) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457101795695841518534718) (lf 950362887414054962) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 720663361889681550) (lf 954870335466537012) (lf 6936741474914936373286) (lf 720663361889681550)) (node (lf 31339772813353) (lf 136347495546908) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 9372062981116543303732) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 882793497022201864) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 6936741460621285212172) (lf 13355786375)) (node (lf 128104447385737) (lf 6198817661073102192664) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691372719) (lf 9371900839435329765406) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040943787) (lf 9372062998708729348180) (lf 16040943787) (lf 16040943787))) (node (node (lf 86871016292486) (lf 810737553325326360) (lf 7010609502809062080526) (lf 86871016292486)) (node (lf 34637904994343) (lf 83567984459800) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551710789) (lf 810742496161595436) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130803) (lf 116010423418930) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282224791) (lf 107212987547678) (lf 104464342564912) (lf 12282224791)) (node (lf 64325524332597) (lf 95661404307484) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973286937) (lf 7822284274044454305838) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 950363987596787772) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 105564055535674) (lf 855777391849898026) (lf 1400995)) (node (lf 66524816023593) (lf 9371702681051725103134) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 1144014369366540342) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 846751500763267080) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 5460875833932270125068) (lf 548883)) (node (lf 1368103) (lf 1116999922857476160) (lf 1098981670956531760) (lf 1368103)) (node (lf 35738222026805) (lf 9371729702649489375262) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 139646433034298) (lf 16443547845) (lf 16443547845))) (node (node (lf 92369178402948) (lf 3260777) (lf 7010609501709550452748) (lf 92369178402948)) (node (lf 1053937981793255562) (lf 756688305382555672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 4362592305) (lf 810740297138339880) (lf 4362592305) (lf 4362592305)) (node (lf 17114718439) (lf 1062965519663857672) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 92369915805724) (lf 765693303735009300) (lf 12013707411)) (node (lf 105015105872015) (lf 954846689524039704) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 864785691690139692) (lf 1728707) (lf 1728707)) (node (lf 113643491687329514818043960) (lf 116009617195046) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972865490711134344) (lf 878300894926897196) (lf 1099005863165591656) (lf 972865490711134344)) (node (lf 134702322458773) (lf 100060658843676) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 7822239241346715402292) (lf 2056413) (lf 2056413)) (node (lf 3293461) (lf 1099008065611399276) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 139648916504652) (lf 1044938474622779448) (lf 8486285992611741450374)) (node (lf 4094009373) (lf 9150404802561591132190) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 105558351380544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3424633) (lf 87970460073998) (lf 1155085)) (node (lf 59927477755949) (lf 6641611576436974796824) (lf 59927477755949) (lf 59927477755949)) (node (lf 1613893) (lf 1144006672785031208) (lf 1613893) (lf 1613893)) (node (lf 16846315699) (lf 116008006647822) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 10939367452) (lf 9002857866071852417044) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 954849988058529820) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 9150539918246993887276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8255283261) (lf 1044951123436044330) (lf 8255283261) (lf 8255283261))) (node (node (lf 85837127663780156267462668) (lf 878307492130979886) (lf 6936777502612443775012) (lf 85837127663780156267462668)) (node (lf 105015642841255) (lf 1116998268757737500) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 954862082686779444) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 720657313366704136) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 6567779557548658819084) (lf 11074117765)) (node (lf 57727649128485) (lf 774702701744455704) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956079) (lf 86866653675550) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117020816129425576) (lf 1117009263874179144) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080497675) (lf 3506559) (lf 7010528438015769264142) (lf 2080497675)) (node (lf 130304812884109) (lf 9150395792063801491480) (lf 130304812884109) (lf 130304812884109)) (node (lf 126457193447558) (lf 6641611587432091074604) (lf 126457193447558) (lf 126457193447558)) (node (lf 136905641074869) (lf 116008409301012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1677910023) (lf 878300893987373086) (lf 801734202898137130) (lf 1677910023)) (node (lf 33538930286643) (lf 810742494416699420) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777815) (lf 9150404811357684154414) (lf 1777815) (lf 1777815)) (node (lf 140204511772862) (lf 1062965522482430002) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 855771350710796430) (lf 1116999922052169780) (lf 1062940778772693030) (lf 855771350710796430)) (node (lf 35737953558553) (lf 1144050653250650140) (lf 35737953558553) (lf 35737953558553)) (node (lf 942147) (lf 954863182198292534) (lf 942147) (lf 942147)) (node (lf 3162411) (lf 6125057697579801018376) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 8707628891700623392780) (lf 11208417415)) (node (lf 127554691580040) (lf 6715326495137909162008) (lf 127554691580040) (lf 127554691580040)) (node (lf 140200686117039) (lf 6715389554328785485864) (lf 140200686117039) (lf 140200686117039)) (node (lf 1941613) (lf 950336496316022792) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 89620398686232) (lf 8781496933888400261134) (lf 783713206178758790)) (node (lf 61027123601455) (lf 1143997876692008984) (lf 61027123601455) (lf 61027123601455)) (node (lf 12249124504285601153092) (lf 7084369473998944649260) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114783987) (lf 127557510103144) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 954870333990141982) (lf 134151156957232) (lf 31337759301653)) (node (lf 33538661720085) (lf 95662746484764) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368537) (lf 954858784151896110) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 1071972722408276028) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044227608610) (lf 13086851130) (lf 6936777505910978658346) (lf 88255274414894044227608610)) (node (lf 94300641436780481776877608) (lf 774706001218994206) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7315726437) (lf 1144014369366573110) (lf 7315726437) (lf 7315726437)) (node (lf 3309875) (lf 801715504221143048) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 6936615359831718608908) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 13086867528) (lf 1099008059235991600) (lf 88859811084653856798556166)) (node (lf 33539064504349) (lf 810734799177547806) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 139646433067066) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3244397) (lf 8781496932788888633356) (lf 2885804043)) (node (lf 26941055131661) (lf 9371702677753190219800) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362543153) (lf 819747495050919976) (lf 4362543153) (lf 4362543153)) (node (lf 140203773452463) (lf 950352989259120652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15944596496403) (lf 98966985670684) (lf 1062930883168043028) (lf 15944596496403)) (node (lf 1071961176664260774) (lf 9371900836136794882072) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 94563100852268) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708437720) (lf 950363986120392742) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946378259) (lf 107213927055404) (lf 8560036937906308562980) (lf 1946378259)) (node (lf 1098977826827436180) (lf 1144014369366392860) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 98961147248692) (lf 1728667) (lf 1728667)) (node (lf 3473689) (lf 6051162634893771505672) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 765699906978791436) (lf 4630585349)) (node (lf 26940786663461) (lf 116561319460942) (lf 1098986069003108408) (lf 26940786663461)) (node (lf 12886450348) (lf 86866519343134) (lf 12886450348) (lf 12886450348)) (node (lf 66527500509225) (lf 954868679756595264) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3020136461) (lf 3219847) (lf 855771899660582926) (lf 3020136461)) (node (lf 59926403915789) (lf 783709902878392344) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 7822284270745919422504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852679253) (lf 950363984509779982) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516071190661) (lf 116559171977244) (lf 765702107344224292) (lf 99516071190661)) (node (lf 92487031319406406334308386) (lf 783718697226534940) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974937) (lf 810743594331045934) (lf 974937) (lf 974937)) (node (lf 761917) (lf 116010422517808) (lf 761917) (lf 761917))) (node (node (lf 10551960982613777399830) (lf 98966985719860) (lf 1044925280483213348) (lf 10551960982613777399830)) (node (lf 135802505322663) (lf 116553870278684) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832836769) (lf 954862082686812212) (lf 14832836769) (lf 14832836769)) (node (lf 3195173) (lf 738678308946083848) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8560027917512914272268) (lf 13221798021)) (node (lf 31339370061833) (lf 83566776254488) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216705591) (lf 86866653708318) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449960491) (lf 136347495546956) (lf 7449960491) (lf 7449960491))) (node (node (lf 3154370575) (lf 734173610880778264) (lf 855761998687109134) (lf 3154370575)) (node (lf 1062952877763674252) (lf 819738699897421848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729259970569) (lf 783720898263105580) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117027414004367540) (lf 1044951121959649300) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3691175943) (lf 107212987383838) (lf 882798996190953514) (lf 3691175943)) (node (lf 33538661834789) (lf 94562832187420) (lf 33538661834789) (lf 33538661834789)) (node (lf 1630359) (lf 95662612365358) (lf 1630359) (lf 1630359)) (node (lf 1040505) (lf 116011093688376) (lf 1040505) (lf 1040505))) (node (node (lf 12953329817) (lf 864791194952532022) (lf 846767993437749286) (lf 12953329817)) (node (lf 66524279136281) (lf 6715371534432717832222) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 864791189114060854) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 8560027915313891016712) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666164743) (lf 3490139) (lf 855760899175481356) (lf 22541666164743)) (node (lf 90067113590792198824411146) (lf 711652309108768792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833759) (lf 774711499985092648) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906726061) (lf 950349690455752712) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288440841) (lf 89620398800920) (lf 738678309751390228) (lf 3288440841)) (node (lf 61026049810447) (lf 7822284261949826400280) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285601103884) (lf 7822239236948668891180) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781943) (lf 950352990869733412) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 1144003926154002462) (lf 1044932980823097394) (lf 10330573011789929414664)) (node (lf 93091568025198314593337380) (lf 819754091852234780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 1116988373153185838) (lf 778333) (lf 778333)) (node (lf 3457287) (lf 1044951124778221630) (lf 3457287) (lf 3457287))) (node (node (lf 99517413531813) (lf 136350381572154) (lf 8707709972986590625834) (lf 99517413531813)) (node (lf 34638710399027) (lf 774706002561171486) (lf 34638710399027) (lf 34638710399027)) (node (lf 7315693637) (lf 9150539923744552026166) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 882780298319167496) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 8707502790911056789516) (lf 1204359)) (node (lf 127005338443943) (lf 13086867532) (lf 1098976173398360114) (lf 127005338443943)) (node (lf 4094124061) (lf 9150395795362336374814) (lf 4094124061) (lf 4094124061)) (node (lf 7986798631) (lf 1117009263874179130) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3285391) (lf 9002893890470824935436) (lf 10403029131)) (node (lf 59926403964965) (lf 774702702684110872) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115624304800) (lf 819747496393097256) (lf 106115624304800) (lf 106115624304800)) (node (lf 1958121) (lf 950362884863918092) (lf 1958121) (lf 1958121))) (node (node (lf 29139004497941) (lf 10939219996) (lf 9002812830075578630164) (lf 29139004497941)) (node (lf 3288719405) (lf 783713199668314140) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 1144008871808401452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 1071972720931880998) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 954870334929666092) (lf 7010528450110397169700) (lf 10671579283)) (node (lf 34638441930803) (lf 5234966556) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810525) (lf 1144013269854797876) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 6936606350433440595976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 846764700271607820) (lf 2483200005)) (node (lf 31339370061863) (lf 1117009263874179139) (lf 8707908141265799938108) (lf 31339370061863)) (node (lf 35738356244535) (lf 1144001175226892318) (lf 35738356244535) (lf 35738356244535)) (node (lf 13282196222757233557544) (lf 9371900858127027437632) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 1098966279539032078) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 9371729699350954491928) (lf 95119232770189) (lf 95119232770189)) (node (lf 116561454579844) (lf 1116985074618269736) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564565) (lf 1071934784022405134) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 139648916504604) (lf 846766900637040676) (lf 810731505810817156)) (node (lf 133602945179827) (lf 864783491727163420) (lf 133602945179827) (lf 133602945179827)) (node (lf 679959) (lf 810743595673223214) (lf 679959) (lf 679959)) (node (lf 8523833455) (lf 129756532932656) (lf 8523833455) (lf 8523833455))) (node (node (lf 88521357615247) (lf 98966985867316) (lf 8560136017098110894116) (lf 88521357615247)) (node (lf 1107986125593821334) (lf 116553870311452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843877) (lf 1116991671688085556) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 801728703729385480) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79187223900077411688054791) (lf 3490133) (lf 6936723446222775697420) (lf 79187223900077411688054791)) (node (lf 89464347790445215167578120) (lf 83568118431768) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 34638307647519) (lf 954849988058923038) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906726091) (lf 1144050653250650188) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 774708756306296856) (lf 846754799298215950) (lf 43433863667727)) (node (lf 26941189349415) (lf 9150404799263056248856) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101532535098123517960) (lf 9371729710346070769708) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023543) (lf 116009483894820) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 107212987498526) (lf 1098971778305130538) (lf 12282175639)) (node (lf 64324987412517) (lf 1116987273641295900) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 1144009971319914542) (lf 5973385289) (lf 5973385289)) (node (lf 211114689232960) (lf 127557509644344) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 352291) (lf 107214598160438) (lf 8707709970787567370278) (lf 352291)) (node (lf 31339638497305) (lf 756691603917439006) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990887) (lf 9371810780636921724982) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 8560036922513145774088) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899282953) (lf 3162467) (lf 1071933684510490636) (lf 4899282953)) (node (lf 96218878664843) (lf 9371657641756916432920) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019871287656606) (lf 9371720700947792756776) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69826438324303) (lf 950357387037261832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 149536802717708) (lf 89620398850072) (lf 846764700808478740) (lf 149536802717708)) (node (lf 91277957943850287122169870) (lf 83568118792216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339945998) (lf 94562832302124) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147449) (lf 950362886474530852) (lf 8121147449) (lf 8121147449))) (node (node (lf 10330573028832560971784) (lf 819747502097350696) (lf 127554087092280) (lf 10330573028832560971784)) (node (lf 103915996995733) (lf 98961147199516) (lf 103915996995733) (lf 103915996995733)) (node (lf 761883) (lf 9150539919346505515054) (lf 761883) (lf 761883)) (node (lf 3440913) (lf 1044951125180874820) (lf 3440913) (lf 3440913))) (node (node (lf 125906229469349) (lf 107215269199936) (lf 127550328602672) (lf 125906229469349)) (node (lf 34638576115739) (lf 6641611579735509680158) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778560549) (lf 105558351282234) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 1098953083654176776) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 9002857859474782650376) (lf 90119)) (node (lf 8412490009117514285188) (lf 954868685058244672) (lf 1044938474622779440) (lf 8412490009117514285188)) (node (lf 94905178124558541550665754) (lf 783713201681711134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 5235081274) (lf 16443613413) (lf 16443613413))) (node (node (lf 83572078723204) (lf 3178857) (lf 1044912086343680012) (lf 83572078723204)) (node (lf 1053937981860438178) (lf 756688304174596120) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 35738356260913) (lf 783718698971414568) (lf 35738356260913) (lf 35738356260913)) (node (lf 13503516619794991923246) (lf 950363984107126792) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 6936714443421567451156) (lf 3422724115)) (node (lf 105015105904783) (lf 954846689524023320) (lf 105015105904783) (lf 105015105904783)) (node (lf 942163) (lf 1144008871808286764) (lf 942163) (lf 942163)) (node (lf 66528305946681) (lf 1071972720797663268) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7969714099905612644488) (lf 783720904101576748) (lf 1062952876890751036) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 100059450884124) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007643) (lf 819754093060210740) (lf 1007643) (lf 1007643)) (node (lf 3195157) (lf 1071984268823871592) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3195205) (lf 666609713886167052) (lf 1597579)) (node (lf 127005875298439) (lf 136347495530563) (lf 9002857882564526833714) (lf 127005875298439)) (node (lf 4362575901) (lf 819741998700740638) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 954868679756546112) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3252619) (lf 9002677718788222386190) (lf 11476885643)) (node (lf 26941055082509) (lf 7822194189957278826520) (lf 26941055082509) (lf 26941055082509)) (node (lf 1614019) (lf 92363809046568) (lf 1614019) (lf 1614019)) (node (lf 16846332147) (lf 950350790370050062) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 107215269134364) (lf 8560136008302017871892) (lf 46732801187861)) (node (lf 4362477613) (lf 86866250678300) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406084) (lf 954857684640317484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 950362886877184042) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164980977407000588) (lf 878301994572759086) (lf 1044925280483147812) (lf 10478164980977407000588)) (node (lf 93696104730989123407855654) (lf 105558217064476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 9150449850652492824628) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 639585917098639368) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 1098966279404814348) (lf 11074084997)) (node (lf 57727112241161) (lf 1144030866671910996) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356211743) (lf 9150449838557864919070) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241449) (lf 116553870327880) (lf 15638241449) (lf 15638241449))) (node (node (lf 94567463469188) (lf 3408255) (lf 6936723447322287325198) (lf 94567463469188)) (node (lf 103915460010125) (lf 810731500911099928) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302198343) (lf 1116985074618318888) (lf 5302198343) (lf 5302198343)) (node (lf 134706483601589) (lf 950352989795991572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 878296495940796446) (lf 846768000148668454) (lf 1237015)) (node (lf 1089970077883973778) (lf 1116985074618007580) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777875) (lf 7084369475098456277038) (lf 1777875) (lf 1777875)) (node (lf 140204578889919) (lf 950363986925699122) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 855771900802187414) (lf 1116991671687872547) (lf 91263223595046) (lf 855771900802187414)) (node (lf 31339772813337) (lf 139646433083420) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 864791188308705334) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 1044923083607834632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 7010528436916257636364) (lf 10134610055)) (node (lf 92919873962120) (lf 6346391613663047041048) (lf 92919873962120) (lf 92919873962120)) (node (lf 106115691372703) (lf 9372062969021915398174) (lf 106115691372703) (lf 106115691372703)) (node (lf 16846250155) (lf 116009886015530) (lf 16846250155) (lf 16846250155))) (node (node (lf 95667109314694) (lf 878300893584719896) (lf 7231970431693979353102) (lf 95667109314694)) (node (lf 26941189316623) (lf 83568118677528) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 7822230229749414133804) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 14161281080) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159239) (lf 954849988058570782) (lf 107762877497392) (lf 12282159239)) (node (lf 31339638464533) (lf 864786790262095900) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901657) (lf 9150449847353957941294) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 950367286131720252) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 107215269134394) (lf 882798990016774186) (lf 1466531)) (node (lf 66524816023577) (lf 6420241643651337650206) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 100060793241654) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 882780298319101960) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 720654015100207116) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1144019869408149568) (lf 1062957271447273520) (lf 30239724216359)) (node (lf 35738222026797) (lf 6715425577628246376478) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547813) (lf 5235114042) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3342697) (lf 7231970430594467725324) (lf 1006739467)) (node (lf 1417261) (lf 756688305516773400) (lf 1417261) (lf 1417261)) (node (lf 35738222010417) (lf 7822230227550390878248) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911023) (lf 1071972718918615048) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 107213658325020) (lf 6936741465019331723284) (lf 12013723795)) (node (lf 131404458746023) (lf 1116976278525296664) (lf 131404458746023) (lf 131404458746023)) (node (lf 1990867) (lf 7822284272944942678060) (lf 1990867) (lf 1990867)) (node (lf 136905775554793) (lf 950357389050527782) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711117960) (lf 94568939323436) (lf 747687701318516772) (lf 972865490711117960)) (node (lf 846776247694688404) (lf 100060793061404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810587) (lf 9150404814656219037748) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 1099009165123027054) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8707529812508821061644) (lf 1089541)) (node (lf 8486322021408760414342) (lf 139646433067075) (lf 1062952873400696888) (lf 8486322021408760414342)) (node (lf 95507501207548606221221916) (lf 9371765731446508404766) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15503777959) (lf 954868679756578880) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946263563) (lf 3449251) (lf 801728704132038670) (lf 1946263563)) (node (lf 59926672416781) (lf 6715398552731947221016) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412161093) (lf 864783492264230952) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224480056519836713138) (lf 846754800841752590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371656237060) (lf 13086851100) (lf 9002866873271107174420) (lf 83418980840616371656237060)) (node (lf 32439284441139) (lf 1116979577059786780) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002017000365523092) (lf 9371900847131911159852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958573) (lf 1062965521945559082) (lf 958573) (lf 958573))) (node (node (lf 10478164998020038557708) (lf 107214061289518) (lf 7010564478907416199204) (lf 10478164998020038557708)) (node (lf 105015642841239) (lf 1144019866924613660) (lf 105015642841239) (lf 105015642841239)) (node (lf 1040479) (lf 1116991671688036404) (lf 1040479) (lf 1040479)) (node (lf 3490079) (lf 666607515399782408) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 738667308461096972) (lf 13221601413)) (node (lf 31338833158153) (lf 783709901133414424) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823350956063) (lf 954849988058873886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925227) (lf 1144030862041055304) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3244417) (lf 8560054940210190172174) (lf 5301723147)) (node (lf 846771849111306380) (lf 9371756720948718764056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259987013) (lf 6715398563727063498796) (lf 57729259987013) (lf 57729259987013)) (node (lf 134705544077493) (lf 950362885400789012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691192343) (lf 819744752982736926) (lf 93469226237994) (lf 3691192343)) (node (lf 31339638579237) (lf 819749693805658140) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 9371765740242601426990) (lf 1728711) (lf 1728711)) (node (lf 140204511707326) (lf 1071972721737187378) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 106113677910169) (lf 1144021519816441908) (lf 1098969576328527910) (lf 106113677910169)) (node (lf 66524816023607) (lf 6346436652957855711262) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 1116992771199549494) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 738665108900970504) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8781415867995595816972) (lf 13356032135)) (node (lf 127554691563656) (lf 711652307900809240) (lf 127554691563656) (lf 127554691563656)) (node (lf 140200686117023) (lf 774711498777133096) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693645) (lf 950337595827666952) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739465) (lf 107212584730648) (lf 9002857862773317533710) (lf 1006739465)) (node (lf 61026184060943) (lf 864774696171208728) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 819749695013699628) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880247) (lf 130856044986478) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 1116979577059827742) (lf 97867272749106) (lf 31337759285257)) (node (lf 64325524299813) (lf 954858784151683100) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040025) (lf 1116988373153153070) (lf 2040025) (lf 2040025)) (node (lf 3326211) (lf 1098981670956720188) (lf 3326211) (lf 3326211))) (node (node (lf 88255274378863047984037892) (lf 10939383866) (lf 846770192461004842) (lf 88255274378863047984037892)) (node (lf 94300641436780481776877592) (lf 7084324430306089467934) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 7852597349) (lf 954863182198456374) (lf 7852597349) (lf 7852597349)) (node (lf 3326259) (lf 6936777487219280986120) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7010402336126691033100) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 116561319460936) (lf 1099009158747635760) (lf 88859811120682653817520134)) (node (lf 4094124085) (lf 810734799445983262) (lf 4094124085) (lf 4094124085)) (node (lf 7449944167) (lf 116553870327866) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3342701) (lf 9002857861673805905932) (lf 5033287691)) (node (lf 59926672416811) (lf 6420241640352802766872) (lf 59926672416811) (lf 59926672416811)) (node (lf 11806208975238779568176) (lf 7084369471799921393704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1144045712696983726) (lf 116007872364556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46730922074131) (lf 107214463729692) (lf 801722101290909716) (lf 46730922074131)) (node (lf 1071952929991475342) (lf 9372062965723380514840) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 94563235069996) (lf 64327135043605) (lf 64327135043605)) (node (lf 1121531563521933528) (lf 950367284655325222) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378251) (lf 94568939372588) (lf 765702099828031524) (lf 1946378251)) (node (lf 9002857884217955877012) (lf 105557411708956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 98961281466420) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 6272523563778688778248) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 87970325856268) (lf 1409392645)) (node (lf 31338833174565) (lf 136352529055822) (lf 8707718990081450033212) (lf 31338833174565)) (node (lf 12685050028) (lf 86866653560862) (lf 12685050028) (lf 12685050028)) (node (lf 13282196222757368004648) (lf 1116998268757852224) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5167620109) (lf 3375485) (lf 882793497424855054) (lf 5167620109)) (node (lf 59927477723149) (lf 783709903146827800) (lf 59927477723149) (lf 59927477723149)) (node (lf 97926681115941660810297348) (lf 9150449844055423057960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121131093) (lf 950367283044712462) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108257235077) (lf 116561319460892) (lf 90170691289124) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 810740295393411100) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729111) (lf 7084360467899201519662) (lf 729111) (lf 729111)) (node (lf 7852630077) (lf 5570494512) (lf 7852630077) (lf 7852630077))) (node (node (lf 10551960982613777399822) (lf 107214463778868) (lf 1098968476816965668) (lf 10551960982613777399822)) (node (lf 855784546461073558) (lf 136347495497756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810593) (lf 1116991671688069172) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 747685508200841224) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3391829) (lf 8707601870102859120652) (lf 1105927)) (node (lf 57728186064937) (lf 864774695634042904) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576082975) (lf 954849988058906654) (lf 34638576082975) (lf 34638576082975)) (node (lf 7181262891) (lf 139646433083468) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301854223) (lf 878288798956634136) (lf 1044913185855242254) (lf 5301854223)) (node (lf 8707709974640019669132) (lf 819738700165857304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532535098123534404) (lf 783720898397323308) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150688575524852891828) (lf 1062965520469164052) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10268893331) (lf 864780749256523806) (lf 1044928582776586282) (lf 10268893331)) (node (lf 33538661834773) (lf 94563100622876) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023575) (lf 95662746583086) (lf 2023575) (lf 2023575)) (node (lf 1040449) (lf 103360468844600) (lf 1040449) (lf 1040449))) (node (node (lf 105563922088088) (lf 878307492667850806) (lf 855775192826708006) (lf 105563922088088)) (node (lf 35737953542185) (lf 756691602709479454) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876163) (lf 864791189248278582) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 747672308155727880) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134925950983) (lf 3539291) (lf 882782497342357516) (lf 40134925950983)) (node (lf 90068884478223274941366282) (lf 711652309242986520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551768223) (lf 774711500119310376) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906676909) (lf 950350789967396872) (lf 15906676909) (lf 15906676909))) (node (node (lf 1225005487863463944) (lf 107212584845336) (lf 765699907515662356) (lf 1225005487863463944)) (node (lf 34637770711055) (lf 9150449835259330035736) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197556239) (lf 9150404810258172526636) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372063017957968363702) (lf 950357388916310052) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560988180) (lf 1144021518340046878) (lf 1071954578587369522) (lf 10330573028832560988180)) (node (lf 93091568025198314593337364) (lf 98959939239964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 1144009971320061998) (lf 761939) (lf 761939)) (node (lf 3293453) (lf 1062965523287736382) (lf 3293453) (lf 3293453))) (node (node (lf 95119098552453) (lf 136352529055802) (lf 8560145027595900534826) (lf 95119098552453)) (node (lf 34638710399019) (lf 7822194193255813709854) (lf 34638710399019) (lf 34638710399019)) (node (lf 7315693605) (lf 9371900852629469298742) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 1044909887320424456) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 8781289767206029213708) (lf 1335431)) (node (lf 100616656707719) (lf 116559171977292) (lf 7010609522600271380530) (lf 100616656707719)) (node (lf 35738221977629) (lf 9371756724247253647390) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1144030862041055290) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3342703) (lf 9003056020057410568204) (lf 11476770955)) (node (lf 33538124898317) (lf 7084324427007554584600) (lf 33538124898317) (lf 33538124898317)) (node (lf 12953567392) (lf 7822239234749645635624) (lf 12953567392) (lf 12953567392)) (node (lf 1941737) (lf 855760900584882188) (lf 1941737) (lf 1941737))) (node (node (lf 46731190542357) (lf 13086703644) (lf 846758097833099284) (lf 46731190542357)) (node (lf 35737416622121) (lf 810734797835190300) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974708232082422267924) (lf 94563235102764) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040507) (lf 1098994318696153126) (lf 1040507) (lf 1040507))) (node (node (lf 10671579275) (lf 1116987276527599660) (lf 8707628904894762926116) (lf 10671579275)) (node (lf 31339772796967) (lf 116553870163996) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 864790089333997620) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 7010393326728413020168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 882793497290637324) (lf 4630683653)) (node (lf 26940786663433) (lf 1117009268907638868) (lf 9003056046445689634876) (lf 26940786663433)) (node (lf 35738356244527) (lf 864777994706092062) (lf 35738356244527) (lf 35738356244527)) (node (lf 16712016103) (lf 5235114056) (lf 16712016103) (lf 16712016103))) (node (node (lf 94567463469188) (lf 3506557) (lf 738668407435853838) (lf 94567463469188)) (node (lf 130303739125925) (lf 6715425574329711493144) (lf 130303739125925) (lf 130303739125925)) (node (lf 125357547602052) (lf 1144006672785145896) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852433461) (lf 1071972719321268238) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 139651063988252) (lf 1044925284241702948) (lf 954846693886673028)) (node (lf 133602810945683) (lf 92363808899100) (lf 133602810945683) (lf 133602810945683)) (node (lf 778263) (lf 7822230230848925761582) (lf 778263) (lf 778263)) (node (lf 8523800687) (lf 130856044576816) (lf 8523800687) (lf 8523800687))) (node (node (lf 88521357582479) (lf 107214463926324) (lf 8707709969688055742500) (lf 88521357582479)) (node (lf 1107989974220062870) (lf 136347495530524) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876645) (lf 1144013269854961716) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 87970057486344) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 765688905688498188) (lf 9597689991)) (node (lf 92919941079177) (lf 954846689523630104) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216672815) (lf 1116979577060179998) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906726059) (lf 1117009263874179150) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 878296495538143256) (lf 855761998687174670) (lf 96217938911371)) (node (lf 34637904994347) (lf 9371765728147973521432) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302231115) (lf 7084360466799689891884) (lf 5302231115) (lf 5302231115)) (node (lf 8121147447) (lf 116009618112550) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 89620801486878) (lf 97867272699952) (lf 10671546515)) (node (lf 64324987412501) (lf 1144008871808172060) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 864786790799114286) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 129756532932664) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 954863187500105782) (lf 8781496947082539794470) (lf 417827)) (node (lf 66524279119913) (lf 756691604051656734) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892547) (lf 100060658991158) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 765686706665242632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 1098955282677366796) (lf 40134926082057)) (node (lf 129204361732267) (lf 6346436649659320827928) (lf 129204361732267) (lf 129204361732267)) (node (lf 1144019871287591070) (lf 6641611585233067819048) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61030076637231) (lf 116007603994632) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 149536802717704) (lf 107212584894488) (lf 1062937482922655764) (lf 149536802717704)) (node (lf 91277957943850287122137102) (lf 954846689523990552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339913230) (lf 94563100737580) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 950363985986175012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88520954929301) (lf 92369915953192) (lf 134151156957240) (lf 88520954929301)) (node (lf 134702859460787) (lf 98961281417244) (lf 134702859460787) (lf 134702859460787)) (node (lf 680011) (lf 9371900848231422787630) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 1062965523690389572) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 105564055633984) (lf 129749620293680) (lf 99517413499013)) (node (lf 32439015923739) (lf 6715398556030482104350) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 954868679756480570) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 7231970428395444469768) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 7231979435594699227144) (lf 155655)) (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 1062952873400696880) (lf 8412526037914533249156)) (node (lf 94905178124558541550600218) (lf 7822203200455068467230) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676933) (lf 116553870278714) (lf 15906676933) (lf 15906676933))) (node (node (lf 92368171745412) (lf 3211625) (lf 1062926485121597452) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 7084306412609045069848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 35738356228145) (lf 9371729708147047514152) (lf 35738356228145) (lf 35738356228145)) (node (lf 17114718443) (lf 950367282642059272) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 89620801110044) (lf 7010501419716539875348) (lf 10134659219)) (node (lf 131404458746027) (lf 1116976278525280280) (lf 131404458746027) (lf 131404458746027)) (node (lf 679955) (lf 864785691287486508) (lf 679955) (lf 679955)) (node (lf 8121032761) (lf 1098994318561935396) (lf 8121032761) (lf 8121032761))) (node (node (lf 972865490711134356) (lf 878297596391964716) (lf 1071960076145508412) (lf 972865490711134356)) (node (lf 134702859460773) (lf 864791188308672540) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 819754093328646196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227925) (lf 1099005866588143720) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3227973) (lf 6567707499954620760076) (lf 1335443)) (node (lf 6715398561535624495238) (lf 136352529055820) (lf 855787287454646328) (lf 6715398561535624495238)) (node (lf 4094074925) (lf 819741998834958366) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 1116998268757803072) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3375481) (lf 738678309348737038) (lf 13624500363)) (node (lf 59926672416805) (lf 9150359763266782461976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630403) (lf 92364211699752) (lf 1630403) (lf 1630403)) (node (lf 16443662515) (lf 950352989393338382) (lf 16443662515) (lf 16443662515))) (node (node (lf 83417800140907063963435012) (lf 10939334684) (lf 8707709960891962720276) (lf 83417800140907063963435012)) (node (lf 4362477609) (lf 86866519113756) (lf 4362477609) (lf 4362477609)) (node (lf 8117540287063797563540) (lf 1116987273641574444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 950363986388828202) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164998020038606868) (lf 95668450836526) (lf 1062939679261065252) (lf 10478164998020038606868)) (node (lf 93696104730989123407855638) (lf 105558351282204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761885) (lf 9371810779537410097204) (lf 761885) (lf 761885)) (node (lf 3408159) (lf 639585917635510280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 6272631652368769122316) (lf 13221568645)) (node (lf 31339370061861) (lf 711652306021744664) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956087) (lf 9371810767442782191646) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904835899561) (lf 136347495546952) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11543879812) (lf 3441023) (lf 765690005736996878) (lf 11543879812)) (node (lf 130304812884133) (lf 810731501045317656) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528711) (lf 9150539916047970631720) (lf 4899528711) (lf 4899528711)) (node (lf 136905641205973) (lf 116008409235476) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1677910035) (lf 783715955963707422) (lf 1044926383753330726) (lf 1677910035)) (node (lf 1089971177395601554) (lf 1144006672784883740) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 819750794793762862) (lf 1777863) (lf 1777863)) (node (lf 140204578824383) (lf 950367285460631602) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 855771900802187406) (lf 1116991674574110772) (lf 846767993437683750) (lf 855771900802187406)) (node (lf 66524279136309) (lf 1117009263874179100) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 100060390441014) (lf 942187) (lf 942187)) (node (lf 3326247) (lf 1062937482117349384) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 7231889365801174908940) (lf 11208351879)) (node (lf 127554691580068) (lf 6420178589958019465240) (lf 127554691580068) (lf 127554691580068)) (node (lf 140200686117047) (lf 6420241649148895789096) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772246187) (lf 130856044576863) (lf 15772246187) (lf 15772246187))) (node (node (lf 95668115988618) (lf 819744752580083736) (lf 8560136005003482988558) (lf 95668115988618)) (node (lf 61026184060967) (lf 954846689523875864) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458639373) (lf 9371756731943835041836) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 103364831109180) (lf 16712130791) (lf 16712130791))) (node (node (lf 6715326495144419672198) (lf 954852741804097566) (lf 127554087092272) (lf 6715326495144419672198)) (node (lf 64325255864357) (lf 95662343831580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777877) (lf 9371810776238875213870) (lf 1777877) (lf 1777877)) (node (lf 3285391) (lf 1044951124644003900) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 13086818362) (lf 1044928579018031146) (lf 1351717)) (node (lf 66524279021593) (lf 6641602572536254922782) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 954863182198439990) (lf 1990819) (lf 1990819)) (node (lf 3227955) (lf 1044909887320358920) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 639588116121894924) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1144021520621748288) (lf 1071984262045827120) (lf 88858040197222780681601030)) (node (lf 35738222026781) (lf 810734798238023710) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369543845) (lf 116553870311482) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812045835) (lf 3178861) (lf 8560136003903971360780) (lf 1812045835)) (node (lf 26941055131685) (lf 7822176175558769311768) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362575929) (lf 9150395800859894513704) (lf 4362575929) (lf 4362575929)) (node (lf 17114718383) (lf 1098994316682887176) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 94568939094044) (lf 846758097833033748) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 1143997876692172824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 9150449846254446313516) (lf 1728659) (lf 1728659)) (node (lf 1121531563521933528) (lf 116009617260582) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 107213927022636) (lf 747687701855387684) (lf 1269787)) (node (lf 1098981675319574692) (lf 954863182198259740) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 9371765743541136310324) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 5460866824533992112136) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 738678309214519308) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 139651063988300) (lf 1071960072789655608) (lf 8486322024707295297670)) (node (lf 106115557138605) (lf 864777994169171998) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266164902) (lf 1116998268757835840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 3539321) (lf 87970460139534) (lf 42333143932939)) (node (lf 33538124849165) (lf 783709901938868248) (lf 33538124849165) (lf 33538124849165)) (node (lf 55530505183301) (lf 864783492532666408) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007157) (lf 950362884998135822) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 10939383836) (lf 9003056024455457079316) (lf 99516071190675)) (node (lf 63225878470707) (lf 1144001175226662940) (lf 63225878470707) (lf 63225878470707)) (node (lf 778329) (lf 9372062976718496792620) (lf 778329) (lf 778329)) (node (lf 958525) (lf 1071972721200316458) (lf 958525) (lf 958525))) (node (node (lf 1302559) (lf 954858789453594670) (lf 9002812838871671652388) (lf 1302559)) (node (lf 135802505322675) (lf 5100863516) (lf 135802505322675) (lf 135802505322675)) (node (lf 778271) (lf 1144013269854912564) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 6936642379230459625480) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 6936714439023520940044) (lf 11074183301)) (node (lf 57728185999397) (lf 810731499300290584) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576148527) (lf 1116979577060130846) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449976939) (lf 1144050653250650184) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 89620398440472) (lf 78069084061710) (lf 2080497671)) (node (lf 1062952877763674276) (lf 819738698957897752) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 40136939708425) (lf 783720897055146028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117027414004498644) (lf 950363984912433172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080563207) (lf 878301993499017246) (lf 846770199171924010) (lf 2080563207)) (node (lf 31339638579221) (lf 94561892663324) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023635) (lf 864786790262194222) (lf 2023635) (lf 2023635)) (node (lf 140204243271870) (lf 1098994319501459506) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829785) (lf 100066497347638) (lf 801731996895559718) (lf 10805829785)) (node (lf 31339772715033) (lf 6420223629252828135454) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1144014369366425654) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 738665109437841416) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 76969572433932) (lf 7305658333200028598407)) (node (lf 1400875) (lf 7084261376612771282968) (lf 1400875) (lf 1400875)) (node (lf 105015642808479) (lf 7084324435803647606824) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315497005) (lf 950340894362599432) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288457229) (lf 864780748853870616) (lf 8560145012202737745934) (lf 3288457229)) (node (lf 25841409253391) (lf 864774696439644184) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124496039062568972) (lf 819749695282135084) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114783975) (lf 134151156957267) (lf 17114783975) (lf 17114783975))) (node (node (lf 48932092846101) (lf 1116979577060089886) (lf 846774597218435122) (lf 48932092846101)) (node (lf 64325524299797) (lf 1116988373152940060) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777817) (lf 1144009971320029230) (lf 1777817) (lf 1777817)) (node (lf 3350935) (lf 1098994320172548156) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 13086867514) (lf 7231970447087142141994) (lf 88255274414891845003001860)) (node (lf 94300641405253634983526424) (lf 774706002158518302) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7047258181) (lf 1116992771199713334) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 846751500763332616) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 7231763265011608305676) (lf 1597573)) (node (lf 100617059377319) (lf 136352529055816) (lf 846774590507515954) (lf 100617059377319)) (node (lf 33539064438813) (lf 810734799580200990) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 136347495546938) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3162479) (lf 7231979437793722482700) (lf 5033517067)) (node (lf 33538124898341) (lf 6641602569237720039448) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691421857) (lf 819747495990444072) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040960233) (lf 76971384438796) (lf 16040960233) (lf 16040960233))) (node (node (lf 46731190509587) (lf 100066497314844) (lf 6936777493816350752788) (lf 46731190509587)) (node (lf 1071961176664260750) (lf 756691601501437980) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 954857684640268332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708339416) (lf 1044951123167608870) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3959660571) (lf 107213927071788) (lf 6567806592340562624548) (lf 3959660571)) (node (lf 1098981675319459988) (lf 4832313372) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056347) (lf 954862082686664756) (lf 2056347) (lf 2056347)) (node (lf 3522841) (lf 630578717843881992) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3539273) (lf 801728703997820940) (lf 2483134469)) (node (lf 22542605918217) (lf 139651063988302) (lf 9002866895261339729980) (lf 22542605918217)) (node (lf 105565801316524) (lf 954849988058759198) (lf 105565801316524) (lf 105565801316524)) (node (lf 13282128667113555558440) (lf 1144019866924728384) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5167751181) (lf 3391869) (lf 1044923084010487822) (lf 5167751181)) (node (lf 90673421238059478307651596) (lf 7822203197156533583896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943859833552900) (lf 9371810772940340330536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121131061) (lf 1044951121556996110) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136316053) (lf 136350381572124) (lf 801730904363253796) (lf 117110136316053)) (node (lf 92487031319405306755432466) (lf 819747494782369820) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 680007) (lf 810743595270570030) (lf 680007) (lf 680007)) (node (lf 14020074998952721350716) (lf 14160429104) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10551960982613777367054) (lf 864790095440904244) (lf 7010609514903689986084) (lf 10551960982613777367054)) (node (lf 1107989974220161190) (lf 139646433034268) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777825) (lf 1144013269854945332) (lf 1777825) (lf 1777825)) (node (lf 3260709) (lf 765699906710355976) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 6272640659568023879692) (lf 2617319431)) (node (lf 57727649128457) (lf 83567715778584) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705583) (lf 1116979577060163614) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040960235) (lf 1117009263874179148) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 756694357796782104) (lf 1071934784022118414) (lf 5301985295)) (node (lf 1062952877763625100) (lf 819738700300075032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12101460469257547055112) (lf 7822203208151649861676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1103514964915290292) (lf 1071972719723921428) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 1062942981286101034) (lf 10671562903)) (node (lf 64325524299827) (lf 94563234840604) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108004269683425430) (lf 954858784151781422) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8523817025) (lf 116011227922488) (lf 8523817025) (lf 8523817025))) (node (node (lf 303139) (lf 107214598111286) (lf 1044926379994841126) (lf 303139)) (node (lf 35737953542169) (lf 7084306415907579953182) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876131) (lf 7822284278442500816950) (lf 1876131) (lf 1876131)) (node (lf 3522861) (lf 747672308692598792) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 1044912086343614476) (lf 2751668233)) (node (lf 90068884532266470469812234) (lf 7822131139562495524888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 864796144030826654) (lf 7822194198753371848744) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307833233580) (lf 950352988990685192) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 149534520999944) (lf 89620398833688) (lf 87970862727188) (lf 149534520999944)) (node (lf 61027123585063) (lf 9371810764144247308312) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879339946054) (lf 9371765739143089799212) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2039929) (lf 116009483042852) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 774711505823563816) (lf 103364830920760) (lf 84628054252196339615170568)) (node (lf 93091568025198314593222676) (lf 864790088797028380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761931) (lf 954858784151945262) (lf 761931) (lf 761931)) (node (lf 3375377) (lf 1071972722542493758) (lf 3375377) (lf 3375377))) (node (node (lf 125905692598437) (lf 139651063988282) (lf 846774590507466800) (lf 125905692598437)) (node (lf 33539064487979) (lf 9150359766565317345310) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 105557948629050) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1062924286098341896) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 720657313635139596) (lf 1597575)) (node (lf 127005875314855) (lf 116561319460940) (lf 8560136024794692288562) (lf 127005875314855)) (node (lf 4362575925) (lf 819741997492781086) (lf 4362575925) (lf 4362575925)) (node (lf 16040927463) (lf 1144050653250650170) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3482023) (lf 9003074034455920082956) (lf 13624254603)) (node (lf 59927477723179) (lf 774702703623634968) (lf 59927477723179) (lf 59927477723179)) (node (lf 12953551008) (lf 9150404808059149271080) (lf 12953551008) (lf 12953551008)) (node (lf 15973843176) (lf 1062965519932293132) (lf 15973843176) (lf 15973843176))) (node (node (lf 46730922074117) (lf 105557411520540) (lf 1098959680723943444) (lf 46730922074117)) (node (lf 3288719401) (lf 819741997224149020) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726246480931749908) (lf 954857684640301100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007675) (lf 116009885630506) (lf 1007675) (lf 1007675))) (node (node (lf 86871821664394) (lf 1116987273641484332) (lf 90163711967268) (lf 86871821664394)) (node (lf 34638441930791) (lf 136347495383068) (lf 34638441930791) (lf 34638441930791)) (node (lf 761941) (lf 864790089602433076) (lf 761941) (lf 761941)) (node (lf 3473693) (lf 7231754255613330292744) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 1044923083876270092) (lf 4630814725)) (node (lf 57727649128487) (lf 1144030862041055267) (lf 8781713131959281877052) (lf 57727649128487)) (node (lf 35738356244511) (lf 864777994974527518) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257833) (lf 116553870311496) (lf 15638257833) (lf 15638257833))) (node (node (lf 9463480452) (lf 3539325) (lf 6936714440123032567822) (lf 9463480452)) (node (lf 103915460059277) (lf 810731499703140376) (lf 103915460059277) (lf 103915460059277)) (node (lf 1026937276495052932) (lf 954855485617045544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 112434528969722038816768052) (lf 1098994317085540366) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087250813074) (lf 756694358199435294) (lf 1062939682751217700) (lf 954862087250813074)) (node (lf 819754100241744018) (lf 92364077334556) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 581655) (lf 9150395804158429397038) (lf 581655) (lf 581655)) (node (lf 8523800639) (lf 116010422566962) (lf 8523800639) (lf 8523800639))) (node (node (lf 105014166282391) (lf 107214463942708) (lf 9002857874867945439268) (lf 105014166282391)) (node (lf 9076653868811560468630) (lf 139646433067036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 9150539922645040398388) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 846764700003172360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 6567806579146423091212) (lf 10134560903)) (node (lf 128104447402149) (lf 1116976278524887064) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216672799) (lf 1144001175227056158) (lf 69823216672799) (lf 69823216672799)) (node (lf 16846282987) (lf 1144030862041055310) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 783715955561054232) (lf 1062927584633225230) (lf 96217938911367)) (node (lf 26941189349391) (lf 864774695634288664) (lf 26941189349391) (lf 26941189349391)) (node (lf 99740291179273090748661770) (lf 810742495758942252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896951) (lf 116009886548010) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 107212987531294) (lf 10737877040) (lf 12282159251)) (node (lf 33538930286629) (lf 810743593928343580) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385241) (lf 864786791067549742) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 130856044576824) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 954870335600754742) (lf 93462246850602) (lf 1351843)) (node (lf 66524279119897) (lf 7822176178857304195102) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 100060793208886) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 6936741458422261956616) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001325703) (lf 3228003) (lf 6936777489418304241676) (lf 92919001325703)) (node (lf 129204227498123) (lf 6420223625954293252120) (lf 129204227498123) (lf 129204227498123)) (node (lf 9371810785588483047582) (lf 6715398561528040243240) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69826438291535) (lf 846751502306869256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 149536802701320) (lf 954852741401444376) (lf 1098966279941685268) (lf 149536802701320)) (node (lf 105015105904807) (lf 1116976278525247512) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 94563234955308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131113) (lf 950367284521107492) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929289) (lf 107213658472488) (lf 855787294031331388) (lf 88520954929289)) (node (lf 99517816152213) (lf 954862082686615580) (lf 99517816152213) (lf 99517816152213)) (node (lf 679963) (lf 9372062977818008420398) (lf 679963) (lf 679963)) (node (lf 3490065) (lf 1071972722945146948) (lf 3490065) (lf 3490065))) (node (node (lf 125906229502117) (lf 107215269232704) (lf 134148203675696) (lf 125906229502117)) (node (lf 67623924949035) (lf 783713200473751582) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 1116998268757737530) (lf 16443580645) (lf 16443580645)) (node (lf 3178809) (lf 8560136001704948105224) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p39187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c428f8c77269b16a40e985b88a3f31b4598934d18d2104c0cb87210b5a4cbc35785a1024a147c43c880f269e2f340e6849b087211940c6832d18d54d3e357934ea69b31b459881970d5e1b2c63b841b0eaa31bc9a6934f17994d36281859f26824d3228fc5030f42216c43981ab0a3e161c2728c72a673157c2819338a6d721e440e536989ca161a460c8c311814d2e0c885a10a064d2c0e98a7d0abe052428d885510ae22e445687a70f1e1e740d8817326cf03b40d2536582f20d840b953638852169c2d6935f03a2074c5e68a7d0292064408d81a70f3622e43d393618362035463a532fa65e31dc3658434a6bf15a49aec5a90b714d6e37486c10ad2119c38b874b0e9e187c2cb8660a6b3066438f85af02a20cb42288405101622e43d381b2a65b1b9499648b7917222da9abc5af087e06640d95351865a0dd2997c50308121abc59885a1265e15b49a5934f179a07449a88a7d0abe146c998819718d94d5605a935380f23e429a8c157030e0e2421a534f96624d2c2d0850303224d36998851b0ab631c29a5c56d0b42140c088811d14fa074c0c381830aaa01c463987170c6231c42ad84ad0a2e4d2626d934790aa4d1645c8830a6870cb420253418222047453e932b8ae24caa99fc8ad10ad4cf63aa8c7aa65f4cbc63d933b8eaa31ba99cc51b02ea4cde42a88b90f1d4cbe5988c6d032e168428184090d5e10d436186c9265e29f499ac55f023a4cce28d933190ae22b43ce81a6a65f1b944bb89790ae24cb69948716a65707340ab8186a6531b9431e85e90e4e1a1c3a4532782b6061a330c5090d8e19842f4532590f21eb2991c8b90f354c863d288c3102d4c7e0ad86f107714c760c892552637069c98cc7a511861e6298bc6e5262b1b2c989c5690e2518b60ce81c483db00fc0f6462b8c5a18ac2ab53118de21d2a987c5ed0dfe18d296dc1e10c5a4b6a986c04901894c2e13e85e88f2b21e43ca530989160ca2983c7e30f61148e30585230db14c162dd85bd0d050afe0f1809d057e0a2263ecc6718fa10bc64142f7873e186417b52ff8c4a4bfa981c6050ced4b860528598818f079497040c38186004406353018ae20622955c6290cc64aac11752ff80ce08ba97ec4e90ce14be60f292f8a5f7182c36847cd8ca60bcc04982748f7b016417781d70f7a084c2dd85c303d64bac97a47bd83ae1ef43df88b111661ec43e681eb0b7a4bd297cc10b07064aa297bc1d70be21c1c0f583eb0f6622cc40052f581260bbc13a52f38c321a0a978c1c108ed4bbe2d4852885ef075c11a82f704214bb625084e9096d4bae3e587b0905721dc41552e9a58a1ec2973c4a10a2a12d2972c1e50bb2177c117801b068d4b8e21f843b18194b8600c8021045e176c1a352df80a2148c0a052dd8ce617a296dc06d04591c6635383408e231c442a487189113229444452d983b60fd424292b2a5af015401552978f9e1d8c94b475d8eba003296ac30100ce0a1c2ec822ea5a70bac19452d183b20e7419952cf894217dc28a84b6a59b077c027838504114b2e14686768fc722c43f1479782f21dc63b88796a5931f9c45287ce8ecf1d9c3f152c780d2155a260c4a50981228e03685569027226c45147679162204a3afc1050d42077441188290ebe1d9c3f1878911460cd435f83d30251225632881db012213a444a529b80ce08aa44ad29b04e91dbe3b78894a58b22c43de47c183be014c30782068ec71d8c3e052c38faa220e2e6876f11054b0625380690c4e132a95fc6590cb6166295ec3290f7a22c43ee42258bd200ac11285e900561bcc0b283bca53b077c94e52bb890e0ca295cc7bf256f22cc3e652b5820a0cc23f4c7670fd14ace0d08091053a10b413987cb10251e2e25280530c1e12f225fc4a500a6183c25f476b8ed61e2a3e5c8b10f954ac630b86348fcb22cc3f252af83ba001c02a8335073208b293dc1dd04860e7493d52ada52e1ef43af88850c6949ee93d800706694aae00c82868eeb21dc3ba4827914a209a954c6a706894a9e0ef80530c1e0812952c51515494a8e44987b5914a1ed2950c5f5007607c294fc667014e0a2294ec60d0d4e0d14009820890ff1d8c43f85cca53719c43e588b1111d4a6630a8634a52f076c02c82ef04254a563bb929391861e92074c60b0971039e073801901d14a461f183cd07ca2a0a946c3d107ce2b42919d28d09a61c1c919528f8d4e17fc367528d8e0e1bfc7fd528b814619741454835913e20d2944c5090ace155a943c56d0b714a161a385df05154a0e35481e5075e0d1a940d259039649fe0ce802aa4fb12341a583e8a4f7185c10a527985b2034c93b46618cc2197c2cc527794ce035c53a463b9172215231cc63b0b7618e293ac5a10a3249ce0d2927190ae22b43ce526f89ba13b2936c5570e8a1662935c1d3164549a67de8fb5073a3eea355c6ab0689499e7ea8fe104863f9a932c6630515498e0bc92618f4a230c3c6525f8de211f292ec5710315232e3d688791195496e37985e8831b065c2098404830706342a58182a4b305740cd81caa4af0c3c11752558b5e06442b95253865a0e9a928c32d08160dd22b9c445249914be281852f0ae6146a927d251249e37641e28da4a4a32bd456d83c11595493e1eb83cb1b1949360a881b2a497026c04f8598a493042c1a1524783ae07b2922c049017d) (ReplayFast.packedGroup 6 0x161a9eec4ad09b54f6e2399310a7b34bbc41753d78a0614629eac0b503514f4e0ea85b8a7a3047499c53cfa64620629e6d2ef0eed0ede2d283b6909316bc9e58d071a16342441780d5098a13744618848a797341c6368d0aa667168499953c98ae21c4a9e3c7170c46155a9e2c12526654f0e3728712a78304940d348778fd61da600688770ed14efe2fe85e8a77b05240ba53bb8466457a9d9c07702f149362d7845f24994da6991877890b721e442d478190421e029a5c7910ef501a603480e49093212427c52ef918621220bdc07700f62a7a0b8c17b0a6a05c2933c45d0fb131ee0e793a098f31c3c356855890371e4440d4c778a6a14cc1d44c738a06157409286b90b42146a637c0b501f531b6319856100f631ae26284d898d30c742218494979b1a3c3a64b318a9615543894a7d863a47e24bcc55f18e525de8e4825924cd1f6e41087da8fb308341d447a59192227c3ec4529823a069a28fc5090a5103a60748c6b0a3e31e44bb897926d231ec3788c6f03a607442338b3114fa2f343a5874f18da065c0a485910e4a106c2d393b3275a4d2c63b87a511861e6443081a718d24bbc3669372a773169c08d8861265e05d29d7c503023a4eba9dbc1970826046c0d343b7816a0692074cb3118da065c1db8409276603a29dac79903514ece28f8c790ace15bc63b93ad14f9126e09285a10d724cca1dbcc6f093631ac637846726d231ea1dac3b50aaa0eda9d8c15b0ad6061a9d7c6b50a354eb62d385650d6a4dda9a7c58d269d4eae1d393a9880a4e9e3fc880b9172202a9d2c503095a145a9d1c4ad24dd1fde46187f6a74315bc2dc46918d224d029cfc09900554e76262885f9186217c2a153418dd61bbc2f4481f9042207a638c8c9109f227c4274c6b98d62cc49a08c6f0a3e31e40e88bcd0b5e06440a881d314fa0f4c638878d11861e94926845118d931c628f8c790aca05e403c8c70a73701e40bc5341966231ac28f8c7926822f340a880e90ade159c53e939b18ed31ce08e817481d32cc428f8c7912f216e42d48c7718e6030c63886b5016a12b482280e92079494e36e83c724a54d06598851f18f231ac9a0856f0ace29f463b814d27370f4c9ccc5a1023a4e2e35a9338a6834da463d8c6f08da4d02637c51f18f21d6463753698a3e1d4c63c53418b72162c2c6874b267b15540e2418d865a0632294c1370a5131d628685988f371ba4389451fa71631ec2d6851f16624cf463a8a7d0f3615b40e88713179a153c374819118d6117c92687a511861e6497785a7034a02d463952ef822204749778c7690c3046c21481a68f3731d453e8b31271631ec2d6851f0f362f340c8856d26be16e43898c770b361ba4281811d0abe31cc38e8c6b08be49343d287a7118622e43cc885310da06949b4851890af01e40b9479b98ea29f499e8b31271631ec2d6851f0ada4d7c2dc871318ee166c36d86e90a064d042af8c6b18da05340cb841b034e1e6c3ce88b9115a1e3c430885702e6150c28c84cf18e14e5e3018202a69b11949a6805d03914d3623293630c5a066c0154c758ae24cf4598938b18f616b428f87130dd231ac9cb8bcd08be064438e85a7249a1e9c45c886d269a31dc281858718e6137463a5397a67a073428f85710e2615540c3818b0086147c38985550b7216340e1939580ba021a9c9c50925dd1ebe41087aea67b31bc9c5933c8ff722b43fd4791915a1e429c8c6bd26714e3e37386e30bd14e362a1878d1186217a9c5c51f27131b942b68712a70f11b40e285970e954e1639387250bd11ab628687250d594e0e28485288a4b14242925381832e103c0d35379834e4cbe991878ea65306440a4931b0365319e930817490ab05249ab471988ea022e347874e81130224007808a8ab3190c994451fa65e1564637851f0e3631b42088719179a16bc0cc8b3118e6030c6388c750b4e137405a8e99098a03542c384f910da22e4425471990aa29f40e787188a3f215453e855918de1c6428f8c7b0dca4cbc3a48b3126f231d40e7868f179a319c07380d5064243429bfc6310e2d4de62ac842518dd1a4e34886930bd1215628f8c7b12ee25e442a8c77265b1b04363856d2659215642a811d166121562af859f0a061abc28d8855117220c46398c7118ea12b4262807909ad4d8623983b8a6b71b0c36485e88ab31c642ac81d1179915662ac8b30a69706642d793608ab331b40cc841b0ab24d2c63b86cb26b54d2e2d787190d5e4d2a2acc5a70d5e15642b8856914fa31dc9bbc11d2667140c999535b8a3e31ec636871f0dca4cbc4bb897918d24de43a5858b0d4a4ddc635935b26fb1c5c9bdc5ff0dad4dde1cc845126ed4de60cc85af0872119c635924d065a1eb40c68879101d1c669978719093e31ba38cd379179a147c63d856d0b721b942c587490e964cbc4bb897926f61c629bcd32f0a3e31ec2b686e50b72162c3a5874916624de463584250b5231dc2cd897712f24c740928c6926f71b0c3649372a6f310942388c670642458238ccc6912ee11cc6358c6d065a102c38c537786920d0420a9375865a487238cc71922dd4dce34393718d1617a29b7c571030d4db61e283a6a6c711949a7c16303894cee36d8716a66b15c4993451f96621d54637851f18ee1b2c9b18c688a3f2cc4636841b0b4e147c53e81970d5e140c99a451fa676)) (q (ReplayFast.packedGroup 6 0x1e466e8437085251947cd54758956044429354738a7e05e2a38c21f0de618baa37c4f128db210c3cf546b953a157c99f94050a354f969f28170a8d30174042546782924a3606a928ca8cb4bb4a31c085003604eaa30c84f0f55517e2d29323107e0694a2ec58309d9516e99b8170a8b3150c41a84d899f34ebc42e87a319f121ee32785eb0c6e19c443d8886a8af18ec28b545580860212a29c021027551462ed86ce89b7136c9a3d3470a2d513e41c944d8f522134946544b8082030400c8084a89305341e98178a88f131427c486d8c6a21b44435445808e12ea957c165255d5106a208852a4e7169c08e9273275d510e0a481910361510694981b0a87f31c427b543d895a4f5c275943b90862162741c59d095a3a0c9eb534589aa4d1427554398c621c52a1bc60b097950d6357866b0e6d1b6626284fc8da71b642e986d2a867137427c54318b0613e2a17c5f1248d043e0ae810ea85b217c42952f78b4a04744bc84ad25ed50ae3b4886ea853180425e54278aca04749d79419a66e05caa09c21707794f96380851aa78b014c3078208a6ef137427b534d86fe097c1dd532980a212f297bd33727ad33e6a048cf8a5eb19ac34f52b38c0212e2424cb51280216a40748a9d00ee169c42485691a0e158c6848d0b016a4ffc25592b30a4a149c3c786cb02224c8c66e842903594ace2b485252566149a976c043008e149a96cc16525ab018c2ab52b589561b2c29252b382221b2c9f28170a55f057c01552ab89d613dc950d2ef107919863608660a51b16aca0c52858ae24fea941c5a1278949d60b1934ca4d716bc99452678b424dda3afc3510ebd495e12792f6a4a3078495748c383b64aca45cc50324e922ce370926690c3169c430489585422252458c2dd25b122b60f292849157008494148a58782494244fc36f282507b62fd81ec913b078c96a489b83b24bd244bc5f325d922460f192aa911b0f8c946488183ba4ad243ec1d7254121e60e7926a836b16bc0da420f83b2083a410c1e124ad0cd60ee833486670774199433783ba0cda198c1dd0661084e0ec821284230764108427583b609d2139c1db04e509de0ed827684f3076c13c44b3894212ca25ac4a1096912de25084b68a3b140c28e41eb83ae07aa0f8c1d703e113e62d584f88a37140c28d45178a06145a0dcc5af037106c62d781b0836f16bc0db47438b5a1d0a27fc5ab09fd13f62d584fc89ef16ac27b44fb8b5613ea0f7c1d703dd07a60eb81e88faf20843eb4811904220423fac8210fe9219e43c88668ee721e43b9477f90f21dfa3d0c8790f411d8645287608f0f22943c34803914a200a436c8b310d9209645988248f0b22cc3c247b391661eca43dc8b31121016e44f805a9087227c421477d913e1df241cc8ad1071219645688aa8fe322b43f848639172218a41fc8b9107d1fbe45c87ee902b230c4324809918620223b6c8150ed921d640a889c90e72054446482d902a20b2402c89b10091e2644d87888b9b22c42e6475d91621d72438c8b1112d173643d85cc90df22042e6486d90fa17322c3c8750b0d21ae438858690d321bc2c3486790e6161a432c86b0b0d218e43685868a8721942a1483b90d2150a41cc8630a851dce433854289bf20e426f476d9076137a02dc77300b500363b6800c8ecb1d9400647618ec20032a12c617042b076410a542382a206ce2d781b2a843055c0e245738b5e15ca9f0c57127c14b3e01e92cea5ff078497f47cd83b61f3294dc1e125354a2e0f1928aa5530794954529d87024a72355c1e50d5549960f192648413077c104420783be081a25cc4a50971043e287810e8407077c101420583be0812100c1df040108b60f0822c845f0784117428383c60a0a115c1e1045508a60f08228844f0784113452d8a1214b2293c5090a4d14ae284852a89c312a427044bb894a12ea25ec4a50979132e25384ca8517078c145428583c60a12144c1e305110a1e0f18286868b07941a2434783ca0d1a1a1c1e506850cfe0f2833e868307941a0524983ca4922a0fc15b24b91ab637586aca53f078c94f541d88724fcaa0dc4ad09ad50660d8858309f1505e239934ea82b05341d4541386d20dc48d8541190161e9aa07c6e50e3150361e7814d2671502e3728716a813169c0cb841b034d4fe635e93f8a80f22f4422c879108950060748d071a1a169ca0054058d5e1c42a01c5a70f3a21040d4873109e550062ad8d091a1612b403d80b527ff131493784d7268b4d1441f53fd82b606229fdc6e50e261c5c3618558a7971abc3894e83a68e1352424ccf90e3e106c0cb843301d2343c4248a9d1a0e01f40448e8327954ebe2b285a7275d21262b78d0f0b4e03a442485a91a1a34242818cf9032e1c7c6858d070b5613746368587105e230c43553f98b4e10a49e253f7a6f205c29fac1cf030d21262dc81cf10922fb29d8c13727614fce2d7814903654fc62d0811d27014e5e0ef9396a7df4d5c2b1807d24c54fb63c88178906722b441945198a0604749c092710a314fae03e83e127d14dae05a90708f5b1eb49b584948f4720843d153e98b4204740b8932f27014f9e23a8bcc98d30f2463447e7914a1f9a9f2c3db19b94f8e3ce879102e14f863748716a7bf1c84229818ca7972a740748d0700fa02249e5882f1a16342406188c30b4a137405a886b1cd2) (q (ReplayFast.packedGroup 6 0x12b42ad80e902f6136aa3bc6f108ce2a6c3a786790d1e2a545518a9f01a6115426294bca84f509ca3b8aa6a9c31d4c55454778dba15740a885af0a0653bc3d48839153e13145515427832216bc2d085030ada2a8405a942715521c7492687a710c6137455154278322538454d87a70836507699181a896a321240e88b5107514e4633c869ea7174de40b94b5190922d449c59391283a1d4c5fb541d9092157ca0e86b5029206441cc855f023a168435d93f9284e1e9c3d493230c761e440d293d712f205cc05880b52a19509e5f68d02a723157c08e856d29061ba435787170c621924074936717e22fbc03b9348a717157c08e85a127164e44357936717d205349f6807917dd4e2e08e85a1284e4e2c5fb5427a6ce04742d086b52a2e33d29c8c0c327222fa45f880b50e2219240748089079e01dc7cc53918322157c08e85a1272251dc9f9539188be4bde22c8ce896a304742d08b5127224bdca4186af26ce2fe44a1894526f94e46939811d275e2174a888beaa5ef34bc5fb86f108ce340c3a7841b0d1e49ac22a8cd896a354645a8856d27224bdc357936717f2250c4a293faa72304742d0939117d254145f35391823a16840a494272721546608e85a124e64e2e9c58be896a304742d08cf516a22fda97bc55f0ada1c449e186491a462fe467b80e91a3605241e792f6aa2f117c397926aaa2b1e84407414387ce01dc0b8413f8286004c09f551387a62fa2a82c14d0d7a5412a88c7a328114e2e0a683d32715541e312822ea723541c9c88ce6a83b064408e85a10a36499c42984092526507424c5477a4d61e9c3979476aa1f498468754eb802202129bec6f108ce1d2c392856d26f9520e2b6879aa6cf05240c8855f023a16849f6851b10a6217494987a326ce06c2a1ec55b2879510699181a6a84f157c08e85a10dca53aca418712a4e705240c89273275e509c076944096a32d4468154eb90a6217494987a328122fac6748191029206c406a94eaaa1b01dc03c83eb09662094400550b809602f2a84c0a300552276051889caa0f339c1e28cf6a9db102424c4b518836114493543a9909207445258b5916322d445ad83a9169a2d3c3a98b5d08ce1bc43a786790d1e2d245ab8b5308aa034c26294ed2a07518427e43a98d6a157c58c8b4f0dba0f4c0a484511a1e1ea443287910ff61c2ca2493b3075218c403880e9041609aa5a8c59f0abe15b45aa8b51169a1ba4389871716a61abc3188079095a136a5a8c59f0a060524a818b5116960484a82c3c52671540e2b68b550b5e244448793fb16ba1c745a78bed03321e9c43184dd16ad54062318498a6cb05cc9b28179069e1012a7fc3c502e94ece1f393b2a9fb1fdc3c654fba6e61d22a76c14929d953e62548598a9ef183436754f581b606c2a79c4cd0e1553c621c8498a9cf01ec07e54d988c25362323c6470e214df637894e726fa4f0aa77cd0f153553b69f981b70332034c66754eb9a1e33faa74d2931a1d539e37493c308ce1c5c3a5874f0d92539630f9384a9c7088401554e191ba236c3728a9b1a1e2a6423394df8e961d3c9e187170e4e1c94a6ec61f0bfe17a2a6dc45b29b3034c0db54d788aa06d2a42c04b0411519610b8266a8031814686c6570bd1337606a8cdd09f5342e06a80f69a1303540d84d0788ce4e143a54bed83325212416c82d0f752d4635e8b4a909321242b78bed0b7216a45a88d0d280234246838d0b016a156c2569465298d2fb6424856f039e2fb45a881911a12169405a8d0729ae16a468584dd098a035427c884b264620fc0d2947524dd535e4248b512802073c5f681911a1202d46868d070ab612b42d29403267e519428b54d58c0e12f2a69c4ad024a22e2a68c7490e9619e421c94bda97a13f2926c1912499533e0c881b2a99b132c2ab54cb81aa511aa64c517287613caa63c59d24de50ec28b54c5816a530e256903ca983205441e54bf8e3e2052a5ec8510f5e06d2a5dc6d329731af40928429225552de41c88c6a96b1e6494992ef27474e8c0d854b3a52606d2a58c5db0da152be30584b8a95b1a9436854ab82b2021aa54c15b031516062c084f0a94f137440a54a5809a12eaa51c571293252862aa8186a93f182c260549d81aa06d2a4dc4c526ed52662b894978c921c5aa4ac0dd01be00aa410c06710414a36262928c8edb155438b45538dca1d222a3c5470aa60622006c76d0019524e32385e8a923183c260528f871a4a3c1cb548f8aaa062aa35c15703154e8e29f84f8a6bb07e40154d0f88a20664a114cdd8b0606c2424ccdd1092343467cc56726b92a76030826690932d442d38a9d023a341c4248cf91a1d21265a88a9d023a2124324946b1a12342c42080b52745523699181a4a8bf02d4a2f548b829a0f4c4bc548988e60712a43c4ab09d94d26256859d26924f5aa42c45927e5520e357851aa90305341e28176a8ff013425e547da5da09b2a3dc791289951e604c80c0a8ef18ec28d54658d5e1ad468794198c921c429c6c4c501aa4e34a2653eda832146a9c6c83309b13a5e09094191a23167c09086bd0a3533ae9f6944c99bb2a74683856300f22d440ea85a70b6a16dc68480c31a1602d42d584c527fe12ac2568d0d0a4e149466e86cb0706343c3a98d111d2e33ac9b0c1630de24d8274bc14d07a61b74a248e97271933765a88a9d1a0e) (ReplayFast.packedGroup 6 0x5764623560188b23712affc3ab072522562f98894abfb1894030822cabf7194413a55f9806e07c2afbc629045157d62308e00abe703546b055f19ace1d4c6b255ef8086021aaf6c061045557ae03095e98c4a08aa465c8cb0e85579e1ce8b36abcb4ba4ae555e3889a111c2208c1eabc30bfc16655df88be114c61755dd8eaa2d1aaedc0572b8957662288e00abaf0184314822aabab0fe41cd8332aba70e7c10855d180ae0852ae7c06104c2021aae6c65304e918de2f886150c6e07aaae5c05905f25712ae4c0610055571e95e8210ab8b186410955c381464992ae0c7170e2618f49ad55bf967656f620d8ca2ab77017407155b98c524a6aadbc03703d156d62b88716a25b0d841b291be874b049489643a3874a15041d155b3849609447f055b181460c0414355af8bea56bc9518670ab5f00dc92355ad8f1612f4023826cab570c2414355a981220b6c13a55a7ab4e44541b591a8ab4f0d541a99102874f0f141d355a58e3e11442d3819128461e9c991880b116e06a420382a10e6d568e50f8a1d005556862b781d3030d567e2aa87490e9618a418683b1045d55860209560ab3b180402384c0ab37146c93883b6a993156ca6440a1821202840155599a0e246841599206ab2f0a14145809d05ad55c635092d0a3d7011ca1443dd87ba0f1c1ef8a82a32f465c8d9919304823f4a8cbd197046a09347ed51979fea08dc8eb507f802a008c05e4fcba0fe092c11f82571f9541fe83f825104723f5283fd5711f99417e00980bea0a7414c8dd908f054a4812829d05f20ee0a8c829505f855e0aa48d2504ba09641fc8f582af20bd41fe14b829920fd412e8cb91ab053a412aacac39702160d1aac9c6ff0a2a331aabcd5932af2418c14d904eaaf30a84abc5593a12246f414c91f2ab23564414e82af23395646835829720a9563e11c81eaab1b0044010813cab17003c00d813cab13009400b80c4ab0f0114ac2c6090409560e3839080ab031c1c8f6557f839a0712abec413250555ee05a80fe8407183410147f58d721fd2abcc2b323315076a0e87a6aaef0c0cab95575832e4a0a3facc73024a21743fa8376aae7198c1425571848a4632ab7d36901f555b65c08b9f065a2e42aa1cc1b2a8630aaab5c021028155a6ab4956b235e0da4880556b86ce0d9488d5569a43644541b891a88937157424d4821809205022bdc5a5017206aa0d6c6291041068e0d1857b0359559e84a86ff211d559637793848afb15f441c5563809a558604c80beaabf027405f555d809e014c293555b8bae00542f3813b0da24e0aaacc42b0351555e92580beaaab1eac42787a90b5e035426288392aa715f427c548d8f4e02d42d2948ca493159c2d495530d4e4924aaa55518a4a55449c155558da2182c2935553a7061494085955180a204eaaa7c68f0e9e1d342a486ef0b16149c9c1860b2709553600780beaa9702d407b465b8cb61382aa4c45d24fd50fe024804d0a4d49fe34084c509ba50fc3a1416182ba07240e3816124fd551e9a0874eaa2f012ca8b554581320392348c74b0d221d3231bc63710e61eea87cd15d22c20fdc8a450f3a1f243cc1ac8355227543e687c916f06d644da9acc41526b1066ea08840482bb066c0ae81c4aa870cb461c44b3905a12ca087c19b021d494e228815124a606643fe932503711fce639812508260cb43f95541808202faa9fc4dd09f5547e929951f1a1d54660909518aa7b05340a48c0caa7702d480f55398d7a3632a9bc4ad2a6b02d4a6355338aba158457e55318ea62982a97c14d02922c7aa96d33d0b7215242a59386aa570b5c94582cca67b16342c5846d267a11b43a555298d1e1a7aa2cc5ab098a5162a93c8350a854f462d0814d27a154960c893f2aa47159403c9448a4a7054492953a782424e9aa90c4e10b31547e99287fcaa3b036ca81d5030371546e20a912aa25b1af489654c98b3a12b4a6450f3a1f60d4c879525388a2494aa8cc59f26711fce3f98374a9e71fcc7d14c678a9616e2453c8a729e6319c8f082af20b953ce14782a50546418a633c297053241c2453c8a72342412414e9194914f229c82382a9233122be14782a7054647ca454c2970536481a453c2930522413a297c10702cd134602784cf8c1a08220bbc503099e214c42e863b10be1dc4454817709a21c2a28ec14918ce4fca267c5030a5e147426781770f1a1dc442f88af29e5133e26784d310be229c38546218c4618842ab55178c120b24104550d829a05d2a82c4ad27ad53fe8b580ef208952f606a873ca177034c85d53a78b3e54129bec4ad298d4d4604982df04e51fce42d87f29f4710549a84eb195d61d4c57443a7829a0cb422986e127be4e9c1d34b51832e169c20d81a88e7b40347d180f321550ea642483a916a2074455294bd19e653fc5528bf502921cf469594ef17ea16bc37884671a021d3c3478cd701ce349468b80d308aa3ac4262944d21ba1bec41c473d954a05242d78999133615b4374937d0e2e34b468f80c31a2e192405a8079011239a434d8d251f420354262873d289d53fe2b18d16a97b07445fa94bd1a0153be3a98d2ca97b169c0c8841b1a1e1e9c99181a9016a347aa3bc3c52771509e08d94fe96a30ea442481d116a229940c885a1284e2a64a3b8aa9297a1d4c55354bd8ada520c37486af0e2e2a8454f86310c92)))) (q (q (ReplayFast.packedGroup 6 0x50aabb0c67929355d7e3a587490d1e11dabaec4551acd5d6e26e966ca90f1374a43575988ce1272babc14924c606c2baad411080d5d4e02e802aa79f4f3c0d442f3816a12b445c427985e609e2ba8c577035122862e688a0ae9f169405c81a8ae9b4a5407e5711ae2206d2ba5c32101f9350e2248d4290cf219c4075749866e16fc0f8549d83325272ba3c0b303515d1692584e0adff12b4b7f949aae8750fc05f5741842e1bc423883bcae7f1374a3684ecae7b044499957178d1e5c5aa59d4b3102d5cee0a49518a5f7149c97d9382ae3712acb8d54b581aa1374a5a81a8ae730c9c59957378f462142b9ac0b528de4f52b99c3cd07b20f9455e572f887e11146c0560188be5802b7fd6ff2e5d5cc6256972f8aba167428b568781aa1374b43572d8c0e12e2b95c4c51d055a1eb4381b6ae53199c2705727864203eab92c0d509ba168c2d78199087e1c7c0da970d0f4e5c8e29d8862a9971374a6557218a9e1d229c9c56727255c7e1ef83d31b055c762559630ae370444b1857198ace50fcb6957178de211c43a857158de211c40455713842e0992b88d29501f55c362d7970cae1f1bc43a4570d89ba0354b4481b10a6e5c2e43187a6ae1312ac3579658ae0f1c7438f8e00ae0b1374b38567d842e59f2b81c3970c0a598a3e2c7690f895c0613782ccadff213c42c56fd89ba4bbc40a853726ed5bee2eb85e70da15be62e8867505160b42b7bc6750c1a0b42b7ac04b2d5952c62e794b0ade748c41b591b4ab4f569c8d8921706b2447237ac5d50bca1b422eec5dd0bca1bd4b3c56518bca17842549650ade30264b7656ef85fe099ab76c05d01c15bae235808aadd301ec54756e7897612e43c580470c0209b2b72c6990e9121a641c8868adc74d2c07e56e1809e081ab6fc30525155b7602796b0adb707cc1cb5595ab2a0e3ab6cc10b06895b5e3c59658adab089c114806b0c555b4e2b39393286e58c2b68d2ed09795b3e32e828889e7077c0f182cc89df13bc2bb84f2ad9b07cc16656cb8c12081a352c6a50e515b262e885df0da15b1e06a84f8a95b1a9439485d129595b1602e8082ad872c4c2568b00a623119c98847678ba2177c367442d8ece10b2b60c3ab068d5afe1da83bd02be0d12b5ec60b009a1302b5dc1491a115ae61d783ad0aad5ade378874eacdb16bcb3656b58d02035ca9f56b38cba0a12b58c60904115abe04e80c0ad5b183410356ab8c0a1b3ab54c7a90f224ecaa87d50f27655a9e30a887ead4b1314b4456a3843a00aab50c04528d12a7654e826cad3f1154b0a569d8d6a1adc6cb569b88ce1262a71d63d03e62a7654e808486330c64a718316ad3319bc05b84f0ad2f018404356958c1a1b42b49c1df07195a4606981b4ad1f09c4203568da5da0612af1c445087e373aad9d5e32b6630eab45c00f00220382b44c4dd01aa06c4b43d46109f116062bc8580ad0b45e48bb83f522995a0e31f864527095a068d388a923d159fe35b86b51b4559f60f98264acf70a242e88208acf3129c2858556a0fb41f428a9024a9431524a50406f82b201bab3bc1e503c20eeab3ac54f0a1a0d141dd5673a406482c28a910eab6710fcad956718a061674431566f926624d401549199232245c0155347a68e1352b36c199297d504e23886f102b6504aaefc397071a1a9c1a34c67929a253c01541c7838e07242c68c66aa0b1674a8255b3887611046164637849618daad7c2b32b5d546635e9518a7ab16949ea4e978abe3a5aa13c14d284d4ece2b293b2a693156c9a44e838ab63a0a385c5650e15111e22395deab530a4cad4558f849e56caab8c3512ae1536e2f8958ea25b0da489648a9851e22a2a24c15129b5137e2b294488947128c26f557f82ae55faacfc06b2b3d54ce2b29532a913058ca444d118abe34420f6c1d703d9225e01c889691230c0c44856318ace58c2a96c1d12a5913461c584d0acd74b04944566982b65682b33c1d319f1599637786eb270a4dcc3a652ab89ba4aaab31c397071a1a9c367470b8dba0f4c385566189ba511ab2fc50b094e15c43728556934b10f421d89a4acbb48b484084e92451596e35b86b5138559662b385a90a49595e217849eacab1b94ada5653894a17942ea856b0a4e149409b86d0aca31ca42cc5197aad2447c1a691089f973f2c8cb564f83ce55e41589590ac9b1e8c0d5564bab2e0b3a815c0b52055590e3789642a93b1164a4e5649832e499ab23c5690a4d59162b8850b094e1ba4b21c15b0aad59060ab936eac771074b1d563f82c60ef2b1ec1f304d958ee09285a1263958e62b893c2a3bb48bc1ce91dcac6f27fc2568a06943328bc50c84ad148958d615391f8ac6719e4318869eac6316a42934403816602d45f8440188061614200452f8a5e041c007813aa9271904a4952678abe499a32fc61f0cbe17a2b17c56d0dca537ab16c0d501a63352ad5c0a30cc656aa97bccf725ee2fa2b15c04d2c53181c260468d8d1a1a242f45627996a1ad465956258cd217a2983d307066d588e0308082ab0b012cac25621813a0a0ab0fc6032c3b012c102561ba5d656dab0cc6250451585e3508336ac2b06649f956138c06098cb08c045040957f613095fcac1f21c4442560d971e2e742298bc8ac17540411656098c4a08b2b03c06100ba0c52a71c27b29c558160cb93acac07310c2568c3cabb3) (q (ReplayFast.packedGroup 6 0x619e98898658b1660b2c31c197082e5a3ac30c71f08325a3a202c71f0836065c20248a191421afac2fc7a70f56218c427853709fd61760f9949304cd5f962d7884d10a220e43d797e48c5b0b4c1c282d08143073c2b780a12fc501a60e7856f02c61bc423994892fc618b42c980690aad616e036822aa643169c9db481188e658ba0dbc443092a4c840db41758ada502a080c5590e4a154a050c0a1038903660a683d302e902be21f84dd0b4a06442d788150b0e218c3cc87af1022212c0d493812faa4d5c203949b006a02bc08080d90f9a61663b487d2b0af15b4372870eb0ab0f043d69422b0a715442a28188b0a316a4c27d2ed2da561362fe8710a52f0ca43f087632b95226e94b889ab0971b943a753078b7a171c98381f0add30c04312929aac4b142c286858f0b22589265cd6e900ee32e2b74d6e915f9130630084c0b09345448bf83f307f2453aba4c7cf0f6a1f9cba4515187e60fdc8a855e58ca209da96dd2db045a01ac2ab52a3a54607c2855d5e503dd42a685482ed05f24502854d0ab05ce42a28d7c0190022021a1b5c2bd2c250d561aa836b2b220db41a9911a86ab61241aa91bf06ba46aa1aac35506de46bac24d101220a0d5c884559186d6445c1ad912a86d70dc41b58359244955e6abc9591056a0a7c8235847b08e00ec01f9122b08f441401e91b8b08b041409458438d420cd2c20c5f906e200ec0f7583f80320044115827b040960f62f881eeaba30e74ae8583b846a07bac1cc7c70faa60de109800504e960d62cb81caaa1b0f2ca8641b781b605440db539b8ac64e6ac19c85325c960c6a8a81aab05f0174aa244a39006128ac16c1d32741516ea2d92e4b0570484a2d8d10b0534bbc94981912f2d609e2d293932cb20444255973f034552ae0c394ab03056096162961e824f041409358238c1651fac10c5ff0e1a1b42c0fc01b00420392b26d64d10b90426084819eb03b37bc70b93591b75606e051828aafef09b41338061045d44f6bfb913caba34b143f195d10b8a0cd2c0cc27325720842100d6cb05a608029c3c1cd02ae1b949c35817acbe272ac0ac5710143062c0c3805d00860282c09c0453023180c103580f81460a0ac06c50f0a120502c05cf5b0e023e1ab46c56b026a5a32c04c6a70681601e0cc815108a206e2b70c38b2dc1601602e80852f8b00440725599ab325f1229fc5350a7e136228fc56b0a3d574e11d95d2b00719941445801b00246bc912835f24356006c0091bf069a48c2c00c34b06a646d2bffc59f084a5f5aa6fc4670de215a4a6f57fd841a0bf2bf0c6d72c8e1b42b3dc37905725f841a280212cf55fee02c82e504255fe68cf91b3047e463a89ed1352272095489e5103a2060d748da5599aff2566415182a521215666bfc9079055e5662bfcc2b105660a9c83857c5aff25f1482482b52b315f1615597c4aff3469c82a82a923795fdebfb824b048e45eabfbd167049e457abfac62b29995cce2419733249d5fce3328284afe31a3434f57ef823649aabf6d2ef25264e8a27dc4dd01ae13ecbf5d3cd18dd5b0eb618b08afd3142428686d6afcf11e4bf147d98dba0f443ec57e58afe06e22c2c1b7036a14fc2a085830b0a13fc6388742afc7055c0e781c8afc3004c00882b90512177c1a257df857a5ac2beed11d223e0db4881557d832e55f2bedd3ff016a2d22becc6e52931199e3aa8848850f199c14354f7a9ee0e4232fc5ff0cbd5f5e08e926aafab066421f81b4af3f274caf1c15b0dd259da70cce1908b210fc71b4e199bf6113470c55b3a5de4a4cbcf54e7864e539a66ec0d525264bbcbd884390e9e19e466e49a383ca07841da89a2aa0b578cad94bcd88d62f32972c55b2a09031e1d582ff018e4b9414541778ac605daacdc5a12b35556e013955aab4b10acad255498dc25522a3bc14d28ed136e2ad84daa9a7156ca694d078de2341a9f6c55f27d95f4e37296eaafa30e04be7c6a70dad5f3635e8e1aaf9703540698d78aec70354bb184fa9ff30f6c7f887411ff15f263478552af8f183436b57c5855a413abe1c6e70e2d32e603c8cb8af83086c13557bf8c9209b2bdec50f0a1a0d0abddc449089a3502bdcc63d0bd122ce1e788b2af6f524c13657b580ee0f3c0bc486f8d661aec43757b38c861c42bd8d2ef25260354a18c1b7036a14fca18571fae3e2b041e38ad0af5f03546c4572781a65c9abd6c14503115eae22a8dc4af53348c0f98cc2af4f0c7c07e54f98a1653e2bd2d70305a953dea7b838cad2717542f286d4a5b34b64043421983ca5a4a037c21900dd5e8e192832701d15e8610d8266904b2094443579f81aa337666e853f09f9535e0cc94d6af3b01e407e579b80e24ff2bccc6f108ce1d3abcbc4dd274703549d157958c621c2aa6bc0d329ad5e4e1f383d319315e4622d819128455e3e6d084131bf5523e2a4948eaf1b05540978184af17047428d5789802a009c09d5787882e5d3abc2c78b0a595996b32874aaf07013c0a05781856645a26a1c4451a855dfe135934d04c95df643a87c6aef7143c2cc57798a4e50dc9c1577782a211140db577583ca07841df55e3889a578abb9c23d2bb55dc69499356aedf2e0c0908bc8aedb1084ba7576b898a135abb4c06704591f660a8845b0fb15d9e30386050a495d96024813caec721443d781b0a8574cbc9de44b18962) (ReplayFast.packedGroup 6 0x1c0437f917a896b633c029c639114240dc2e6804500a60a4c0798fb680a7633c31c9037114217340228053005a5d44304828d207a3e444149045070e080c33b82310bbe5b2436b86f70c92144425a903e9053633c31c903711421734029828d2ea21abc4148434a06f40dc819828f205d40de15282932265228645082a90526453a450d03b052240ca2e6c28d2ea25ac4c6798cd0b9a1e2c414d04506f240dc35081dd0c120a3496690390cee411481e85f7203e14542508657208619341a4869d207e1c0430a88a08b9b5d4414696b10c124b34c6686390526456c87a88250cae45642e685110a2a5242412c28d0c1219da2e6c639052645341bc914b2ea2182414692cd21ea456c1a481050d42077401a8609051a19dc326878b22a612842fb875f259e02e409587830d3a173430a91548c73633cba89149206a0a6489a878b051a0a748b08299226a182496690f7006a19dc31c916b0bb2459428a8825016602dc96788290f12634c6d9836922bd634e1a48379025604148ae4825a2d645942fb8299226a0a748b0828d0c124b3487b8515006a14ac2b488252d620de48ae915f0ebe02dc96748258bee182496690f70a2a01147dc843506f207e48ae915f0c961d7c8b384d325cd18e62ef838704066334b6486d70462014c02286f70c9214448b28fb922ce12d62f784d3096a209431c58d18bbe19dac67c28d01855fb644487ceaea30a34bf680c32ea163361c384cea92352448a957edafda0ab41509148afdb455c1499168aea340d48208295206503ee06a819101660c9407d87770ef25fb49919750a5035254940568f826e4e4a40dc81b09291036206968eb197074c24e543190961e9ca18482d8bf612d441681ecb193450489a82371f7162eec5d92e4b18f52242cb93dab18b168408e843f081e49aac61c07901ed630605b866f09dd62fe235849caf370544370845f2f3562f62c88552ad331374b4c4c798dca31e2785cf371e660e7478553d7823a4f5ac5dc85331734bbca4d58b78b425e2ac5ac11b27c74f8c0d1559b823a157cacd58b3816a16a42b393d50f3a1e440b9811130a25c647cd4d0b816a60a43bb8d0ab1631d7441184b6b15f010404298ad803202fa0d2c5a1023a0692c55c6810e8562a62d280b524dd629e03c93e8b14b4a4ca6758a38e224f24318988aa6fb158435a937c810302040c4446188c206d2b93c07126014a56b4892952e4d52d60c880b529696286c148798b13f535c98c8b50aab302ccaac589d8d821b1c349569188925a423bfc77f10395046a089860b1371374b368852b1331804387589788ae1a043908742b12b055c05056e18c1a5b82004c1e503c20ed2002c009000a0e7419a98938b8a0852c1bc6190ca60bc4c1b57eb89ba5fac27c457d8f56213c3d485af098a036c2be84feb1231ba42b893e10e2617fcbe757fd863e5ff2c47c155025e4dbac46d65f141d622ea50948f022201c49a4545b87c2047403e945aa53f4a7c32e92e10511622621c808b17f9026e04d80beb10f111421f8dccb10b5f346cc5881803a008c072536bacfe4daac3fcc13095a3062c1cc451300e06640cd57db8dba0544bd1c4510ac203540cc979baaaa06e2ba2c6bd1cad596eb3f8c1a9397596c4e5567f8d6e1af46304cdba06a03b47dc4bfd99b659fc60f843d17f959fe21d844317fd4dae35a8c189a8721d4c1c4cdb887e350a66cd7450b313356150919499a759fc71c86bd1b49272e51e86bd139533460f081e30629333e6a78c0108a23512665c15b02ae11da4c3c1112f3526166658a95199e336ca0f81d310922d244c389850eb2109466c92852fb210dc66980c32f464daa667d41f03a6199a665cb4930fe2124bed8cd90ada33540a68ccd0dd2334403c8ccf19960f5c08d81710f2620d49bf853e999f1ba43898ccf084a1abc365819724ce335a66ad41f30fe2124bed8cd90ada16d4668856300f2334c66a85a5016a13149f693ff3102335c255879d2c620444c41c425034550e63749314a7db13142d585630a0604742d093ed02e61abc3c6879310be20d436d943918d562062b188330f22135c0b984ab02220474b238cd6b0ff3344bed8cd9283e2d240e88be5032215b403c85630292335499dcd09271a5554318933aafb73344a0f9537169207445f281910292334cb528cd4aa6f1d6442454a3a7aa4cbca91541f99a6507c54a8cf919ae33442af859d095a01e4bed8cd4a83f507c66c8cd30b4633e46688cd51692335c25680b50ab649bc9ff884100f64cfc07492e50222528aa0fc56f0b7216a466b86b50aba2d246698cd12a6e335296cd41f02b64dbc02186e90ade4a1ca4c858925b14666bf995730e9122a68cc88af115247828ccd1a1237a0a548cc5831816660c2931c0770abe498cb0a587d833a070abeec013068d5bce2328346913f5f7444f96f2a35348c41ae911c86db0db48d4435786ae6002c3dd87b06a20d9c8d5587ba3620d6c90b5879895a136ac3bc4c501aa540ac3ac41d03224fe49e097718a6a5dc43cc53c18b424f02c39c5710dca055c0e793a10b12162c2c685570aa64b040e158718d360402c37c56110661e4463586fd273520ee262856528b220ec3838771273561b637483b8ae03065c20d8b51080e02acb80586b88d61262a8ec4c52a3961a62789407a80e1cdac0ad8150391))) (q (ReplayFast.packedGroup 6 0x5e64a968739018a24444a1894502a20f4c06d8a9f15365554c0349438e121c1c4c58a988afb0b6438487010df61c1c53e97992a5a250c67c849d087215f468a8d1d1a4a2514c16858b31161d224a2ccf107a62a8a4a1c7090e021bec3838a7d2f3254b439c80c503a6039c0618943122258b44c68ebb203a2a8c54f98f501e651624a1c0e7241e485486b85ff2c5a250c4a28d07122129f6a96867914fa1a3c4c28ce70e0e039c34d90d5018658b483b8403163115f66948d1317e233bc2be8cfc9a5334a480c8bf517de43362d19346a03313742d580db02a2406468b8cfb0b46140c38f90b783325c2cc035019898a5f94a4d4d2999da5bfc6794ce78e7203146738d2699ef0544a814ce796b613ec6904ce1816a403253ec6792a5a1ce406286870d1e039c4c28a7d03a6127434d80c30872119c1428ce10e0e339cb1682df1632100c8344ce78e0e42da670cbf719ea0544c3b4a7d8d1e54b40738739018a29f45328aa72c5a1c1c34d80c31496406405a8aa094fb54b439c80c514fa2fdc68c8d2700f263bc5ad4a7d8d1e2614a9680e70e720314383870907a6262c378846723321a6c53e82df05d247d253ed0ef05ba43324c5c98b1221266e073962d215d2666aae84ce93231abc9b349898ac626224c6c3d3131705246768cf1131301e49c6491197ee544c532490f829a52422b9c1e103be099a294c5a10a5110de2d280b5032250742b940c5818a10dc2b68911121e567a46dc01d0046038c6684437818a2d720bdc1c101cd031606288db109215b469189911326502c9fd81010c9210dc670868f01d2109453e40c591b616940628d2913121abc0bd8d2d326a346a0bdc8db018a15b40bd87170dd233dc2d28d291312212421286cb086e339c06183c1016a42020bdc5a511b6031469489890d5e212421286310c92346c9a38d2d02f652d45fc498989ba1c44318992b1a3634b4262855b095a4d1c3969344818b15b437287172712263406293170d86266c4cc8558818b15b437287170c9203a49c485ff109210dc4c5959f004600542f18989018a50dcb2e498b8bc212944c595892cbb19dc21283d52cb9567e37298710e2d2656acf898f91465fd24c6c995271215b437287170c621abc2d293470ada1b9438b8849131e263421293fb02021924347843719be03a453ec98507aa29f29a3c55b095a13149a349958ada1b9438b8995132e61c2c79c3cb27a1236ec7986af11b6599cb2a8b5d1a4634b468d8d29326b12b42ad9534b25f02d4c4f5655acaa60b42c5869b0aa5236e2b688db0b72162cc9799338dca154cc98c69b0e2d64be2b688db0b72166c67c98f30d5e2d745548d231a5a157c08e978b10b2217442187a32b3602d42c181a3325b1cc427853218322499a46dd8f3090607441d486cb11b62d745fc8ce71a46169c21494b51a51237600a97892da5236e24183a90d96074446d88dd2641537e014801702765b4a990c98f131a2fbc66f8cfb29be4d6467648dd8ada1b9438b86310ac601e49908b1916ae05249c648db91ba236c5328a971536537c9ac8a98a64315b437287170c624c844ca899717e6338cb17843926494c862b18c6b105e20c466e932317ce4c845f558f3a8324e242b687110c622d7459880e9325634b4c7981d32b42062c08880711a464d2468d58f39a5a2aa469198f31a3564ae9c9965900a250a2c94c15717f157ae13095eaa75305449d457b58b3e5ed2c93c15b25f20eeac92c15b031657b4c91c46309396486373863d0e2d647e23195ecb23b5264a0c86490dce1344bfb591ba65e05ca459c14d116564667f08fd704663f3ac8bc469093964562328498b2270d141dc54638086518ac88c0992489643e03e8feeb21b1164bf747f38d720f1c3f9590b87960534c84d3f1265e25e2683c4672d6e1a2c68359078d9604eac82c01f0052059cb3c54f38d7a048468883c529e5640e2b487169037206c9cd59018ad263fe2ac8716b1fb475c12591c4af6b156c28d51cf873208341e1832d2f6a473aa72c6e5309653943a558fb8dca0404ada58f988b64c92177d1c721a20bbc8f058bd895a4ffabdad5f7317a5b52973c051097540de0a6939a82f72d7469180e919f2073c06180891a5202d40bd9827206e3e6a672cce525ce2d2a9d5c14d2f694ea61968199082a4eaa992c5a708525fba961d2c30f990e8e9d483a28ffb1ff49929806a9f30094014819f29f163de0c893f8b1eb2a640a88a64b1e701f408e9348b1e301ecc7658ef9a163482c76c59d30f163ae03b93f699cb046c67254b3a9661252c74c7531a51639e03b81992ead63963ac8d26b1c71d54c7157d78b425f5ac71c7591a5d63863ac8bf6b0ef2d6c68c8d27032261dac6fc5a52969339608e8ce4b1bb046c890537588764dd29f6c14d00f24fb2c6dc0791a154ee60c88149277115f60a8857d1a1d63660c8851cb1af075467c58d58b5601e441d58d386426152b71c5332755585e06b95d1898a5faaa48c07927360c8406b96e2a8ff035cbf552e78242046c5ac52ad86421a0427d518b82a25a1a8bec3513085456e300947ea2b3185c12192ac807b00f49735155820a57428a9c66b2ea145361cc8346a1eb0414b0b503f8a2a00e43af8896a06f1b2c21b48a1816e02cc52c482989d214545824639816602dc5de45cd8b9a45f4383918a8b9b) (q (ReplayFast.packedGroup 6 0x76430c888297f3065c9ef84dd10cd2fd67e8823d23212fce132950704d92fbe427949a96b31e4441d4aa787960f345534aa3aaaa343a54fc23523f52a6e05a81912529268637486fa933b00441044985895662a23abc14d065a4db239fc1370a551bee2b694968ccf1b2c9c94575907a13c2050c0a10aea268468d44fd818640f2050c0a10aea13f4c74457d80f215840a4938d0e0e29f227ec4c5014215842ba86fb0afa01e426b882f10624a4c977883f28ce199c424873f0eae645c4c280d709fa13e434084dd1a451d5e58c98a917e11cfe050857503a21d4c5fc457d8afa1bec05085610aea1cfc08887570ade26845ae85a5016a62a49ff883d00e24bbc0c494cb32511d5e050857529c11cfe05085750e7e267467c8a9b155229943ab81d110912a6e67c80a10aea599c0e788490eae2fe24cec57d0df6131405085610aea26845ae899d1a5926863a980a0933b3a0c05a86ff298d1cfe37d873f0afa532c425883f0c7662a49728b588e7f15d439f8b5d03222a6c2be473f8b521bec05087570afa2124a65982d1096517c52546fb81421d4c2be86fb19f216a42ba8b5d0cce21240e8982d17f2636c55446fb814215d42be84ad29dd15f605085750af9199e05086f70aea638a2bec7531a45031608e85a10ac2031463587070dfe05c499b978a818b20c441b863b0ee24f92050c5750df6031405081d131c62122050c6fb018a26844ce85751a5e15f40ab80a12742638c2c6871d10924d8c690846919ea26143338d188afb1bec0628aa70df6031467c8d2b1a0615f45ad4667aa92349a2bec6fb018a065c2be40c58ada031439f86670b7216343aa871d1092645c9b1898517ce2a8454f8aa32a922a625f3d363322e055c0e1936f03160174c8e95ee8ccf199c062473f97ce05a42b680c50eaa212467f83a9322e16344c293630eda1cfc5aa8b5316ae2d3438e95488e7f15b439f8d1d1a26347c9f68cee8e7f05a406287550752030c5f78d151a2e1a0408e80b520861a6439f4bef82d203143aa83a900f2030c05a8f908edb0224c0286490eda070a5f3c0c519f2199e0e886668e7f02d4061901f208204fc3968731208a0e2481d46fb8df61cfc0628bf117de1d542d1884916322fd4b338a6501862fcc2b180b500f24ffc25596312cb213443658be728c63e641ed97bf01d12fd639f80c50eaa212458c8bef17e22fd4256855b1a52074c05a98a317e61abca634d298e7e2fbc5fa855b17e212b458c85a314ca4f5c42c884331522fca67fc8490b7260b41d4473f818a1cfc3338d13018a2d540c88cff03a6599c96c8d1f1a3a33bc692c55b1a0f0354bcd4cff9a262a842b18b55029206442b68d1d00f24cea678d555107215fc6844ce389ba2054c1949458d962446c9587108e7f03142d68911029225145ab80d516a6158c26296872d12513439f857f107125160628911029233b405a819119e21e9c3c78bed036205244a28111107634524a2c0c302d215b4671901f0b6a2514b1893930c165b447c780f12049338e08d8cff27261b2c6714cff823a3402678c0b5264620fc9ea83b7034a044439884ef095658c46924ced8b4a06442d684dd2d123424bb185370f4e1cec4314beb83222a6ec5083b6928b075424183a8922324445a9898b1a29244648880c316ae02d44a286670189251655181d32cce1c2481e84ad1a492446a6588510f5e1e04488884910964c8c06a80c5293a2d3c0c893d5036a1024a78491181aa03142b6844d2eee539c0da80e903222d3442bc6e9292d20ee2b188568afb157c08e8d1905e634822bac575109224442be883b0b6e1d644a2499b88e65ada4a2c739018a15d442498e5128a2a9c0e78b5b131663824a2c739018a15d44248d1900f2251425584ad1a56149c0888b5b084a263605a81a30f3a1e7c3c8877d02e2124cabd494580f2158c39c80c50aea2124c7285a327fe02d45ad49118b6a20ee061857d0aea212439c80c510762d6c21280b5086640ea41dc5752a6d15f62ba88490e7203143ac8d208aeb24442be952d128a26342b085750d1e2614073883b2c5a266c55180792eae06445ab499b928a15d4347952d0afa26344888561130a039c54d883b8cf22fcc53284c501ae01e427e8fa7109a1a64a25883317e2437c80884e92ed515d64a2898d122215f4a96979913362fcc5f48a6517d616ac36e814d00f24e6c41d8b190f1e15fc2ba841b2646100c0d44ce790be214cb98499baf3225144c6857d13362a6e4a2898d0afa29f4550898b149529f606a84c5029251ec9cd499b954633c467f81491a1e49849cd498daa5a2fbc68a8b531a26262e2d184dd305202d4a5a883d32592516488857d2a5a074cc1696670b162f3407389451a2a2fbc06a90ae928b266c5f98bf517e22c644a1c0b526f92446a968739018a2fdc48881d32cce34ac69087091a3262fc25697cb01ce42d2488c739018a54b45fb857d154e34640a4939b0f1a4a4c977928d1a4d1c269739445030515f6a968739018a15f437dcbf71a062d6c20d85a71a4e52d4690457d94fa5e64a968739018a15f44c2846b093a12640e9840912221c243838945131a2a84c6f8a4a8afb1c043838a7d2f3254b42be86fb03a660b4b33858b0b361d24377948f128633b46798cef268e33c24a1c2d901ce0f44074807f045e42a237dc7090df6) (ReplayFast.packedGroup 6 0x22960d2885511aa00a400b801f004a591463386f7094a142c4af895b033e24242d280b5081e065c0d4879d0f3e1fc442198a9095a25acb18965919f216a408881370d5e05f4b2888a5302d27be0ab965e90ab06944f7885494070cb488b49ef82d2258c2b691f5136227bc50a990b13ad27be4ef814d079627ba4efc9df1a3627624f7c197081e005c0148025003e6424ad189dba7aa4cbc9cd49b1802e00a4012801f123259bc496892912eb05341e5855f273601e42568793128320d4bb5485582d21d5442a89750dca15b45099905028a26844a083e11212258cc84896a90ab06943aa8854930716ac43185372d8d21562b688550f4e066438f81690b56005c0148025003e258c4ed966f148a169c37299052b465c544d084dd1362260c43183e1063a3cd24edc8550f5e066438f85ab0a0663142cf858709ba24b24dfd267135b1abc9c449a5865a10ec90c4963894a005c0149631320e5962498c6e9142523f639a84ea836715a4365852a834b24c40d98a03034a23f43aa8759084a28dc51a90df0dca15b45098145137e1e649919293103227bc9ab896323821c644ed89a5135a0c841e58494937f50244f741a5834a28dc0d98755140506960d98a03034a055cb2f8759146906960d98a03094e142c2b7964313b6258c22289bf146a0694b2f49bf83661d64501473f8d961cfa394c56b0a4d17862d49652836727bc2f089db1262169c20d872912c611444df81b311f926fe86f926a836706cc51a8931002e179401285d52cce074c51986cf0d6a286c05f80b520891ca60d98a350ea61ca239fc56b0e7d17860d98a350a16129c2f0856f2c8626fa2f0c5e111f926fe3a98a368bc327bc49885e1146606cc51a86b508364c843a989630e5354b451b45e1a36a26fc25296592c620e242d485e10bca33e40e894f92d361ca28dad1b5146617940d985d506921b442529658a36b00a42f28349068a27bc0d98a350a221ae4b4991b513b60f1c196921aa36b144401485e506920d144f78017082a05040d983490a225a4c51a86b9232e079c49881b3146a1fd41ef966911f9465eab49197069e0d648da4a138ada59e24cbc263302506ce4cb89db036617542f291e30dae520a4cbc1b323c6005c2f280290baa05044cb88fd2b421b5c5984997a3c628cc0d993a7137d06ce8f18a33126227bc50989630366106ca4196450d5e4c8447e41b39426258c4f789db08a224c48f18a3308365f5c47e8151032e06cc3d3932316a202cc4cb842f241d284e49889ef23c628cc90889db242a23f408e814d28121e743c8883b142548564f7893123c6484420d89db032e28cc2d09387039a590451b811108a6595c4cb80b303561e644049861322e26b2908c6e90ada4702907c1d3093d478e25291e323ff1b2cb2c51f58dd247028f1c4a5002e00a4b189667027547060b19678a323156c35e9282834b069450d50df894a044408e9631146506960a28931299e1e9c9918191094a005c01290d7016a02fc088963121be28cc0d288fca1bf051486b8111016a533c3d39323094a58c451990df207a12b450950df83224f540e984251405435e0c8948d299d43562c88556a0cb4194152829923c54196839828f20c942d632e95b0a15f1ad499050a9882e5d1a84ec42f0141426e03c811b07be4fda844cc651cb6637c73050858aca0f7c9dc5043a856068a80ed55d302126260a489888dff407437f870123f646cc1529084a03b40748218707236a0a948445043a3820a9484e501da4221c1c8ff50198cea4b72808c6050bd13f2630697d08d4f1a9cc0492a92d7e00a492d4fa78932127c7c8c1c1060a5bb27c7c6512b51355626e8d53902a1e649ea4d518b56137440a85748edb11a40e8876d1aa23e3c55780791aa633e46ab859d1aa212b42ad8b63016a4ffc6aa4f8f9aa633e46ab859d1aa212b42ad81570ade2d8c0c580b51aaa01c49ff4ebba48a0b32741c0ef1f2135be04c954d2a8934be5b38b69095a2db267fcfb71f760fdc7df4be78282003cbe2476d83a233e4234846d0eda055cc1695a10ade1c242c681110316070c03880432ac20174064981f01ca0504051849f2cae0e241c2941f17ce34bc05b8cff20de413414790609a5f35d43a98d7299ff34bc67f8e830ea635ba741c4ad26921c0c84d4d2f9ada35ec6bc8d278ab6131425684dd2ed64f6427c4d1d908613b2689c4c52a4e5daa3b6c1d119f211a4236876d1a2a344c5b78d6d1ae635ec68dc1970ac612b405a811d1171344e689819708364eb467f4d1595761d4c55c476d83a233e4232846908da1bdc943856d0b1216343b68d1b0d5e3474b6a8c851a5e18c424f84091d063454b2b838706fa507c0618d2732320c8c1e78f9701662d8268acebb1a2a157cc768b672aea34da68acd491a2a2db41d38d3c9d7735d46a38b69074e34e2741cab3156a63b455b4d2f88d20744943858d0ada1db468e8c850b121194b6a8d1b19f21c5c2aa86e30386607cb798d27093e3f2c1c397c69a530e1cb564d27a4d231fa68ec56d32420744943858d08ca11a437d864904d6155411780670385346e0e892870b1a11a42b6876d28321c4434e8d1b190b347453f80791909347603b807b1565346e7e3872d1f91346640484049a2f1c44a1a869e9a2b35fc9af8d7c9a271d4c5b84d039af633fe3a98d7c9107))))) (q (q (q (ReplayFast.packedGroup 6 0x474a8641b3823606cc4e645cd82920644a7a41b98856404a0cfc9f5018b06e40628939140e06940cf8cf90b9a07444b8419f8372031449c8a07034a28f428185a7032e1c7c2d5819f120604745138ce3142d067ec1681d30ade067c5138971142e177626e8f348b9b12942f0963112060444a048799252629122d9c5a3114912a633c9798833f163499e85b2818b281c0d28017004a03140e99667017e067c25488e1126916ce9b185dc8953281cc16858d03a6069426e8a07004a007c42a80e3095226ac79a8928895324244a1895a833f281cb33892d1422287c0cb856108361ad4b9e8a072cce287c49685e50372175436781d30ade005c0149669068e27643f989bd0726060ca5582630b9903160cf8a07034a16ac06288d111aa23e447a81970b4a54b40e884dd120a33e439089010a0612b450540c5802e009405f819f140e069406284a703a224244ad8d1b095225aa253c017003e02142528029004a33e409e84a7125259bc25680791f85129e25393551429129e08e953a818b24b44af8a1103a201e467c80c5143d067e50381b9034a06bc0cc919b0952067c2d994f90b36239438581490332129c48c96a5125124660cc94ed2759239646890df11f116ce2d988d111f246d448045b38e3606642d9870b925a287c20d93ac8b6728cc253c93531b628520cfc497087206bc2549533002e00a409e8025033e06642f2850b094e007c385969b2ca2166c2d996b929ee272c47293f30f4e4c8c31d8919125224b4b98966e923362dc9db89c28e1717942ea86cf2a66005c014813d003e0214252834722fe53dc3d489cb10ca23943859233142a4d9c49448e591a22404abe88e48e17005c0148025003e1c2c48c89df13ad12a60128029033e1294254850b094e007c2b396312cb216a4a6f83892ca21264233816724d9466e8cd8017035e0694012801f01c60214a5e519b802e00a45038cf9027a06e42f285d52b121b3c8cd8409058a10bc1a2849d06b610e448a88e52fae270a8cdc49f140d465e0a49262a2ff343c52288e8a207058cba045dd82ae177251bc3cb2735281e50381b9034a440c51b8759127128de0cb840f0b56005c012801f017e1d6451384dd0b4a02d49ea94b50f321c7c4b88a37102a073c042890300f239a28b8c4dd22a31694b9a511589ba1694ba780b928dd440e50381b90eb2285a832c66b28dd41462b283e731cd12c6b1884d12cb112be06680d1095e12c2505d4c13151281e0dc81a5124a106c49289ff016a005c01280bf1416129400f89fb26fa281c2f096312cb2537c4788085071201e47cd500d88e64f6c0b19834a00f035cbd34ee9861e03926a9d17f22a245c2522c1992d7506ce2528111023a06cc5224ce1878a0cb488a435ba32e55a41a8835b2205264e3b68ee893071db424e493dac9e55e2462d0652346466c149905086db6004462836d30f52316c00836330f521ae1c4849e876f15c43749335324a649c3cd41b9837206941db886b002e0094462895702ae073c492988d032e1c8420d8a3713fd2316b2289d501aa601c3d5884f0f4e066438f89ff09ba168c4c1486b876e59140d28017004a007c0e9982d0b1a215443589d912be24b405f80e301aa40349ac80b3137a595c4c9486b834a0edc0e9982d0b1a2154462850309ba166c2d5893d1212065c38f886b108662a4256895a93570354670493d833213742d5871f2ce2212c3d381992f2d2316c16859b2cce005c0148025003e59bc20d94b512d52156012801f2afe055c23480e503850ede0dc81a5002e00a4012801f10aa0edc4b189ab118a25acb3781d111c3065c38f841b146d23164d5859d0a06069442a84dd0b56231448481970e3e106c6a948c5834a06e442a83b70ada26ac462801700521294012801f2a5a47d438f88e1123224f42298085125212b403c95490eda401a470c71f0b3a140c26e85ab032e0474a888586918b13744b1856d0b56240446888d5032e54b40e891f50e3e241447496710dc22314c4b991711c126ae4b18a1f11f2069442a81b9076e258c00b8029027a157c2b68017004a257c49680bf03a247d40cb811d203e2764a3b80b3083626f44c9842f21f50ede4ff8963140e140c4788925023a16840cb85ab09ba0edca5f879890ab06e40d289ab10a928ce0cc859d114926ae4d589631466240446891b58b3e437e20d94b4946700a401281af033e13740cc850b14661c7cb28859b114928ce0a48199035e15b437299052f3219e4bb14a0f8836499a4d5c5ab033213744788a330f4e2fb49f9969f141e10e44d586e5011528ce38f96711303258c50348a582925c3242ac1a50332005c0148025003e23e40a48d0912c624b43d395a30836169c08e9440837315b451988a510aa06944c081b9320a1b943aa89048373066421f8931028a1d54482971511f223d447084dd098a036c27c94610371260651988a5034a59144c0972513b1260651988a5034a5c940a881991422035468487550f5628bc3be97d929ce260279ac5a30a0612b42ad966d18cf20f442984eb0e5a145a51ac3c9064e1252519c855034a28cc4f78a350eaa24f251ac9ef039e1d5451a4a378b5613742d293d5016a02fc3cc8e91102928d62528017004a33e451780bf143202d481e4a3392c6234447c88f51202103c0cb93d5095a286e3cf88433151) (ReplayFast.packedGroup 6 0x3b7c247840903ce0fac1f486f702d25e941d442d5881214342c48b4b05aa1814bf043838a12143c02183830281139610585090a1e153c2a8832b073a0eec2728ec50086187609e861b83023b7a273c04330191396204850f02220684aef8b72800b3c940028ede87df1bdc1f7412d896e139427386bf0e3e1be43828868800b01c4250882b1cca1434280850f092e44b4762800522fe0d1c7988399259e145405a812d025605ac0b78007042a509430e861b0a8620d426c803c800b082c2a7855107763c841ce8005020a1da419a80590b8a3a9c10881c105b211da8bfc50d0a1e0df41a2512d8a12143c021904689831304749912d0f7621cc11a850921ea39dcace8f2b293e185c9878f30a25b011c884ce7721eb03cc78f44c18f7621cc11a8509009a43d42608f2aa05740ac76250f58a12013430b86350e06527c7985055a0aa08d4284910885ef08d410585090a9e15441de90df05ee1efc3d990f5221317ec2fa8f291e5a58ac74995b7054a3c7a87ac2f70f7e1ecc2a7855104160ef486f9055b07600b4018803b1cee3b142ddd0551dbd0bde2a7855104160ef486f8f27073e08d428482f70fc61ec487a9425042a3cac2dd983b007e00c4794959d1ced43d611a85090002015cc1d983d1cee17ec795959d1e510bd602c82f5041d437e1a4834d2f7a3c8217bcf27073e08d417b910904210bde86f8f251e4e0e7c11a85c505ee3c8419a800722590bde30b8f2b1e4e0bdc797839f0a9e154410583bd046a143428781e506860dec1be8ec51e621a5cc208f2d0f7220ac87a912d841e44261718f1ea1eb142402c80571d4e39dcace907d1e523a4c27492cea1bf3c9c1cf854f0aa2082c1de82350a1a143c1af83471e420fcc1988333000e624a83ec0410a16143c04c9752a0ab14242879047830204f2815c5090a1e5d92805cecf02da3a127f0cecd02da3a027edce7502da3b0a7ebcec702da39e27e1c30502f53e7e14890909f233e447cf905d053e41c27cfc2b5054247827c8d07923d20a749034ee99dd20a94156829323393ba67749055051e41aa774c295054e411a675c2a5055a3c0a49ec28d09a20e2449e4ce78f165b842924cd199a238c2070c6052fd10096c0587071ec1007e00f802501c1338e2ad93a499a31d6472d4ccf8eb21d546e1489f9c721d4c71d4363913e0d8c896910506ce44aa638c6bd178d0d5e1ab987b30010db63aa8e5a86af0d5c1b64a9f8bfe1b521b1c89f225a0d7c1b1910888fb11dcb87847c947b497c23b4a3389d212ca50cc65305e2576c95c82748217042c09e4a17a0fa41d250ac4b9295e6262509c6b52e61284604c80671dd1282e0c098ad28a9281e5fe8cce896700fc25940d98aca03624ffc5a32d3127ee0518f9080df01fc037482d807e20b24fbc55f27ad27be2b3985093d71bc48cc49c38a1e270a4f3c35d21e9277e2af98b6807b17dc01e46a38d4660824ecc30724c9275e1649584814f029cb944287814e0a1a18cccd1063108960048224939b16acb7e49cb856258d24e1c5512ce926f62ce943c936316a4b8c49ad889a58024d5cc710db1228e98c93d480d708bc03588a293531894130991f2bf925fe37386252b6925de2e785db0dce19044b8d9030dad257e0cc94d708aa50424adc1912ab1088e11183bc92875664498c2d7014124a602096ae9233122c96944b38bf612cc0f6490588f21db42404903861e56e2480c2a7055a40ba47cd8c9120223e48984901847a08ecc8c48f9848e450a122c24511f225dc12a82531fb523e61228fd7238a095c8eb424591f2091411e823f1fe9091647c8fe1048a47ea47cc23b048609047f348f591f223d4bfc823b0486469247cc8f931fa091c12791c891f3463c8c68255232523d61198239153d239632e930291c31adcba248cb8612570a2bccb8f15b2362c09f811b083a4472209c571039a51aa0d2c413065a11440cc8151078a5fbcc6c85792dc5067e0f9928e8227044c3b040c58aba140c2d584c519cd01f603e80c5034a24744c589ea80fb031403e819f11961d4c4fb48cbaa5a1d644f246f58dba053442f452d8a4a0e2c293452b8dea04ec29641b3894a005c014813b0dea14aa0cfc0c512a501f606281b312a601f40cf80c5034a279446589f7123a23844b189f10b4223b40c8871d114a27aa470c91d032216acb2296670e3a27444f889eb09ba59c43d3924c9197067c062807d13ca06ccb2a86e514262474014801f02ce23b44b19483132227c203ec19f018a069446589312c8a05143aa88ed13ee5c544d089e7135225fc262856301b60f8403e8cea91a3157c2d087a70c7626b4bc548cb818a232c4e841b5832206d2465c0c5123a064492a85a7084a1e9c99188e1035103ee21080fa894f117c37088cb249906ce468819f018a005c01484a7039e258c09e875511da15b48fa80c5034a005c012801f017e26c40d9940f13e2238407289a9023a035c80541b3894a28bc50c81b32055129e468819f0eaa031400b8025017e27dc4f589ef094e23b2470c91d016a27aa468c19f094a005c012801f017e23444ff89fb124a02d447081cf11e2258c04280792c6e3e7a470c9ff016a129467c963720792346062891d03a24d7c00b8025017e031425289eb13ce53144f8485584aa093c7e644fb864213ea385c6492809179621c94ce8bc3)) (q (ReplayFast.packedGroup 6 0x212452a81f302da2cec73b823b2c463c22100cf251d26080476281a11e3e0aa40b780051de6077c286850b1e46123442482d303e62cec12a823b1e560a9e784862520310806749861b000a3bcc0b78f1f1e4a0aa4791848d109207cc73b82532b7d05be286850f068a0bdc0b78f231d263c8479280051de6153c2a8834b07760a9c73b804504ba08020b7cf211e4a0014779854f0aa2012c0b78f2307760d2c187825f30210c3e0028ef300960cc418742f785ee3a4c79280051de6545c1b3c7311e590cc673b8f1f000a3bcca8b8f2d05563cac05d8cdf03ee5fa439a8f3082df3c7c79280051de6545c79682ab0096077c4cb907d1e563a9c0b78f23091a0954187825d1e12185c172839d2b8d0c3e78f8f2b04aa001477996ad091d0bde286850f068a3c8479280051de602ac17b8e77008a080412e8f091e460e741a58f2509ce3b140d08b7285ef143428783451e423c940b782a780e23c940028ef30aa2151479181eb1d8a06240d0816d149d07ae284850f2f0505be1a58f22825b185cbfd412b85ce5dca081c61f02dd02ee284812a808f14542748d1e800b3c8c0028f0905ee011c7928f1f0546091c05d81030f6e1ecc40287df025905be286850b0bfa3432096cf1f02de3a9c0338f25091a04b40ebc2d9065105be07780f11d2639dc0b5c0412b9d04b6312822b045e09841cc8e7707d203cc0b4816d20563a4a081cf1f048e011c79282a305ee07a40f581030bea3cb205dcf1f008e3c9415181e701760b3c05041038a1200fc01b8f292c563a4a05dc0bb1cee3c7c0238f2505463cac0f38103059a0282081c0051e12018478f824705ee011c79282a30be207ac3db880500820214070c1690cd102ee7958f1f048e011c79282a303ce1424038826d01d2040c16684d32c563ca2023cedf1e3e011c05d98cf225a3b1401d82f7048e07a43db8805000a3c240308041010e021413081690d7d02ee0238f1f03ce142473b80bb01c23cac13681030257134ca528f2882070bdc0028f090c6e03c479789031d4d02ee15380bb1e59038673b80051e1218940f080f11d4e284405d8f2d2c4a17fc3968f3081770b2c06140479e3e091c0028f091d26011c05d80f31ced02ee3128f1f1d260a940f081e70a1a142c13080e9011f406416840479d2600dc17b8f1f048e0a940f487b7100a3cac3348f2b1e3e091c07081e70a12143c2a7854502d2011c73b826d02da3b141c4813d1e621c5402887031e52134c65d404782d23a4c0028f0903c2164c2c7850b0a1e01848968ec502d6023c05d8f29008e00aca3480a8817744b476285f11d2600dc17b8247054a07a43dd88730f7220ac3db88130f12038473285010a1220b444b84b7099a3cb405a812b0d3204140818f2f1e4218541be8b9d0c6a3cc4358812c811f44b4762816b02de05a42f8803705ee091c15281e90f661f7c3dd88730f721dd43d887e301c210240028f091cca140408e811501de3a9c0eb80471e521454798837d1e420c3c79786150c6e18d426684ad07a60f9437e80bb06620cd41948773011e1c8c175880f080d0c3e2a78551035a0c3c1dc81c12d15075e07794691d4d038617b80051e1214242a7854506ce3b140eb8e7707de3c7c12386f91e56038479887150e0636fc08e8b8081c30d9c76283ef1e3e091c17b81e7000a3c240eb8e770df213940b480e11e5a0a9c38289c380822a72382c0e107051be62848261191a047459a43ef83ae39dc1b38ec500760bdc0028f090a1a142478f82470df20984ace95fd191a3ca41cc85fb0a2a07bc79887b70bfe20141f786d48df30d9c78f82471d8a00ec17b8f2b307a1edc4028f1f0d7f3cac334c70709260fc2272cf1f048e0bdc0028f0903ae39dc03081e7091e038479682a701d20b44260c041010d123e795854f0a8a3cc438a8703191d075e1b38ec505ee14242a8854500e209340b6818915022b240eb8f310a2a5b9c79441d785ee15141b3855100e20624762816d049a2a040028f0903ce03842478e930982075c75344c180e207842c8858f142219a4286850b0a1209b4bdb8a9e891f038479681e701560acc1c1c2d101410d9e284850f0282010c73b848f068743d474942f786920d941b3834d1d8a3cc479082f71e56093c2478e930a1e4b7c1c18f29068639da247c04930190d0e0708f2d05ee3cac26982b314650bde2ff97e8800b082c00283491386437a002c509000a17ec2fa85f11e523cb4795962b2b3a0b568848e92800b00141ce8f210a1a0e64287834683af03c478f4005800a3a4c82a87b10fc64b1417b823505aa123c73b8057041e0d0c0eb8ea686870d0c073448f85aa3c7c2478211041e17140038059066a3a9c79081e520f9123e1728ea72de20d0e0e08ede85ab0b64108820f0c32016479783111d4d075e1728f1e800b41542608f29007e1ee43db88050f121ec43f192c505ee08d40eb9109000a0b5479883430732123c38083ea86873b7c88481d7046a0bdc82a87b90f624b143f187b70f121304794803f000a10240f382d50a1e14342728f2106860e5c0218509208d0b560f3823505ee41543d892c50fc61ee42608f29007e44240eb87b70f1200142728f210a1a143c8a681e7046a0bdc82a87b1258a1f8c3dc84c11e5200fc88481d70f6e1e244028005055e139479080ab0a120e0c76281a105aa) (q (ReplayFast.packedGroup 6 0x151417b81891d8e3cdc79d8fd710510bde017800505ee02ac31642f78c0615442a28205009e06240398ec70403142428a8aa51a3e05b42748f5c80e7142474580471cdd00160178603000214241498073040203cc74584e9000a081468f804f0a2a39ba002ce8b09d202ac01c800101220b4c3168379085e39bc73d85150009080600081f301c30a4c050407380020a4c01785f7094202440ef85090aa2151408180730462097c0f9820101c2044428a8189154a05b47ed8e8d1ce20b6c30c821507521f3c1e587630421038612f823100020a4c04880e1070a3b5c7378a191d85038612f8001052602440708653042a1f540798e6f1cea0dfc44186a11cf503860f9825f0002153c2a88ed71ed63c6c9a6837f1e9a0fdc07042019cfa3d7c50c8f0e80e7077c0818001052600bc2fb84a10122180c0ed850d0a1601cc17b8ecb1ebe013c1bf8653042a08141008f3e85ef00bc000829303be040c03982f7068603cc000829301220d247468e6f1d020b8410a837f0f9e39ec07787e707ee1a8473695d525a23204742830b1ce90d0e0ef86030a1a142c129823b1cde39d402786252032081217bc385058e3b2c737825301d101ce14986af0072128404885090aa21514088851503120bdc1bc82c7154a03a4039825307c20ea4738407383b639f479f8f5f00e60414c2c821485ef15142a8811103120d24284839105ee06844588b4314ba0d0c0798e7c86871424129900b04760f3c73a83ab171d0bde2a28551031214247a98e811fc2094c54742d58a2a14240d08b43063e021cb038b6c858b05a4b6242a7861602a2017c69d005d085617095cc841303bc043805d1d410806350816f8f9e21fc3099018805f00bcb0980ab05a500be13196130a120e141bc82c7085e05bc0178f3f1e963b247868f3309d2145411d8cbe805f153c2a8816f0776098c01785151d963b1c76a84e91d8608ec1ce8c9882df098c30181df0a9e154431295ed2bfa589418683b8805f584c1468263007200040488509005e32fc71680051d8e3b5418e8894805f098c284854f0aa213a479d8f5d005e0eec78c823b073a3272017c2630c06077c286850b0c4a57b42f486892c4900162fb8509197e4b3c71688230ebe1f2c79b8f5d063a57ea000c509000a3bcc000802f02de584c4cb959d058a0b1c1c3838506f23ca47498f2d1e623c8c7628f210bee40fa0b7c0051de61434284854f0a8a08240b78f310c1a1c5c36a416f82de3ca40178edf225a3b1428a86af04123cac284854f0a8a3c8c38a8200841300bc0008f1f04123a4c76f912d1d8a05bc79480391e5617bc0028ef30a12153c2a2838706f23cc479187151e42145412a87030ebe331c96781f3016e34aa104c0051de6000416280c284030da43818dbe82df001477980bb8a1212fa017cf231cee00040028ef30aa215140b78ec5031205b40178f2b04024424749804b058a02ecc668ac306d23cc2100c02f1e5639dc0028ef3000205bc762816d0a8a15440c485090a9e0e1c79887150e060804588402f9cee00bc1a142018a2a12fc794416f8a12143c0278385028100be0028ef30c0639dc78f82530002153c2a8854500960b14c128209259a097c1a483791d8a062478483bb1e4205b48aa839d0ffe2a6419283e880030014779816f00020e2c01740e1873a33a2000cf251e3e0bdc7928001000a3bcc0b782d503e6212420c8ec50aa2151479180e11e56584c73b818902da2b7a070cf230402000410a82d504623c7c0028ef303be080483e8ea704ba3c2409687c3100a05bc0f9834901c2512a10acf231d8a15442a28e77031205b405d8aec80030014779816f00020e04017cf310e5e3c92000cec51e420b5400082311e46120c100816f06923c7c0028ef303be05b473b907d04ba098c7538f091e560e7409687c3100a1c1c1f5400185aa08c41538ec51e420414791848302de0d240178f09073a0fa43ff8801258a1f8c3c28335024e17140008214805f0b5411882a71e423b14791816f06923c7c0028ef304ba097c73b8f2b005e049c3b588070cd10b5679280051de60b54100433187360fcc2168880854f080479280051de60a9c16ac9d706cd0a9e0028ef302de07cc7628f251e423c8c10085510a8a028420b82a7073a3c2412e825f1cee0624795816d01762b82153c0051de605bc0f982311e46120c1a48f251e3e22043f187ff07d649f4383816d1e56584c73b42018662001477982d51e3e3c9474982a903be14342858f2307de0b4c247820104760a9a100c2d50a12123cace8f291e460cc41008e9302de3c940028ef30a9e15442668ec503422d0c28a8f3107023c8459c83f3096e3c9a266c0051de60b5402285ba896f26a478483bb2bcd123e0028ef305aa0114284850f0c3a3c7c7918f2b04aa0cc47498f250a9e151476281a10e2e1c1c5a243ef9e3e0014779961301d20954795433185aa3c7c7928e93055205bc0028ef30a9e15140f9825d04c63c8c79583311d8a06841f783811e621c543818b5a87df3c24791854f0aa23c841dd839d16990cc67958f091e460014779854f0aa215141c5837f1e621c5479083bb0e060e7467a430f83e60282100cf1f1e4a3a4c154816f000a3bcc10081fd10920bde2468f22840314242878201027a080478f8f251d260aa40b780051de63b140d08f23091a) (ReplayFast.packedGroup 6 0x1bc16c82db05be3c44266cf131d4a3b74107c49725e101be0b7832b0a9e15441dd800b0692133411d839d09ca01bc2e587e93086001c082820f1daa1efc95b8f8e8b971f0c3e885bd854e170cad4406f89ca0e7411d81df00ea0fe41fe829304de02ac1a485930b1e142c284850f0a9a16f42e583871ec60b4c5a680e9199a33cc93381f906222a64054806f0055172e1ce8ed91f1604147c787cf0fce1d8c19a85c5054d13961ce81df06560a4c1a4850d0a16182427285bd0cae17a430982a70f7e1f9495b95a90b8e0cd40828ecd070e3b622decf6b070e3e32272c1df0d5e0e4416384e50206584c76b98531d1a05b454c44e58d5e153c2a2871519ea1c0cc0544cd85263c4427285090b79002e0b782930122142417082150f9e1d8c00585431e22133478c85bd912a16ee25f8f148a8708ec1ce84e78c320842153c23b073a0842005c091052608543e9867900ea0fe4005854303fe07f415386250b76024414982150fa61f3c3298509097e139a2ddc091052608543e587dd05c2124c1a142a783be024413781db0156164c2c7850b0a12143cb1282c72c523b347b18f65006a0414250876900aa08ac153802a8a87002c0488293042a1f4c3e7865304de03a4953825504a6139cb098e811d0e0e1c01c8e8e89cf02440ed83491da63d9c7bd8035020a0e1c2738f868017097c0f9825d30a6002c1c384c781e63a02005c29305c2024410a87cb0fba131c3e7865303b6153c2a28715154e002c0798e8e80171f9c350917d0016041476985ed2d4d131e28483a906863baa0b7c2930122076c1a4816f1dee131c32982150f9e1f4c7658f53006a04141c38f61061e142419984e78d421f9c25085f70ed221fc3099250898f131c03a83f9052602440ed83491d963d4c7ab8f5f006a04141c38629061a3d84187822b045201541cc98430fd61fa43b487d10b9209d2263c1e105261434285850905c20b7c7658f531ebe3aac1c3862912063d840fd81f304ba17a4c298e7d0cae0804199c4bf1eb109de32982150c2a1f5443a868284e71644b90416f9dee01d41fc832b052602442a785511ea60eec7878f5705b605bcafd84cd1eb905be16d8f5305261f5443a8ee5092e05bc23b847b0e7209cc7af865325e509ce0ef850d0a161a4c113c1ff014105be0e0815381de3aaa03ac293012205bc03a81531dee3b2c7a98f0f070e0b6c7b089e7259209ca0a9c16f052602441a4803702a60414765407582de0a4c048834900ea3b2c77b8035020a054e983974904ed01d60b78ecb03ce05bc1958293012200d408280750fd21f4410a84e71ebd01d608280350526024413781db01560d244f383371102172c2e386df04ee1f3c3b080550b7601d40f981f91ea663347b04075819202ac137839900aa0ccc0a981e105261644285850f0a9e089c116830b0b9e1d4403a8205292a150c2638cab064e38022a1c4c7088e3d5a263c42f1ea501d610585010a1207f40748d011a0a33ec2d680750ab6131c02d85428b7707842c9858f0a16143c054802b085b07f4050433383c2164c2c7850b0a1e18a40d6822d01524d720b7c32b0526024413781db01560d242c9858f0a16143c0b7842d0f620fbc1998035020a139c4f383371102172c2e38399073a0e6c13b87cf0ec201541b381e10c5206b4117822d01520c3401581f91df9139e0ed87eb0fd21f44af2827704e619342e482d905b61da402a84b71e223bc4272cf19099b0b1c05044b78a1a142c0f08629045617a40fd83930c0a3c0a199c349052602440b7842d0f620fbc286850b1d9a3b040ef838706661fa43e895e504ee09cc76a864d05b6182476186290bd10cce76c86a1069255c41998ec3073206b4247c0ef1d4110b63e587e304ee09cc9a885c705b60ccc19b8399020a3a840d68ec282df05bc149809106923b5c7b58105085a3c141f787b10f961f8c13b85c7066d10b614980910a1a142c0ef83871f1a279c3f687e910e61f44af2827704e63e2432685bd0b860b6c30485e91e3618947c282f784aa1c0c31a416f8526024413783490a1208543e787b505ee05bc76683ef1d820e1c76c8005097e3b421f7c037048e07a20b7c7e70f6a0a4c04881db069200d408289e711020cdc1cc839d073616fc2e581f10ec201540b782312c120d9e7888f1d070e3bc20b7c0ef02de3a8c7788efd06164bfa17bc29305c2024410a87cb0fba124c1a187cf0fce1ed432981db06920bdc7698f671f0e00d40828387066e3c042df8247248d0d0e12a832885ef1a844f383371da6002c12a86150bda1c0c436416f82de097c0f981f91e22633478e416f81d258240fe8f111a523c7201ec48d01e63a3473782e1118500e630180010a9e154401780050072097c0f9803d259a4d341bf8f391e663c2c14e83f719d100f679b85090a9e15442a2818906863b1c7eb83790a2a3c2c1dd8ad88073001401780010122180c0ed816f051a081402785450aa206242fb803909420d242848e791e6e0d0c763816d06f214545478f33020a1d7cc22803d0f0601d43ae416f800a00bc000860305ee05bc102804f0a8a15440c485091e6e3b1c7eb92a482df077c08185f7094202440ed850d0a160b1c79c8f3d0ca60d0c1bf8f3307ee1a840b7827686873cdc79c85090aa215140c48ec71fae14540d08a5c85ef00bc00285090aa2)))) (q (q (ReplayFast.packedGroup 6 0xd24017803d1d9a3b2476b8ecb06f208540f88ec0807b002c017816f052602441a4803d00de0bdc1be8f8d1ec20b7478342f7852602447b58f531df60b7610a81f1a5d60fba037c38106f23dba01ec00b005e05bc137850903e200f41bc8f67000a12fc7b2403d801600bc0f8803502de0a4c048834900de08543e787b510060b7401e8ef685bb0b1c0f0829304de02ac1a4850d0a1e0fbc76d8f010c4a3bf424380a105a24534380850d0a1614241f6816920320ea2163c50d0a1e5b02037c1e105260244286850b1ebe3c147c283ef0c4a1ec43e5806f0c9a19442f485fd1f1107c601a816f052602441a4827706f207c47af8f0504aa0fbc3d887bb0f9621cc98785c300df09d416e806e83e317b410a87cf0f6a22240f880a91ded09de2f68f6b1ea60854bf680a882df0a4c048826f06923d347a182150f9e1ed44448f3f07de3bd41c38f4f02de3d2410ec6150bda0bda0b7c3871e9e0784312825f0c060014b128f47058e4a9a054c61505ed00be005802f091a3b2c79f848d1ebe0684242848d08120a4c048826f01560d2428482e1042a1f3c3da80ef01e60c9cadb80a9070212fc73e8f611eb2097402282d481533bf41668ea306162d2201ec5f903e100be0058293012200f4312802f1dae3b4c17082150f961f741a18eca805f0a4c0488349116201bc1708215005e1f2c7a487dd06863cfa037c50d0a1e02a201ec00b007a0d24458850d0a1e01bc17080a99e9a5b047bb406f83420d244588409052609bc055802f1e8a03bc0798ea91cf60c2c5a483fd059900be1a488b105260244137850d0a12143c1a383ab1eae3ddc10a87cf0f961ed43ee83ef06863bf40798f7307023a1425f8f79005e3dc201ec00b0a1a143c7648347007a0eac1fa8ece807b02441498ed7042a1f2c3ee87cf0f6a0b840058ec904de0d242848ecb07de0d0c7608ed307023b6401e80052b3a3b42005c293012209bc1a4850d0a160cac005840907ee01bc765838d07220864246860d01523b5c17082150f9e1f2c3b187dd0a860d0c7618ed30c4a589401e90192c2502a600583f701561024137832b00de3b2c10c83910526024405486130c3e18a47698ec304aa0b6c1ce98188153083c03ac2d3014101be204829304de02ac1a481a1169e0b340f98b39063e0c9c461400b80de002c0f3832b0526024413780ab06923b2c1c983ef0f624b143e582151dae01d476181e1043901d616d85bc80df002c01b82930122076c1a48105015201bc10a87cf0fa61ed43f381e903e208c412582330b7e170419a87690732015478796091eb501be054800b00ea05bc7af83f90656153c2a882771ea63d5c7728eab077601ba13bc277054f08cc787427785260d243de8f0e82df02a403a83f91eae0784054800b03ce0cac14983491ebe18a413b95b701de1ec43e5829301220e4c7728eab041e3d740b795fa84ef0c343148231049257b473e40a9820a002c01b81e700ea0fe419582930122076c1a4850d0a1614242a7854507de0e341c987b1258a1f2c3f182150152078413b95fb04ea19342e485c70eba0cd402a8399054e0ffc7c486050d9e17a4312871687ff18a4186822e854f07847bb8f750c52083a13bc07507f2002c0f3832b071a0d2414983ef0f624b143e58091015208542a7855105be09dc1dc85f684ef01d41fc800b03ce0cac1c6839306920a4c1f787b1258a1f2c04880a903c2085413780ab04ee0874776427785be01d41fc800b03ce0cac1c6839306920a4c1f787b1258a1f2c04880a903c2085413780ab02de3af410ec6290706083e286850b280105be16c817a81530cac2a78551077602a416c82db05be1332054c32b0a9e15441dd80910526085413a85c3054e3c6c7898edd01de3a94037c311041d002e1a4816f00163b04082806f1de20b6c1ce85cb0fd20cd42e385c52b524ae4153406f80163b040b7832b072601d41fc8efd00de3c1405480f31ce502a61498091020a0fe477e80ab01520c2c081c0ef1d4502a61fc8efd04de0d24286850901420b4430286cf0dee02a4af58f00815308543e788890fce0b8412a82770c2a18d439c85bf120a0e6419a406f83c20a4c13780ab061a01bc0548061070619ac32b84b681533c0412a8ec10aa21514739818904da05b44818a7f05be3a8a037c1030705002e0b7807507f20cac149826f0156143428585510a8a077c005806f015208741c88f631ed6183418686290bd20ff432b81891fc20b4c54a421d81de08721fec25d2bd908761c3816f001601bc054807507f20ff41ff829301221404284821d0c3a399c76b8f771f1a04141858617073245f43f487d12bf609d47768f890caa125c0e082c710922f9466b97d50a265c2a10ec38707f20cac149809103b63a8475e8eb31d7e00d40828629061a13941cc917d0fd21f4433495fb04ea087432684b68153077c03a83f90526024413781db0156164c2c7850b0a1e0b6416f86170732186c1c3863701523a8475e8ebf006a0414314917d0fd219a40fc96a28cd33a842a88545045657b402a81891cda1d94129816d11b118de195854f0aa20ee416c85910c3a3bb424b81c108f91876149830f1205186e7b58eaf1206097426346178bee13947b581ad1d5d17de75981ad1eed139627281ad041e3bb2272cebd061e57da037c07507f20cac2a785510776) (q (ReplayFast.packedGroup 6 0xae415692a700e63a1a100c153044e001400081d903f604b411885510a8a094c7a982b9254e3d840c48f5d1eb20ab41004227870e3a041298f5282a7001400081d903f604b4118800703c60d2415481a102a6089c1c0860d307e09dc7468e8b1cf639f412a848d1d120cc4b7480bb1d0a39b474382ff05da13a45b44227855207ec0f18227307e09dc74587351d1d09de285850f008a5722108cf830e6a3e1a0a9c23104a6095c7ad96e902a507ee0f1850d0a16197430485e883b318940ec825304ae3d6a0f8c5151ef5076631281d91d12095473e41d9800a0004022850b0a1e078c030802b014618940778eb704aa3aaa096c12d0c4a3b4c12a8eca825b0014000812d000e08c40ec8e6f04a63b2a0ecc1e30b261644285850f0a9e154402283fd00c200ac18082ff04f660fc3a881cb1d9e4a9c3048ed502520ab467e8bf108b2348a096c2311d82092c76996e9091d023632e93be800f001400088cb000d016615480a0805f08fc096400782a6001400081f1051a001c1839572800f001400081e3000e07c4146850d0a1600bc30681fa805f153c2a880050002001c0f8828d05520ab4017820b077a08ec2a284930e2601647b78f6309321c041cf8dd880b356ac286967b0422153c2a287130aa2082c1de81d91eea3ae476a8f8b1e960e7c17a808d00b200d4380810513c21f12108c1e30a1a142c30481fb8d1a55ca017d5ab03ce078c286850b0a9e15442a2802f2cf655dc1dc83671e1a3c4c78c87130e020e6c3048ea505d21a346a5402f805e0e420f8c007000a00040f882b9014107c600380050002198c0f1850d0a1607c431483030bd207fcab941f1800e0014000866303c6143428581f10bd207ec0ff8603042203a20f8c61f0422001c00280010a9e154446581f1060e55cc0f98277091e0b1c0d08b3305ca3adc012838107760a9a163c0ef1d5d0a9e59b8b33073a0b94754427781de3a920f8c0050002232c30f86130b9e001c0f185930a1a142c287854f0aa20ef40e5834703e207ccab9869304ee3c347888f1307360fcc67442778a1a143c1a38277073e4bda13bcf451ec63b3c1ce81a1169907c6286850f0a9e15441de834707221abc108800500020d2407481fd04ee038407481e30a16143c1cf82e318fe07c413d92d684ef1434287854f0aa20ef41a38f0d1e223c4c1cd83f31925084611d82551e2d07c62a885930396142410987c3100a0384243839f166e32741f4936717a503860778eb2800f0014000850f03e2577c00380e0841f0b8cae940e1800a00040f1866303e20e5c01e80e101560b5c107862911ea099c14683490a1e232caef8399042203bc7578eb7091a495a108cefb1d823a8c77881a105ca2cca0f8c0050002143428781f107260d1c0038211046208ec12982471de2575c73940078a9e15440034211800a0004070828d085e07c41c982110a1a198c0f1850b054e099c30f8276854f001400081f10726198c31482c70b22153c3a5869484ef19142f44211842218a4181822b00324992108c50d0a1e0d1c46583490a12153c2a88545077a0c1c3898211054e153c2a287130a1209dc75f42a785ca3c7413bc4932c4d08462498c7c83e3001400080e1085e198c0f1837d007a07c413388f50002232c077854f0aa20eec7548ea5073a124c64a41f1800a00040f1866306fa038446582c1051a0d24286850b0c520c0c2f492650c160064115822f04620e6408183ef0f621f8c0778ea91d423ae475a810509d20cd42e395ae82533b542748ed081c30014000866303c656ac070802f072655dc01e806f04ce23d41528ceb02523a8c1728ef082533bc4286850b0a9e15441be86051dea0eec346839d18fd03860028001005e0e3201ec50d0a165372017c50d0a1e153c2a89573068e001e1818307077900160558007000a09bc01e80e0800f001c017800480df099c47a80e8805f0de4149826f005d00962a2854f0e2a09545a28703004900f634c82d2807300dc01a8ec08017095477b400780163b240028007052609bc055869900e9001e1378293000e00be05586990705001e284854f0a8a0e1c79f8f4f01763d1c01c85150e2a3d2412a8703198e07cc695400580160a4c04883490a1200bc037800506f20e1c7a68ec91e1a3cfc7a782e10ca6085401a861904761f3c44d87630f0e3aa4ae995c51e8a001c7718497038207540b481290a2a12fc7a34005805e002c1498091000a3d347a18f0d05c208543e587dd1e7e123411d8328800b01bc0178293012209bc284838101c207cc0fe8211000a3b2c7af8f0f1ec208543e78763025639f416a8332800b00bc037821101c207cc1a4850d0a1e12340028ed71e3622c40d082db04763ddc59981f116750016017806f042212341c08293012209bc28482e1042a1f2c3ee8343007a3c7478b80050b7500f614982e1012208543e787630a1a143c30c823b007908461c08293012209bc2848f111ed63dbc7a9823b04ee28647b38e81000a56747b241f188c60d1a0b7cf610a2a3d62037c02f00160d24037829301223d347868ef5042a08ccb0d406f852602441a4850d0a1e01bc7828ef71de20b8410a823b0c321f3c3b1803c80df0a4c01b806f0f620fbc15381e880df0a4c048850d0a1e4b143e582151ebe3c6c12382db2b52170c01ed14d042100be00582930122) (ReplayFast.packedGroup 6 0x142416c82e708f23c64aff85ff0c921b3a023c007006a01641a4800b004a00e40f487bb0ede001400080e9058210bc34f87b30fbe1ec496287b903c614240238ed51f1224647ba8073256602a47be40bb89263d72054c0b5049501ce7c480e90b22153c3a4882b03c601cc13e8479073202a478c96e901de3ae2054c2e709cd01ce28480731f164b3c9598f7c80e7143428585090151011e286850b0a1217d402380730ce219343968f8d015317fcbdc86ce80e7142427492b31efd011e2fa80e9085e142432780472b5e4acc7ac8493016a2cea02cc035000e00140008059014201cc160869e80e700d401280a1000e3c1402c8ec10016001400080ab05ae3bec0d080ef1d4602a403980a31f4e58f2054c0a91de20c04945408d8bb24a6a039cefb071a099c77b80c7060212340398efc80b3009401a8059000e0234760800b000a000405d8edb1e060284081842f0b22153c3a48f0503c6143428585090a8a17fc3678ef73242192424985e9196e32cc13e8741023a3bf454381cf08f902ee012803500b23c0c046800b014210bc05d81038e5a3c1a05dc50d0a1217fc3678ef70c92124c59d408d815624c202cc025000e3b0401a800b000a000404686251de2080477d81a100b202a678282e7166616442a78749168e12443a092971dfa0c1475140598c7e023201ac02519d61a740028001004a33ac1528ec1051a002c01a80591dfe3c04284854f0a8a2394783870f2b25016632e86070ced00d60128005000233ac14680590cba078c286850b006a40441c940598a1a143cb599465068d00d6133821b2d6500960038005000215342a78545006a02a4012805903e602ec15481291ed607ec317821b216a09740818eaf30a63f841769921157102ee1878059800e002c01a80a9000a000402c80e9057a1a7a02cc28d055204a43048205008a131a012c0a9000a000402c8025051a05bc09440258016016407481ff000a000415e86f7015200d428685090d9e00947698ed90e063b2a012c6f70a12143436780bb03422d0c35a8211004a3d8202cc0a903e6016409480a0825b0b9c1768ea482530aa4093c2ad1ed1040e7658f5f1ea63aac0d082a905da2d2202cc1f3015200d40038005000215342a785510a8a07ec317947104ba062408180591ea5040e284810305521c1c7b341038dee049c42483a9093d02ee7b38f530e063dba054c035000e0014000854d0a9e0ae41c380bb0152040c32e81fb025204b2081c1031f0504b615c816e815302ec2a28035070e153c38a800500020ae4005850901524a9c663812d02df182410280112d9d04b676a8f8b0a2a3df2054c0bb070e143400280012cf60ae401a8007069204b47c18ed51f123d2c7c58f5d020a1a842f680a9110a4b143f1984324f60e6478c889d04ba3ae40768e8a825b00d42a7800500020ae4003854d0cba07ec094c62f04360a12093c3e5154e2a62081cf8b0e063d7205dc509097e0ab43358545006a0e1c2a787150a1a0014000967b0572102400580070176040c2748f7f1ef63d1c7c08f590c9e18542f581dd0d421c0c4cf886c820703a42a2854f0e2a079c2848d1f1a4205bc0818f8d1f0e3e047a7864f0c2a17ac43d867109a6223c74792c504ba09dc1b341038e0607c205dc5450a9e1c5476981291db23b2c3818d20806b002c0028001069214342a885450d3a02ec09382b92cf60e1cb098189006a0ab4074825f020603cc73741038a9e15441dd812d1d0e3d1c7ac81031e2904b628484e91a3e2a8428a816f02da3a3a01ac5450aa2062405d85091daa3a2c7be8f4b1f163d7401a851502da6114547878304be455478c41278d3a02ec00580070a12089c1319613051a04b47b48ecd1ed63d942f9804709d2224c0938cbf100604741048f5284ef0b9c2a14209869216442a787492f52124c3a983f0825b089c131869d0176002c1048129034204b4125c509168612b459e4209ac260a3413180450016049c0d08208844f1a7405d800b098e0aa40798e6f1d0e3a2c0d084e9024d04b63988f7c824f2cfc0f98b54820705b41ce8a98801700140008103024e04b4005420185820282005c00b046608ec77b4127801608cc11d8ef7001608fc11e823b000e001400081e30a16143c0938ecb1ebe3d7473e8f5b03420b9c022961301763d642748b6904f600ac077805d1d55049e005823f047a08ec00280011cfa3d4c15c96131eb5040e005823b055a3d74146800b047a08cc11d82311dee561c73e400b801600140008103024e0ab478c81d98cba2092093c1030a1212fc00581d91e32040c0f38ec3006a001c78d823106923c542f984e9008e224c4138787259e0d9c78e81a1070203bc5aa8f0d1d4a03cc0fe8127058a39d20ecc103000a0004096c2bd0141040e0058ef1048e3c3a023c64f25f9002e1188007000a0004096804700165ba4312808d19d6040c12382491cfa3d740ec80ef1d790766284959d069217d443e864f0f761dbc33884e91eb1040e11896e9020502360f1850d0a160232005c04703b2002c78041d9848e092c7ad4153818e0e32039c2eb16c9011e0968231000a00040f1850903b207ec0a9807307fa018413b82ff045a09ecc1f92a70c1a08047b48f6f1eca0ab402342018a1a153c2a8967b077101ce0a98005000207640fd8231044e08047408e8b1d1e))) (q (ReplayFast.packedGroup 6 0x1c9c16093932c624a2430585e90c4e5ada16ec2b9036606b421c84830b1604a4160856727a50b065ce843f165504a62cb81630252072a15cc1b3090610c439282c1089210fc17b84390e4a1c9c2c582dd023623ac4768ae7155e159c15c939285bb107c17142c18e4a0b7417a82c105ef5b6417b42c1890606cc20f843105820f5c88e42f7836606b43788439083e1c942c5813f2f12159c17b89632c5d0bde09f848308620ee40af813b2aa2010c35782bd07aa0f641eb8a9085eb10e42cb81ad02c6072c20f848308621c9409496d905c7122c88741298de204a216ec1b30222046c16084390b2e06b40b181cb0de21c94081c1032d7d0b0621c87250e4e162c4698a6d14ee235421e85672726299c15cd2fb0d8e6274aa341b3835a1bc421c841f090610c4392858b03660ae416082dd05c6089c369912b05ea073c3ac8c6085eb04940e782eb8eb22cb2174d231090e482a171c725087206b437882b902b65dd424184310e4e16442b896452d7e4c7c0c4862b0bd20b8c363989085c70b8c38a42dd8e4a10e437882b902b61abc16e85710e2a0624171c99706c50b7639284390de20ae42c58227039e59fa160c725087206b437882b90b1610fc16a822705821adcbe642d58de2056cbba96452c5d0b0621f8725087206b437882b9083e120c218858b044e1b4c89582c1024a0b1e3ac8b9e85831d6470d42b982b608b6b6c83b8836706b421c841f090610c40d982b9045a11243ac8d59282632a41ea9176845b10e40d682b9036608b215cc725266a5b6498f422d8b2e522416041b38b2e06b4a44841f090610c4392858b087e06ccb6c9335044e1b4cb3f9188844f15ac97d41b3835a056c3788439077106b621c841f090610c439285970682089c0d69375045a06cc163942105710b1eb999176858b1adc35e8df2857b3fbc91885230da25a542ff8605245246c4915922d09a609444e5882c836708b42418431083e1c941a08439035a4dd411381b3039e0ae63ac8c2a836708b42418431083e1c941a08439035a4dd421e871b0b165ccc90b8f511eaa0fec1fc91ed0572159c97d8111036648c429186d12d2a181491491b1245a272c15e875917210af62d394090eb21e6456d881527ee138c03b8079096506ce2c5872525f604440d981e30682164435786b730f61494aa88b911a962b6c30787c1020e169c9fb9385043601c4310826a85735ccc20f86d30af21af4918422d890610c420f8725068210e40d69375087a1b9411682b9057a022c5b042bd883e065c15e86bd2322499c56942bd8dca022c6a442b9845a15c437287250e2e4dec389422d845a4e22153d4930f8108b62418431083e1c941a08439035a4dd4113822d054e078c47389172f12046c88b83f922190a9e2c584830862107c3928341044e06b421c9375045a0af413bc029002e129409d9646845b1b1c21c87250b164a1c0e7984b17fa253c4a68692835b089c21c87250b160a9c0d6928730964e24363822d039e2ff44a989510d2508b615381ad271209dc221822712c608b44a8940f134d08b6363843930961c949b941ad854e06b413b83c1044e1c941a0841f090610c42c8858b25f608b429284a5058a556caa882b906ae041c307862b27090b162c58525094a0f0421c841f057248c40f086b7312a30e2116c58b0e4a0a9c0d692fb04ee089c1a0841f090610c42cb94b10da25a542ff822d05831d6461c422d8872092c1e082b90582006c0098a9d04590b0609d800f008609b411642b9a42e0e848e942a7844e0a9c5908c370d7a30d4618993518650a9e13b844307821c941a08439083e120c21885970b160a9c0e28157027e4a1c36991a9242d0a9e1e0841f090610c40e7813f054e2e74573811b22390a9e09f841f090610c435e93a714a62abc092912b281e1b4a0d6c27707821c941a0841f090610c40d683a1242d06b62a5859708720a9c0e58483083e09dc1e084310a9210e43a781ad23a50a9e2a4988884ef2e1424184310872089c60f8277159e046c1eb841f054e04fc88e42a7854e273c4e8872505720af6363937330950ae63ac8dcc854f120c2188277159e0f5c4e789d1083e58bc6e686b7246109de2cb824b82ae073c0e24227888a10fc4e789d108721d64b1798868423162c104c56d27a508063e0860d2fc107ee2c593a083e3120c9e941d78ada1c5a0d0c2e105da47b4c0d90da82df15c40a9c559281504b68e382f9241104a61df810392065ada074c2cd01c3229c05040c787aa0c9c8fc40bb83ee02fc16640a9a84e14cc3ab4073887a0c849004059884a10445ba40478ae21e6a01cc3c1082200d61969216804b17d4951867080170c14c0740078e3e065c4338406800b009401a80ab008e24c402380050002001c248848b1ec65b7c163400786920014000800b006a009401c805903d21ecc3ef81d7251603bc01280390692002c01a805903d21ecc3ef8007000a000475e8919065203840a9812c808f00d400280010402011c003800b00b2001400081e30a1a142c28480730d3e1914324863f0d9e17a4959864d2b5e13a43968f8080e7011c1a4800b004a00e401a805903d21eec43980071f12028421780731f0617c430a86350e0e3d72039c0350692002c012803900b207a43d987df000e3e2448c8f7500e602ec19440739f1216442a787490a1a) (q (ReplayFast.packedGroup 6 0xb948ec410d98362a6c6da406b8eb201aa057c43d08863602035c0730122016424184310e4e02bc16c806b1b1a493c22192270e8e48bc0d091f880d702bc039809100b2120c218858b0ada04349e9813500d60c845638ac52c2e2b0a09ac3211b12361cb0b8d8480d7162c943856d08860f2c03581350382436a09ac58b0ada4a1c37285913096438c0de92c10aad01ae372922705b21c941a085910e8e06fc03591d305f24774911410d80e602445b98a4f079605345278b7d29222de2057c0910906162c0578b8116be15b409a40af821a02ba0d6d2e32e5e303a086c56d0122120c2c5810d155604d6a0793d2821b15b42c58073012201640f8940f1a6634c469c8d37032e0f2c0a689da815f01cc0488059090610c46c6924f1b322b2c69f843b029a0bdcc84847531ae36fa039c09100b2120c21886f1021a02bc239875900e6022c69f407380e63662057c10d012202bc3ac8b80815f06b409a810d012201643ac8c1b015e1e9c0da80d51b7502be2d387250b164c8c9c08111015e2b2cbff82b91b7d02be2d393232702044438d8197101627144e487250b16089c6df85032e2a34fc2068db51b7602bc6d641ad821a02440d941358de2024421c81ad011604d20d9c7591b3106b6224843d181d04d65fd843f1a6504363788725021a612c09a95e32c8a4f8432f93c8826b04d437881630b2e072cc25856d2582435209ac48304210436241858b0e8e11cc0d98208820717ac32786352c1e1a0a035c62b00d5024604886e50e4a1c9c2c8810303ca1aac014810d03ae0b042b686210bd1040e04882c1040e08b42418431020606b404881350dca1c943938591054e04fcbc48569262617a438b89770c425394b70815f08e204ec0088049051603a2153c6e50e4a1c9c2c582a706aa569c36b83d507ae15a438b82e385c6192446b42e38e4a1562153c1df0bd20a9c4bb8200854f1c4459886250775081e2418431020606b404881350e4a162c2ea8029002e129409d8206845b120c2188103035a024409a87250b1605f411685d5002e1294103d7e106aa5064103422d890610c408181ad012204d40be86e50e4a0b0415381df06aa08b44b842c78bfe1c5a160c6e503ae17fc9c442a7890610c408181ad012204d40be86e50e4a1c9c2c581d70ada4e24a49822d203a1b5a0bec6e50e4a1c9c2c8858b027e5e242b4827726261b1c2f487170c4253940df852e826b1b9420f85970b2a16442c58571026a0a9c0be93c92b6a597c93686210bfe4e1400e84ca854f1c943a381b306821b94393858b2c7256d42ff97e1094a08b40ef82a6845b569c1e083d50ab219244bd4135826a4484116923706d2489a116c7250e4e16442b8922706ca0d3c8db921d03be18341a086a72c8a056c31585e8826b1c94b6c921d244e0d441a69237236e5f64b7040918206107c24184310e4a024409a96d9243a489c1a8834d246e5a548db4135835a1d6409a82c10122040c20f848308621c942c5822722421b4c092923705ea0b8a09ac0910eb2040c20f848308621c942c58135058e48dc15c86d2826b02442418431083e040c3ac82f7026a058c378872504590bde9279226858f1c94393858b0d5e1af43969235058e4e4cb2c85672ece5e2425282dda6e2551a163c13f18e263745884135b1ae1b4c91b86bd18e20bdcb3f40918eb2040c20f848305ba0b1c3968091026a635c5e38c6105ef4c9458841358d5e10c439284730682493cc3d9217245a18241ae911d027e013c25e9658812306b40e781ad0eb20b04163872d05ba1d143a38103083e120c21887250e4e16442b7813505ee48b4048922e85ef06b43ac82c1058e0b74392858b044e318417ace5d13162382048d6d9030205f4c3d8fef2cf2077c02797df2a2e1824b6e96cb23da42042f4828d046202443158a1923a504d62b786af0b160f541b4835103f627d44f98e1b19524e0c09a96592d06535417a42c78e4a0b1c36885ff0c0a0bd63a3869e85d3635c09f42c7890610c416342e3839e3182163c41f058d0b7620f84830862144435e86d3058f48c4249920a85832e7c0e78b2d17865c945de41fba812545420241ad890610c40d681fb0b2e522420f858b0eb24e84241924f22ed07ee3ac84830862040c0d682c1058e107c0fd8a7919f204fc17142c78eb24c94163987503f633e458842c783f62ba2160c1ad058e06b43ac8b2d19f22f0c5da8bbd0bba2f1a0d9d5e32c8a63ea0d6c58b250d040e0d6810319f106b62cb81ad020652240d9841f090610c42c5813f05820b7494386d285830b041718a77087e2b9a171c11b21f50b7620f86bd225604940908a53087e291a081c1ad0de210e408181632eea0b741dc86ab005258ba16ec439035a1bc408181630e4a08b4392858b057206b420f848308621b4c171868f05ba0ba2171c4392d6d0b7635b86bd2f9a10f46bd42b98ace4bea094d6b702c6165c0e586f12cd604fa081c1ad0206120c4d0841f08620ae42b386d302520ba215cc4830366162c9e941298d6e59fc21f97cc820706cc0d68439083e120c2c581030a221af415c82dd0252082216ec1b30906075420f81030d7a1aac08681ad0de2144415c843924b215b486a92c12d6d0ae624184310da60ba2081c2dd0d5610e40d682b903ca1c94b6c8029021a0b8c92c86f102050b8e37884390e4a) (ReplayFast.packedGroup 6 0x5a54b6b4209886201b4094841b032e01ac392871b0b160824113806d0252106c0cb85a700d60ccc1988af11c6a426c71143339c4238bc84d8aee866316ac218806d0252106c0cb85a70e4a1c6c05a93d509ba1e643cf89cd102a210c33c8ee709e20754396899b1eda0d0419842278b4e36945608da11b3a4eb42d58da305720444a318d9f034e137403c87991cfe2052104c41b0b4e162c63d82091b3e3684a5a8c108413162c2b78c7b0836065c2d387250e36082461e8c41187e46442d584dd016a4f546218799044e609c40a96d906635a5477c8f41069a3d42104c41b032e4d64104822d8836169c05a94b5313e3754b8a8d6084131c942c8858b1c42374c8c886f102b638b44c782272db20eea094c06d0b4e01ac2c582091b2210a46fd812918f630bca5a8df882530824035806d1b2208b46ff8dfb0b56162c6fb84c50ac210a42d3872515be046c84283df185e01e4c1593f702e237f42bf878d05721bd46e2847302510bde08d807927c508b6035820913ca1c944f1855902e9082603683310852169c2c582092a5a60b41168351066508b6104858b2fa601f4116982d2a5a1b94198806d02360de499282f705f10de65ff8c1f186230d4619814d107601e406b8367a696552a1aec56905790a9e35e9320841301b419884290b4e0a9c0b4811b04120f7c84285652a5a30c461a80790b5613149fb81710afe160c3c686f525de307c25484f6854f10a42d39865054e0d4657294b515c506b6393858b08d61a3c0d643338e4a254c4a8816f14d90cc62c58331305a2afa198c33100da0ccc6cb87250b1654b415c8c0f1b2a04445f58d9286670cc46cc806d0d6a54b49b38c0e866326d44d9806d0e4a1b942ac95b5157e0cc46cb952d30ae264460743318dca26cc39289b532010be621c962e85ef064447588610f3233744f642f5892e58ba15ec1350d8e1c3a0bec58b18f64a1cb17847302f90a9ea968a6c84132ba4a968c39032205244308799252606c406a8e16840f22d468b4073ae2a5a0c115406d80da01cc2c5952d305a291c5278a53040e297c116935914a1081e039806d0b1660b45298a4f2a5a291ca8f8a512f3219e4b8a8a4d14ae296c93c86d910a21ebca6b406d80d62ddc1038bab0d6e2e5420a807314aa10c4392858b00da0d0435596d90036008411386d32e2a4e8463d80eb16ca21e406990ec80db01ac218807314aa2ddc5ca82070ade249449087250e4e16442c582a7065a2e1c0ad806d041218842f485ff0c060d5a104cb7717561adc5ca8415086248f436996950a22089c8dd93a103020d3415e406d80d601cc52a8b77172a162c3938725040e0a9c1968b870b22590c0ad86f117561adc20a8925124210c498f83bb08e211cc315806d16ca2c8c2f4822b2742257c42481f706ae1b4c288822703020822153cb7717561adc5ca84150862489436986d10a2215ac11381352742060490f82098e0e0af2103c06b00e6295449289210e4a05ba0f8c6e50e4a0d04c48810d31f501ce035820700e607c42188b95082a249449086e502d21c94393856d0e2e2e8ca498b3b01120f6cc87420783e201cc37281690e4a162c1048207082a0a9c1a082f508da4a1c2b68497320a1c5c01a89170ab100d61e2803485eb01ccc258073058f1b942b69930854f01cc116c46700121c94a41962f0582478c36b4207923624745b18207170a0846233962e840f54b459094490f56213c1034209afa601ca0f8c0730ada245448986e50e4a63fa039c06b0e4a162c0398b75122624545bb8b812a5a2c7410486f108ce5e640f883e72d7e2cd43148217270a2d7c22a82110da62dfc35a87072d06490a108cb5f163a159c09a80e701a61c1c87741f180d601cc0f88b76841301cc0358b7717022dcc1e981f1aa5a2c745bc8a7d16f901ce039952d03e208245cf8b9d16420f7cb9d420983e21b4c0b4813f041208440de8b2a84230f7c0a49519176629f45e0420983e22f1c5968d1110a64a4c5228bc283e31c6c0f88b9f165a06645de85b3178507c6039858b0e4a0ae408886b707be07c45908b27164a2ca403c84c502e21e343c792ef0fde4ddc7d186792f322c7a0f8c58b0e4a0ae408883df0aca4ef43c692ef252605240f881b10332081e5cc8b9729962e6a0f8c58b0e4a0ae408883df0aca4ef43c6929303e24d64b4f8a45171a5c545b541f181aa2e6a039c16900d61c942c5843117562e542b283df082a01cc15c81112db2081c37881f116460664104851d08aa022c5b2420988721472103c035170d01ce0b4813f00e608060908ba883e311cc392858b02520ae20dec3df02421ae488f41b3858e1e6a0d6d54703435d9c34f81358c0217fc292410d8b2e162c2b493130e2e187c330410786ca46b2057c1970b4a27343cc93b68123173c2c8858b2aa2006c08394cc80e71b4c2188cd3225501ae2c5806b18f602bc03580910eb201cc4a4894b17f6068460d4073812201cc0d6806b00b2120c218810d16ea2df4b928b7a821b1c941a085a7021a495498e87a7022206442b7880b26461d6403e813483431a3cc7d41358b4e1c9438d858b2ab24f5405089bb1b6a364cb808c792fb20802086cd891316361a057c09100e602bc16c806b00b2120c21885910b161d642b793a1039e11dc09a810d170104d616c80e721c60b64bec96d52402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106cb0241298d9a4e0a048c7250e4e1a4caa34075a00a1cb48004073b09245ba036c1e103c60c4a01ac7250e4e0b7200bc06b2a5a01ac0be806d02521c9403981ad002e5f4c03e80910ad200d40b2953d00ea25240a940758836065c2d3871b0b160b54a67926b0f4e0444991880b116e4e0c0d484070d5e02ac13787370cd60a8403a416580fa1c944718152806b005c048856900d65f4c03e807302fa01b4094841b032e08242c580170dca01ac048835d00fa06b43928073068201b4094841b054e00d42b4807d0e4a25340a9409180d6005cbe981ad0e4a01cc1a0817d00da04a420d8197027e02440b2811b222e0cb417c932510c211543ce8d49267e34420b2c41b05c629dc5358125140503663cc85353149024600b807302fa01ac094806d01225f4c03e872511c6156453482d515562af40cb81bf0f4e202cc308351152d024603580172fa601f40d6807300da04a420d81970b4e1c9438d809105aa5f5c93593f3138234f43d385592646202c0d4840730c202ac1378ce505a619d436b9856812301f40cb87251292059460c401780e605f4094806d002e04fc0484017835a1c94039834102fa01b409481970b160ae400b81110662089c061940930061e643ce92930f2206940df953d040e303406c8c1a840f343cbd781b0837f29a46878abc834b50243cf8843034a06fc9ac8ad7153227fc56a41bf94ea29cc4ff8a64834b50243cf88430f3a1e440d281bf065a03648258bf6837f2fa461389ff18490696a04879925de4a4c84281a5029260749468de0835b10d410381bf002f162c0be801700d61c942b382b92ab609dc0d68331044e5d0cb7c40178052005c252852a84ef162c392817d0da255442928013097906fe103806b086a1c94039834102fa04a4036871b0b161b94be9835d04ee15a40df8153004e077c0f188e32aa21abc4a4841b032e169c16a96150f4e4c8c45b81a90e6e02ac33582d0837f5f4c20d81970e4a06fc10482a7afa6046c0d2932508721154c2589a326e506febe986e50e4a1c5c2ac8649037e2532104c2092815081e03584350e4a01cc1a0817d00da04a420d81970b4e1c6c09f80912fa601f416282a706b629dc5358a6704120494196844f031a44644048747040d0d6e20d81970236338417ccc290d7a499a153d7d308360b8c08d81a5264a11541538d4885c75f4c20d85a726b22b64556812502dd0826392871b0ab20b8c46f88e707860cb410442c5afa601f40cb8725058a0b5417c88e3157a2aac2ac83518e22054439286d70cea1a7c33c8ac72a3a2b0a17cd7d305aa01f439281970e365854beb87a713824c8c40585590352101c055826f0e225bdc36b42d588a2115469842c580fa065c3928949183229a40b2c5590e221abc93340918da602440b28c0d183229a460d83d30d6a047488f4165883605941628d8d1b7e1144beb42c58836065c9d68d8b1a1e1ea43c895231b5505960cb8acb15922af42ae81510dba2b0c563815faaaa3422048c41b0e4a0d04369809106b6079c0af82c502ca1adca8f88e915b204943fa83dd0e0e5a0c89742c58836065c08d9085034a37cc162926682cb2b6c588832d024a1af488d415f8da659fc0af8a7914ee1fcc535415f8236446c88f83df2a8502460ef835b012101ce0358467001201ca048c8e3138e252485789c080e701acbcc868b2e2a01f423386f10e4a162c9b980730a9605940d9809125f61b4c16a806b2f321c949b9846709325a0c21a867503ee5b9c308409180d65e64392807d26e61bc4039854b0366057c0be858b027e024409d81352d2a010c136806b2f321c94b8a86f100e60594345846705ab08acb5f407380fa01ac23386f10e4a644c378806b08ce1c94b5f979926e61a2cb8a817d0036004c115807309322a740fb8434857b034c828422d82360f6cc754209889e08341d141bf927e473c4a3417d8b1660b4035416f832e4c6ca6b410d8ae26482035c16f0412043403681290836065c035871b0b1631ec0df817d26b2063461f880f03e31e849ea417daf3e05f4610822d1ba506fe0358129041204340b7843905aa06fcbcf89d52c5d06fe21c858b18f64d644aa89572c5d05f6b22817c82df01ac104816f021905f60f898fb0e8e4c7a0b7c725136e26e40b7410d80d605f40868d83136e26e456082090dca01b4094841b032e162c2b689bf1b460d74392858b27a64dcc4cd410d841210c403681290836065c03587250e4e043408d88610f3a4cfc68881bf057a260417c85e903be5e2488b911d069a441217cc56d32410af61608208837f079419586ab03f600a417c410d80da04a420d819700d60434579919115d90436c6b806b11de23c4104858b021a4a1a0bec209086201b4094841b00d61c941cc834102fa0cb49ac81bf14de0af409f8af3024a445a15ec58b250e15b43728725057a2bc41a881c108ea436406b8ab086a323bc478984b243a1a4c2278ab0837f065c08d83c510c21e743f893890d5e3e8a086c7250e4e162c2b486e5057a17a42c8810d037e4f1a0bec06b15820824372806d0252106c0cb856d02fa368c9e5926682fb08242c5928700d626dc4dc81d51b4205f46cf41bf837e612a0bec06d0252106c0cb93d50f3e210c05a858b0ada1b9415e87253152609c255817d2fc10cce092811b15e50cc60089452844f) (ReplayFast.packedGroup 6 0x27fc33d867f22a220543a0866d0a6e141420392c32865032e35483d50d62187c37e84830dee1d6c466841b07aa4f543cc879d25261e441088c63147e290c0a49443019e032c7268113107508461ea841b27aa1e64949871f00fa1c0c3558a3104211c0e9ea87990b4a137445289cd22a2259c33c866b02021a7a358c6b115cd187e30f86fd94ee262c585461f8c3e318c4c58e5e8c3f106c9ea8799252602d438f86fd0d56316cb8a861e8dfb4f543ce88650f32169426e88a5139a454463086790cd61cb4bcc869f2f2a30a237cc4c501b633da36fcdcb1c0e1b56aa48e148d7f10bc06146b1816a1aa42d28c371c2a137445298df30521cac2ba46ab9bda343c62d46a98322065c61b46a798c637d4bc88d7c8d434eaca7e88b28d2b005c9884693832e5e1a344c41b0b4e065cc1898608ce35564050466982a21b7455141c78eda071a330c7110dc61b5a32fc0d5098a5342328cdc11bea39342b19476806b00d4b32464f83464da407f45ed88ca00242f64637afe6154a317c45308b230a20e4c15d292a07221bcd89106f1189e008828a8c3f627c6bb43b7a7c219242b89921076d1876079915e8c37065c854461788e600d49ed4613889e618a2fec0170aa504664b3896b2509044e08c81128bef052422494ce8beb30a4a138c1887ab0f5462a85f518f6163471f8e510bee38b43aa87591cb261cc72b45f787aa31540e78157038603242fb8de72a5a0e6c72c8e0f0d021b844d598968beb0f5462a8b050bea38b4a9681d11cb21c743a98e3f1cae4a1c2c68e5126c6379c37099171ae2035c340845d13561d0a2fac3d518aa287c50e87550eb2396472b88110eaa39641ea8c550eb2395c707940f1ae210f4190856d1776103c50f8a1d1bce0f2c24a85fd0be9183e23198ca87ab183c5828bbb07aa38b43098e570322074c9d0859b25b2379c72881511a121e9c991895b1a3e595c6d993591c1d184e3078b0507aa38b40e993a10b161d4c72c9311179a38fc7288de71ae215840a894490dba5552308c71f2e01183e7288e3f01aa05242d7856300f21314a26860f1cae61bc678460f8292158c03c938d0c6203542b6871717761b6caaa94428c0302cc80f45fd865a10ec68c881687ab1d5472c83d5160a17f45dd45f5a7f636ca1eac5f50eb2395c5dd8191143e2874bec92851ca232fc6d983ef01aa109419383d5087252ca2fec5fd087e383a2fed3251b66287c50e87591cae17e62b693fa8bef287c50e85ed1c5a17ac2fac7551cb117b60e7856f295249d402196688bd7073ca0b8c7a8bcb3b9c777842f0da5172e2178ee68b8b0c2c94d43b38b9217121d8c3b10766263a2e4c78b0a59171eaae947c8b8b557467396ad2f09170e2eb96fb058917062b781cf02ae06122dec5bd123610944f145bd8822106c490459580b216522ddc04b30210cce1eb95a684030ccc1008a548b67109c2cacd9108362dda2c9c2db05be430a2c7d0251f2e05b48374579a3ce41dc14e92048aa3480c83a829d23c9153614982a923e10a5e2978312851f0a3c2a68297054645222a6d135052244ca147d13b229e0a3c8b042b181420a7e45482b1053e0a44155919c853f469c14f9194856322a445782b12d010a5614a80a08a97152c2a6906f0556421a2a6c2b5055247f22a5d1f921020ab49164543813a0a2229ac14913be214c24c92930bc914ce2ce8ce28a5f01f4346413d802a009c09e82188a5716acb8242959f220a5429582931f3d14ae14a91f3055241aa14ac2ab055a0a54831452385ca470a28ec01b001e0502289c1250b425934639450ba2a6144c28591688a27454c8ab450b851e44fa280c501120244fc15290408a0344d4bc0903489ef34f45af811d15550a66774829889cf0a0cc0780a503851396092811b1625138e14282830ba22672159c9990a490a6e22c97d685330a6414d82b319a90a6e824829b20b9133622c8d4083371c840cc845903362fb2263c6af0f3512de310864a896712cc82682491f3112ce12382531f2512a6010801301791296008956a8923056cc36448f83325d5468744878c1a5212083c487020e4462243c34d069e441a242c3df02361594821447d89ba26f2238c5cf28a111b60c381552bbd119e0cb8a0e881b01e45ec43fd8c5657b21fdc02120bd01ce6a9984900e60fd48a543f9aafe163463d43ef8dca005c3a543ed87da093412991a487db47ec12491b287d3228c92643e5839a055cc0a942087c71d4c65543dd885e61aa1d1c8b50e6d0e861a098090d524f221cfd81f17cd0e6e3b6957e87270444bd642999dd2469c8f4829920f10e4605a87a1108a51749ea42c181a6035c59482c10eb23172160c0d701a6065c20782c127aa314a160c6e501ae034c2b7843d12c2120c03e82d90f322024202832b058258bc9c493fb08ee332cbf48379931e0eea1add3cf09290d461a8841d08162e7a1a8cb81081e366217cd887185610ec61c42e387822692085c13f02160e3a16ecbfd140e0b74227845b185d0b76bd58c2085ab2cdc1f18b90858b59649949392854f073cb2042a1883a04949e08277a4e24b92104c56310661e44a3984d6840f0c2402e81ac837f0e04b5641ad814603920d2c1a5150e4a4454841a5834a32541e98cb4834b0f2c9488c9e82fb17c4128924682cb35ec6b68d6516de2ae4c538d5882a7)) (q (ReplayFast.packedGroup 6 0xbca244c5a10a0630e462e8c5703f7065c0eec71f02cb16ac6aa414b895a313a0a3c5cf0c8a5fda040c7651b9a110c6ac406b82660202019c03d0ee61dbc01e851100660d4437e87750f321e74949933f13be01ac3c1965a80d700cc3b7848300d65c5a019c76f007a5c5401985a10a0610943ba879925261e0c61c8c5d032e1c7c2d5881509ba315a019c03d0ede5c544cd867927b611cc0b18597039603240a3871b069204743788399006612241dc832b03f5051e36c8d588067109408e855f09061684288850302ca1b640cb93f10a3264249f4843d24ce1e64250853d028e052c01981fb0d66202440a81dd066a101c04b88768db3382470b83210db24f34bce4783b18a17dc6ac4775823a16849f881a7032230e23b7c76f007a1dce5748197161a16ac2d08503084a1c7c6aa8b068edf04742af803d0ede37346f48de1032e0bca3b7c11d0abe05341e5950d32121e3c7088e090c764b92245c48b092612248b1448ba2be122c8bc476b824a13da3b2c43d0876352a3b1c6f108e658fa096c12d21a11c163a7874d0aaa60d2316c62d014100f601e87048ebf2f44644821119151d760208723a35e02fa01ec4830a2261cc391806b0aa61a1c372803d2ebd1c8e03e86e5250a56d4011801503be078c391475781ae5ff21bcc2cf0b760b4a01ed5b5279215c40ad95e3007a0de23a8c01b02aa5332381c70322ed1d1616796f505a50ac616782b08e6b578cb2292848e4702fc34e838385320e0a382c705090601ac38cc2c70aa51c162b686e509061c140d793d30b161d2c21c871911a25492382c7050e3301f42b6938928164fec357863111f623dc86688f28e0b1c6435487048e3301f42b686e509061bec9c493fb0e0a1abc2de940f13be499c42e8197103e25f44d38c69139d1c1603e856d0dca1bec9fd8959127e516c4ae47038926458206cc1912782036494146fd890601ac9ed46f580e22fca36fc81718d11b56241841d0b291afe2c681c28d6306442d081a72ee24cca355c0d70876103c36c884b10a2202c40f87db080a12541ce82fc8d5315b4336c6e502c611cc8fa97752c5d19460c8814926363422317c47508cb31ec2c6824a86cf11941b3862f1c3635ec72e840f032e0c8406b83d527aa4da4637462f8eb2119229bc43d08963872232c36708ca032c6b18dfd15e6310cb4f81910b5e169c38f8e3301b60f543d5884f0f5e13742c3853709f1187e06b853888cb032c23283671ac638e4579861f1bae058c23986f113364f6c2c885972912072c96085b70aad187e71980d71c4a14e62d585652a4613143c692ef2aa61bd21b3c3670c3e14e458897151be60f2c0a68e1b081e065c72589db07a9187e1b385390bdb1d5473145398eb20d9e0658af31c7211941b380cb1bfa2bcc62181971c66169c38f88a507a90d9eb8a8dd708ea4f9c38c85970aaa072c71280c907aa01e41b3952288cb032c44f442181ae1b621fcc42101410f960dd8598831b1e5c41b40cb8a7206342f68b2b01962e7449a893307ca11949c38bc9171e1b8439083f88a7306345e38b9d0e3e14e45c786dd07f3032c0c685ed16560f54a968bc92c1a0fe45d9876d24fe2f022f6c18d07aa2e742f68b8f17662f0406a94cb28c2601a2f6c18d173a17b406583b783a60eda2f6c18d178e14e45c781510dba2eccbd18bc08a7306345e380cb0ea6619c5e444138c9207ccbfb41cdaabe0b3a0acc159031506360e683d5019606344f8952d0bda0fe470e8e071b961db438e86d4839b032c0c681cd02ae14e499584130086645c943858d03860e7c02e808710d6506229cc0cb031a07340ab952d274216340e1856f07aa14e468180b52b42062c1cf956100ba595c0d680a10c2709c418d905c8c1f55842e04539839a0b641cd858d274106361ea818d186e262c70a418d8d5214e438f83d50196074c3078c6318b616b43a984dd18c24b643178c29093e0f5405a85a516a21e644048815031a3a4435f8c188c1f106c05a989f1316044c72f860f07d237b229cc0cb03a615bc2dc858b07aa4c44c5f80e7016a169420d871f0226627c6268c5b185216ac26e80d7089e511c425880b10c6184c0c68ead014210bc60c4113980e637c6bb40cb87aa032c2d18bc107aa032c30f81d1176654b45e48b9d0e42044c5b684570b5a137406b954924fe511c5c7853910964d8c0c788628227044c30fc0cb173a032c59581990e3e0f542d18a5d114a2f022f2c57517e5172e04c954d01c515d600798ac842302d42d284dd305215d2089c1d1322d033e05080c309ce09c481940cb81960744a9683d5019e387438e87531c364a1c2c693630dbe260a067c1d12a5a0f5438f80cf16262bf43a98b11250e1634585936315b255244c140cf8e3e106c0cb81d107aa169408980cf250e163405a93d526c61e643cf88090efa08446f68e4508a601e420380f72af60b7c4c142118b5a074426e89cd102a1d043408992819f1d4c0cb83d5147228ec0678e5c82271c7c20d819703a254b42d28e5f0b56137408992870b1a4f548a893630f3219bc32888150b960282089c1d12a5a397c26e85ab0e3e106c0cb85a527aa45443cc866f0e5a20542f280a081971aa41ea80cb0d620f5437e841b07aa4f543cc929317da25944b48c5b019f106c9ea879f10861e6497788090e3a16b42d284dd139a) (q (ReplayFast.packedGroup 6 0x1b2c0ee81392725092e3728475262a0fba054c00d084a169c1ea80b5049602a435489a10eaa35f45898e1d096a332429b819707c20d6a054c3d5084a120c3aa837708620cbc2fe867901510cbe09f848308f237041fc84e5224102a60548b0b09f62ada054c0b50b4e0cbc0cb871f16a21e643ce87f7139a1e446dc80a91bd90dde2b6837700fa0e8447f93fa874301f41ea80b50b4e15b41978b510f3a1e441d089dd27f50e860cb83d5016a0f2c0a6843b06b64e6c1908d6a865f38546e58d5701ae0f2c1908443065d092e2d38425281e0e840b189a108de0ef43aa8b131c3a37041258cc8877b2684374856d0e260ee41de8cb901120df4740898e8743503c1bbc3d5016a1d546fa8b131c3a0f2c0a68b510f3a1e449cd8e4c8543073c67c4195928a0a84058c5a7084a02c47218daf1c9202d41eb982703461abc3ce879f0fe21e44421837702e262a44ff8077105902c603c898d0ac601e46db8a2d145239541eb84c502e24fdc3c6878f0f26160c0ca819325de4c8c41a94470346135c26c80d1016217bcc5842a18222046cb188daf1b6e36f425582a085c701dc03c8cbd1342378a150c0b500f2158c9ff425b8d021d5a0fdc6cb03f5092e0cb822c83f704dc39f930123d61c42054c43b015107760b186e90a79053e6048c57255a3172091d8632a2a1a4a019c5a103b9003600684250066168428184830eaa045e70f8cd103f6398206cc55b27b902b62d594a6812f112c2268c08807b06440cb8c38804b3724a4e8de4801b1d5401e824b0066003420780251342011c9f086af0c621e140cb8097087e03646d78c9131e236da04bcc1d18b20a846284025881e0e84012862b03221dd2012c48308f630ec60e82e31859003601e8033049615c4c9084250eca1e0c4d0815b008e1abc9f086310f0a1ac4088818900e2045c09196452bc61ba4ae085a10a22140c00680252e4a3922012c5a130f1003638f843f0c9a06442d78425145a28a4661802516a21e644048815001a025c2034025864e28a4516871f0c9a1abc0c88425069202ac05980ad1a4619cc00687c9116a1cdc012825b04160eec7e4837d05ad00362d79293102a4d5cbea814f01aa00323c2ccab1c1663c47094783884a54143c187850dfa1e1e92a9293102e10dc51a8cc28f0b168437d94190d5e1b243c280b516a21e643ce9293267e49546718de28f0b1b8c3248deb145e28acad2938f1a46104c33997f08f07373c21b8e128ecb30ec62c8c51032e02d49ea87650f3e2f8c3be870a883b363c64897bb083a35023bfc69d12851dd66f58de30542363a315d63b0c551bf60c88ca11bd6378c37e93d48ee74e3cae0476f888a37ac3b5d8df1be11d9662c8c51095a156ca0c86af298e317a381c6e70dc6406225cd4af2f6612e236ac0b504ed0fe61fc8dcf087a353225ac3270642321a1fcc4430876356a125c03d0906073c12584310daa1c0a188c48305b20c2c1888305086245148c39161229e12d430c83270ca6350c341424b82ae073c63d858d0386092c96c8571054e6484a35805d2ac257bca0c83890e060fe420983052d991c2e19386d88dfb0c9c9b486d8883b0f2410691d4807b00cc01e8755084a107457546d980f655ea20ec41d0f3a4cfc58485a116021bf43858ce2807b00cc01e8755134215b437486d9279602d408e89df10ba1e8cc41403d80661d5408e84250eca1abca0c803d0db31b647094765b1e6499c0cb8dce8ec3049413bc27703451bf65498b09016a16842888b012d86156c03d93ff161d00f605a81a30f3a1e4499f803d25ca378a36cccc327d6390a355c5110ed519f61068f372daa471210fc21f077518ae21b8db6883b065c9f893d51611103e207841d1b35178617f82648a7b11bc1dc83bd067208849404519986212b461944c9b0fe3052244c56d02ae073c1538c7b28d6623c021858d292a070a1a8c8330a7d087e2ab862b30b5077699892e4807f087c133403d8abe1782019c1dd007a00fc1a88017006612240c884c927825c5c3cc851925265a4228cc03d30ea3562264d63b007a00fc1a898872a720362019c511007a077401f83510da6120c2188033039e1af48c441dd807a00fc1a885a10a0636640cb8dbb03ba36d2197c4950efe31ba13ac4c525de50ca02dc01727b500fe019803f0bd615bc0ad803d0b421094b8a84892f96064406797d50f4e1eac991877d27024f540888d7303120c8402d40cf9c2e637c708405b80e203f201fc425007a1684281803f1b9a065c38f8def02ca37a201fc03f00b600f421b848880b700f417c8739090616842818c571c2216bc0c89255263a1c7c3d387ab022e048c729848f10c64c8c40580d5012e195430d81a9080a0284197805b01ce11dc6b9832121a5016e06a8151144228941a482d904ea1f3c3ea87b50ec2016ca5983c9073a33040f481f3234642f4185918c80b7132443a80d501e6540c02d9305110500fe0198157039e31ec2c681c3019218bc01e8511007e02d40678d590642385cae88e08819f065c5a885192add00fe0ab81cf18f616340e180c90b1618bc5138a231c2235cc1908e531c821aac33c867d0e921bac37780cf203200fc6608c690efe539a01fc28d069207ccb73913522d2459401f8024819f35cc70880a10c72033a28cc0330ade00f41908d73030e35b408882f38ab6) (ReplayFast.packedGroup 6 0x306a036c0b1003a109404b8739020605e403680810796124c5838ab9161a585c57f408186ee065c00e8097010216a42b3839103964f54190879d1ada2ae43c890368723394c7208b07121e35ca1bbc01d012e02042d4856715d238446ac83cb06ed01b603e848319f2075423a868f00da02a20bcc01d012e10942d487390206120c67c81d50ace005c2189249249e4f9c90b8081244e070486d8179065a36d469f83778642072a0bcce1701ae3562081cde91b9a2b6c6f08def0b4e1c7c0cb93d500f2158c2d584dd0f321e743cf9151102a4bbc4e688330f221df429d966118d605e4abd80d70c2a0954081435b88ea0242054c4750d1e553c054870481f7007462b80fb1ca5072e05a85a5039612521a2d7cb02bb302406b8c5c826337a46f7898b1855045e1bd837d272503fe03c80fe812f003400e8117012e5c542f64117803a025c098815d2e2a02c600e836d022e333c00e800d0eaa2c5408d80b0822f007421284830eaa02d42d285a90ace387c58a8e611c9e045c0cb98270ac601e429d93ff316612ac1c48526865f5cdc0d1415d88de01f40b185a9039e5f8c0ae93b12d1a170ca4a431da79a630a098c5670b52025cb8a848319f2075400e803d084a033c1609089065e3904729831d02610cbe390843f012e0074c6f93d51c8e1e643cf9293101223043be97d526ae101c064854104de1d0c33c83450db20cba1a2c327065f0c5410b8cc4863b0444c2793fc8583315c4b6896f18ca313c62e85a527aa16b439084dd0f321e7c4e6881525de210c33f867b0a0a141cb3084af3151072e40c881d26460e44a3a81a2812f007400680971cae072c00e8097001a0d9c63080690bd9072e006801d012e10946bd819111465a4204bc01d0eaa025c6bf81cb029e30220e5c01d012e35cc6ac97251af1025e21280970eaa00740a781cb1cb5053e0b1814e8397058c0a78321003a3984b0b8e4e829f1bc423993db1336165cb3581ca812f169c3aa85a90ace142400e8483012e396c62b98d71c22590c0b78111309e151a04bc5670a12007424198d7064202d404b9643007a033c261929505825fac62e4097803a422404b814f03225f2c0da87a70f564c8c42793d51ae6390408c8e52829f00740a740cf819e30e2098d49d01aa13143d387ab2646213c9c0857709f104663408420822750fcaae82d0818f19cc9a096e4815304e4098949481230244348401d801a02a42b6801d018e14240fd891102261ba40ad898f077664843a892a882271d54212856d02321424089831d2daa07ec0c8848305c612d423f86fd083a1114c2a431d83f606dc21286fd088a1e1a08cc113032207ecbec84250ede03ac08c84370ed504666f58d7531a636da075d4990c92244436386c100fa16a40fd8cf90ada56b42b980eb2c61044e0fd856d084a044c08c82e318b2314462f84b52c2e302a171c0173265046607384832fb230b460e8c5f08fe302c22183c101ae4372089c1fb022606dc62c8c5118be2f8c05a807b064e1b643278779022220fc4c29630822701f42d481fb19f215b4bec8649293250644b985c70dc61b1cb6980eb8d1a060434f826d0e062662063c755003a03ac2b6885707aa1094063819127aa1e643cf92930efa5a4408c971502250466664870b1c99031e2b68857090604645ef8c190862031a075c755003a0f5421280eb18c6046417180170aa6301c62d867909f50b8e6318119036f005cbe440eb886e637c6f6401d8eaa0d14241856d31ae0d6c212801d10ae03ac5898d7d199211242fb831d07c21eb2075c56d09064f4c2c58718803b0d6c0c883450906635c1ea856d003a2c4c3538d7d1bea0ddcc7c87a71b824c8cbb69921082634b200ec39906b60d14241856d27a6162cc6b831107aa0b8c03e85530cf21a1c345801d03220cbc56c8afd156e1be4585401da6b600740f0802303c6277447f8a31135e03ac1e580db036e164c86343998ada10943cd8345090615b4c6b941927860dde3538d7d1bea332494986de86b70d14241856d27a6162cc6b83d512d6259c53b8c63180e109437285530e96316c33c86870d1610e426e93c326b630641eb811b06ee20641ad849510ae0c745ef437787aa4c8c05a81a286b730a460c83d710321e3c42587f9092a17d463b853105ca13fa1a2c7550ada0d1424193d30b165f24c6b8c63162615b442b8cc907c2052472693ef1c390d163aa84830ada4f4c2c597c931ae0f546318df5084a10da125c42504950cbe0c893f32fde1eac6d58bef1b710c462d283d485c710fc2228dca82330464631424b8b4e4c720fdc6cb166207ea0eed35b283102a600680a9039e33e424181dd30e6073c96c84792fce01f4c40989483bb10943aa8157039e4a1c2c681c3038a01f4c398a4109120c420cac80927bd02a6054800d09060774125819507321ba40b189a128724a2421884c30eaa022425a82e315762c24a3f8b0e85c7109405882e30222046c4d88db7016a3e6a0cac195049716a44b1856d0dca4c5c1ae80172786237436094fa83bb02a44b185a90a1200342b6824b03ba06562128483032a1d542d38add15d62c2458781970e3e02d4c1393d50b56137436598090f3220542188acd065a3d020cac7550b4e06520eec6e902c611bc0ee835d131e0b141df86c125f20d14009977883bb1ba40b1846f2eea)))) (q (q (ReplayFast.packedGroup 6 0x1d643a98c4691cb1ba4471d37f1311237606a88d911b9237ea82844691bb1ddcbce48d9ab661d04bd848d7a64650c246ac6af2c9123463a98b8291871d4c53d46718b4e1e9c9918670912306440a488909167047445941c783a2071a459c1a30f3a4cfc9d7481b8ea62cba21dc3cb029a10ec40d48b18ea6282244fc14d113d1f5600687d49047167c41140638ace4bb40318084880f1c842034715870e584c38a48af9c3638247088d271c2d018e02f8063251122a605a8df8913f157c08e991b03452276088811d0cce38ea44acdd3079e32ba449c55f023a05ca448c55f0a520474c8d488f93fa0034495488d988600345954883801a2c82440cc3d001a2c9243fcb8314c204fc0de487d81aa308243dd71f249d21de0b4888d079e376243ac55f023a646ca04486f832230ba435c45908ae300230ecfbd0c3a40e2223c4472bb2376a223c9ad088d21864308a7890cf116422f8b8490cb05240c885a1023a4de44bc486380f2313a223c4471841218658a845915d120b636e941490570cec1dc482996b62ef44ff8bc2904b1d6452f4819839e20623b4c59d317919fe3b4867f10dd208e2d183d4903f2e945098ba2903b22340d248198ade51aa40bc3670581204e03c8c508e8f173c3a34801832e45423a5c67501851d1e2ec86768d833f447d783591fd911e6286872508f21d2a355c21926b513de27b86ab0242293223cc747100105860f1847902c115a62b486c10e1d204600c94ea901f40a4846851521291cfe302984c846f08dc39f91c68eaf1d5c90291f904b23f8a403c25f0f130114b4b44af8f1212ba401c09d0576542a400c599014a49923b2c05704250bbe3b2916085cb017c96a402f85ca4af401742db85b60bba3bcd1c70ef23f623c1c801047a1e0a400cfe3048247e211bc73f046e46823ffc60d0e211fe682d908104823e6a3fac06703590d961a691ab069e44121a6c34d06ca445a127c24f23763f4412c91b0849f1fd4126824f1ffd1fd691582511fdd1fc6bf987488fdb5fcc3a647eb84e65adc3a785492da91fa62b383b28fcf2ef43a98bbe8fab1d643aa8bca846f08dc7f144af895e41c2313d6ad0c4e1d123e9ca6100f22eda3e8c1df0ee51f3e36093128f93577459d47c18f820c84b9c47c58bee5bfa3e1cb450ea62d1a3e0cb65063e2cea3dec1e30f790a1614682848f7b01f44ec80348a4727ac44842df80fa1a2c343824b26824e14286899485b70b7c86482db21890b7e16f85228ecb1d9485847b9938609b23dbc0452c451eb63488b1a8f2f1d645d242138c32084a032c0e300ca4b1a1f7c1cf07dd1e263c28f9b01de3ea23c3cbab0ea62eb214ac2d305291e1607880f320250f461e890da80cb0194071478384763fba3bcc25323a51dd67b78f650a2a3b323b7c7cb306d1dae09582e725791d960788fbe8eaf1d5c7ff825324551d5e12b82551fdd1cfe5fa824904663f6239ec9fb23091c2e17395c48dfb292403c8b3c8df318ec29946f388ea1a3c38240c1851a030236fc0d7174d1afe35f843d08962e8235fcb6308822dc21f7c15707dd1ac6576807b150d10362068a7100f6298a206c07708191aa635480d32be51aa662080d718011a9ea988a5e8d23034c06a8b6a8d1b2c9c59284ad1655052e62b814b18c1146628c8c368c9f2efc2568bb68c5703545d345f797561ad416045f594e629dc2568a708aef13742bb443f8bea38c421f8e128beb113422c8df88a17407c81e8515208914061c383852f090afe1c387670a160afc28045edac0630fa2cbcaf30d6a2bd22a3c56f0a8d164e6fe86b51bfd15de2d788630f4e212c9d1454782ae4fd22a0c00d016a30fa152c2a5227514f614684348a77174cc684537a6d203da298d8df1c65149e6cf84ad1b39147e33794c8810314240404507995e637c6584505b1be38d227fc3d3181913ee03c8077195913e608e86d489cb1c7438f8e1e839311bc0ab934f2d1a0722261c0b5195d088e3798222896b07dc05044af9fc603b4868421384265df43414495ab06423a244c69b0e911116a6a82d6886f07cc133442595a612b456a43118b420c42207d8df07a900262378009081d1086a2292e70b81107608e8032881f01f4c4a43f98cea07fcb2543ef8d7e31ea0e4c15708de07221e0d4872c610ef6a3189ee8743159c2d4943f017e0cc44d8439980f201ec54243918082282a1bbc04d017d05e6228817886db0644b4442f98226596a02cc41f00b106ce37481b282fb00c40be42cf8b4227da160c0cb1751092e3458687039701f42f441798e3e4ea2098c2e5252d044e37b936a8207169c4ad40fb8e7a336c0788e82819f16a42b382d7059e025e04e97428103492cba14039afca598200ed3c5096100363ac8039001a007404b83d51be60d9c2128e1b032e10dc9ea8c610f324bbc3aa8e630c5e39747258d7b00db137406b9446807333e404b801d084a01b40e7803d026200e409b96310956020421b93d514363172040c09719f201b40e7801d084a16a406780390a3e159c09b97790d5e04c417c8c571ca603ec2d3871f2f62028424788b504de1cdc3358112807300742128cf900da073c01e80cf0102025c2418039002e02c6375975e8103007404b8131058210dc1b64039890610c400e809719f201b40e78131084a033c2d4856706824bec088824b0072) (q (ReplayFast.packedGroup 6 0x156c3b446139026184c0f88861175a29844728b2f178a035448048e58b462f1426e88e490c3204c30981f10eaa29544308431172a25141608ba30bba2e9a430cb230a8e10c2023c04702b621841c4972692631abc8664901976e532c42887af0f025ddca738b9313422d1a472c1f107de31ec06485a9176e151ca238bc91706212c327855b0d7a515a470c5a3280e13aa0c6c563031a5daa45cc8d9115f20f44ff48638bda4ffc62048138c2607c42b684090862251440982c1175a140c2af85ad174601e42568861170e1b840a68d13174d218637487170e2620a631886af31d9204e3aa816917422f245db87d310262e4c0a683cb08764e6c193878f168e18eca0c86af0a65204e5e4864f02d215b437489a1142a2d1c04483e11fe51f9e3b493ff058212ac8ff478782d201dc37e46719b5230546d888e51b0d151e1f78547103201741c494192bdd184e5d28755177d147e05c851e8b0302b4285c83d24dd13963379114890b19e497a41bd827e1b4c0de43df895a047416792710af50afe26292aa83e310243c381f12cce33e40e882bf07be121401e85a709ca142c05a93d50f324a4c2c098df161a39845f68e168b0329e41de83a110c6317473480ac8a17396c5838c571c2264346da448587be0afc3c381f119f20744b338409085e00f42d384e50ce212149ea879f0f46210c45f80a10cde1f9a242ce5b160e315c5f68e1087bf0afc3c381f119f20744b3384090a161d4c2c080b507be637c6de8485161d0f7e53d8c1d07be204cc5a45819b6e2c248428c588a170afc3c381f119f20744b338409085e169c28580b50ea60284337861302061e7c3d18843117e16043f3d8c12e121cda309cc3b1002137462f450b8ea62c2462c8e430afa395215fc78703e233e40e89667057e297c5e58bbd165a1c742d18613173d0e965258b1916ae15f45a942bf8f0e07c467c81d12cce1d4c5308b2f178a15f45db41f18f0e10240f888230fce032c1d2850b057e139441488af007a02d4281886131be391ca698dba915f074c2b783ef02ae55840c5482983e21e1c3f382bf0a1602d41d281d301961b4c498872d20890afe3c3842f01421e1c1d281d30e121f9c21780c303e2139428580b50196208c20482bf007a20a2430cc5d02962402414c0b50a064f5481e8799095a20a215fc42f07de206415f80c900e222ba285c787074a60b42c687e7019607c472d850b1b6a1af40928e411ca6156cbda98f710a6315c97781190735142e2178e110186348431c82bf18ae040c22c87992f62394a1d2c7870fce032c41181f10812142c09f86d3117202d41d2886105962ba456586bd032e04940d5879d267e5ed457f42cb823a43fca9d872d059643f2430c8b9016a032c06180a10cde24c21d2c7e70f0e07c428588b90da604fc065840903a2125c01e93d50f3a4cfc4708acb10c20e92470c03d2b363444c4282f90536370a45cc6d3027e032c5838db511c204742af98f721fe074462b450b8f0e1f9c065882303e2102421784e50a16140c45c8ae915fe065c2568901161922e605a8503023a1b540d18e090f32065c414c0ad1c8d142e06180cb1cb62c1c7088d21023a157c0cb829b0c72499c45c8c570d5e12ac0e8850b2b163904a2a93528fcf208c0f887870fce074c0658bcb177a140c4148b810da61af449a8bb5095a156ca638bc2926b2ef40558bc3176a45aca7f80f31a4d20a638e8bbd085e2e7c0618b5b0c720afc5968199178620a4056883c92631b4c82290410d7a5cb4a618dac8fcf07c43c380cb1796297c3f38b81027e1b4c35e81211a22214c9498b9f21fe07445f68b2c8fcf1e1c065855f03e22ef42178b5b0c722ed403c87691785184e0cc88a517850afec16858d08ca0fbc1cd800b0c2507c63c3840903e2032c2ae87e7057e1d4c4988469016a157448c937d1b7a63dc62f4931819636dcc7b846918b1246662898df1c910afe3f38787085e028405981f10186032c35a81d3208a1d9c98182be8fcf1e1c0f880cb0d6a074c48c86d30fce1d4c5db8bc514264df442980ab25de53fcb3049198f0e032c3f38753123111a623283ef02ae11a41cf95a0922b065c48041f1922a1024498831106ce02d43a988b303e22b34289819715d507c620480b511661ad43c3842f014219bc758871f032e1cdc0f888bc92631e1c0658787122a1d4c48c86d310fd24662ce8409085e2e845ae86b50e3e19bc39b88bd108a27fc5e249158fce0f543a98b0902a6384a3c3c4090f0e24543ea8bab1c5e246467c81cf126124665d58e2f1c722464498c505188924665d583ef0192389c71a84ad2cc24a84c5449158f0e1f543a98bad1c62102448c8e3b19f2073c48a8c4692332eb471880b51c524df471b4915b1be38da488ce3107de206406480711c52349c71b490f8302613a482c0b50f3220f40d1971b3151240e0c883e88f0f1f543c38dff15ea38bc5d580b51c4e346c03c881715ea158c7178bab0b4a10242188e35304e4ffc1c4971c920302b441e98a885ef0f7c17b48ff8ac601e4a0d47878faa23ac3ea84090aca1d4c3c385a71c6202d445988171c6e38a4c13807927fe12acb1883891b4e0f7cc5a48f78dd2056c1dd453f8de24ff466e8071105e14fc9c648f183322e52476c4c50ac216bc0a886dd19e25132475c75315ed23a61b38bc691cf) (ReplayFast.packedGroup 6 0x7c42b68005008e16b40cd8cf90196140c2af82cb250e166c5928b290d1a01e4bb593ff1a4e20c405b80d70f5a18ec58c99231a2210bc27742cb975e2c9c5dc814901aa0e120cdc0050336074c52b8047148e29640e3ca5b299621443d7949d14a5066e002849703a607c42b68409038e0b2c0a4837d070e0e6c1de8bb116fa01e45cd84592c2a066c7f887a9069e2d621cdc0cb176201e474b8b7c870f05242d1871d0b5a0354452857f03322e5c2b1838591c6131436d944e86fb0b2c0e38005092e074c0f88483085e251406183a9019612e405b88b917622e6c2568459212d0b2e0238b2903e2001402381c70b462c9403c856305962c7424b81d30ada0df41de8b21070a2c7c1e284531fe10e1637488570e2e2c5c34d8ff886fb2c74592856300f2032c34684b9027e0484693876901de4442165c1f1000a011c59281d3090610bc4a283a9016e1f9c59441c7808e07c42b68baf164e071c5bd8bb911c629f437483c51715071e0f88005175e158c0238b27092e15b4204842f1732030c5aa8459033258543d387a910161e44203826f118a0e1c3cd941917164eac59f4193832e07143cc81aa815f02bc0e287411d39011e16581c70326011c00281d119f2032c1be846916025b0c5878acd016a156c35e94c686fb071c0c9804703e200140e88cf9085e151c24e84b901862aa4b6183b90ed9071638f81c48597071c0c9804711ca29820e3c193008e00140e881f1250e163467c8bbf16121194995839b1c2610e408886891a4610bc2344193800a074467c80cb038e064c0b4837d027e0b2a1bec00503a20e140c941c7800a011c0c9816903a233e40658bc5176e1f4c0e38d268327011c00281d103e24a1c2c693631bd62efc67c80cb08124e9c6db842f1c26030c69181970166499c0c986af0d3a1c420cac8590b063472023c04706fa00140e881f1250e16349b18cf90196140c2cd8469027e1c742f680b50596111c2ad84ad0c02049435e92e5298e214c56b819515c918065638915157d111e2d68afb15862b845fc8ad2866f27fc950953e859702d4204811d088e068c19b82ca8bdb07c400281d119f2032c943859b0b1a4d8c023837d08d217b45628af915aa049435e855b0a36214c40493df15c517b60f8800503a233e41be8469027e011c943858d26c6032c08e90f70bda01e47d598af203e03bcc8b9805214117b66d48ddd074e380a223c0c30c0202821bec047000a10bc05080b30186074424e837d0ed907160cb8814832704740d190410f3a1cb40c94047800a011c0f881d119f211a422385ad250e16349b180cb0a061c742f68a4f14b6294452b86bd098a5524370855b0a661db442981c5028a217a2f6c55f09de0484688885910ba20d43b885ed095a01e4bb59481171917b65cb94f3171113be2af85ad0a062de45b98b7d095a053403c86e11a2512463c386fd00f6295a0e3c0c901ae071a223c0470b5a00140e881f1250e16349b18b8b0dc22ebc00281f103a233e4065855b16f64a1c2c693631716140c5dc8469098a2964688814d2859011e00281d1008e0e16217849d070a1db21dcc0b7063641d215bcb9716a62ec433780b7063609c44ff82b70fae211a1c2c0c3014202dc1bec31b2069011e0f8800503a24a1c2c69363175e2e2c5cc86e10a8e011c0a68a58808f074467c80cb0ab616b4281991717722da426294b7312d00ce93893d4800b10c4309800d000a38c40f8856d0812251471d837d006638a40068c470322102402393d51bb61e640a89293088e533a019c00d188e064457b889d006638a21bec613001a001471881f10812251471d891115ee047436a8e28866f1abc3ce8193a67e277a002c4310c2607c4002819306fa07ec2048337070a0ee40c883e9032200346e880b527aa12b43ce879f267e210c299872d09dd0ee620481fb066e0e142d3800d1102156c2a081fb0bda0ee4357853310b24cfc421945d28050ee644081fb28322f5c03d8862870b00347108dd3187e156c370924d02a25554715437d8a8e07c21bdc45f2fad0cde006888d07aa240c6eb4193800a184c2d3800d03e225140c98aed15e62bbc256855b016a0cdca0c86af298e2bc219bcaed15de2bcc2ad84ad150e01ec9ff8af0832725142d3800d0812064c1ea8a051bae389438e80b5066e32cc32494190d5e1b243618e3309ba55246b1852f0d3e19acc3443378ac6053437085ad001a4eac3c6878f26464f54719857f2739064e0c986af04c3277c42e87a3023a003420492670346065c4544193823a25141a4800d0812506404484fb0e224acc130837b070a003427d811d03261b540068dd1016a227a0c9c11d0b4e00346e9889527a23fac7e786b30d76064a130cfad1f6222542568dd1079e32b20c9d3f702e2064c0cb878f066e4c8c3f181a30f6202ccafc400583e215b437487170e261b0c1be8387071200140ad95e32c8a4ff424883bb04c201844bf822b05fe10cc80c875d05a100160f88613000a15b43748713070e0e24374856d0e261abc38b8631287200344d083b910c22bca1dcc08903aa003427d800d1f7a3eac7d98fb9023a091c659400583e21ba42b6871307120df4309800d0dd2058c1dc846f077615b438986af0e2e18c4a1c89a10112087caf48575000a13ec65c886195da2bbc8668af0800b39ac0028e789027))) (q (ReplayFast.packedGroup 6 0x41c0d38cf9019606a42ad98df31ee36f20d4c005008e00940c1818b0336041c0d38cf90196140c1888c1d024a4b944298c3b0e3e065c0568c5e834f33e4065855b18b263dc6db41078306062c0028cf90196066c0d384ad016a041a0d3c005085e066c0c1818b19f20c440f880cb004a011c62c82cb1c26348c584861b076e1e64a748dea8317060c012804703e20014204819b0316074c0d381ab31be2c3c05a85a5032206a43ce879131be052441d811b1b7906ae05a81d30ada29ec60e8079316a0f141ed8c2d10ae2f8a0d3cc59161236dc0c885a7029201e42b1811b2715062e0cd8005092e074c0c18025008e07c42418409085e251406183a9019612e405981a7095a09dc84b811d14f62bacc6f819108a2062a0d3c19b000a074c0c1802505962c220cdc183004a011c2048919004a390a0c1c005030633e4065802503362e0c35e8bbf176e14cc42992ef008e2cbca658bc4833700140c18cf90196140c0238025165e10bc5d0871f0332193c5df8b5d0b4602dc2c08bc48307009400281d314c22efc2d18047165e2e8438f8199114a2f12057c191083902563378d50804b066c0f880050812009405a8095015e33e406584ad09f2060c0c898df07d2534c0838d8925b22b1a0c9c2751079060e204819b004a025400280af19f2032c27c84ad0ab602d402386d5022204940838a69182e060c0388768820f33e40f88005085e12e427e40af812a066c01280b503e200142b6840903a602bc0c898df07d24f543cf877d020e062c06585a9128a0ef41d08ad710ae1fa454684b30db1062e9ea879d267e15b429986af0f362b5a083c19b015e0644012840927aa1e64949879d0f22637c002809503e213e40a48bed019620ec4a2811b1b2902be002849703a602540cd8025016a011c0f88409020e062c0658945077a0e8453a8905015e4bbc3a0966120e603c47ce418b8906102428886d5095a0494534842f14da0ea4349946d3181041e002849703a602540cd8025016a011c0f8856d081201e427c80cb128a0ef41d08f9d1f321d047d0869b0e2e1ba40578c17078a309a057d8b912090256012819b008e00140f88409015e33e404a81070322637c1f48afb25b2377a083c005015e33e406585030336009405a85a50b5a011c2048c4b09ba041c6098125032630c2083c4dd008e001467c80cb0a06066c2d285ad085e30c405081c5115d025606580b50ada157c08e81a30f3a1e4499f89df0d5e1e6ca0c809531be0dec6ef40af804a066c02380050812074c0c5802503361024057819131be4f543cc929317da3812057c19b0812041c002849703a6009405a85a50b5a011c609811b0e3a068c3cc879d267e344406583a1189613740578c30820f00140e9819b004a02d402381f10ada10244a280cb020e062e53898df15f5041e2af811d03461e743c8933f13be1abc3cd9419012a0dec14d8dc6812b308c9d58bd8804b066c02381f1000a071c04a8cf90196156c1658025020e06449fc8ac51b624b646838d86820f29cc60a92d90d7a049461297b510a620249ef8c32804b066c0e3800503e2025467c80cb059610bc083818b25b2009492681a7014100966778025034f4c64081418b96062b8c55080d508b2235c081410783e2001421780c30ada066c0e3809519f2032c165855b0a060c442d68047081229cc6298c3317e2100c96c871d098a065c61286e108a6041c41c8869101a1e743bd88c7080e06ac3a1826f022213d40c194a100e21c54ada869d1dd203e2083c00503e233e4188856d08120514ad0818b02220e2403881ab0e221e743188350812b071c0cd804703e200142b6840903a6125c04a80cb0b5225141168a73158a2c0c2d3819101aa23643cc81a702225b4c9c98ae3001e0044009955d08b2038c954810721b908b600281f1038e025406589450336011c2b6840900f2158c2d3822d032205249c5811b1b62341c338422d8336011c0e381f1000a025406589450b4e10242b68c151866065c1d3822d184a215c5ed4095800a125c0e9819b0b5a011c0f884830dee102428185110b42156c1658a7331ee0644562842f15c6030c1d484591142040c84190730f320c8c9498809038a0fc40da949d080e195404a84a28597011c0f8856d081201e44488c331122065c43a9267029a1abc3cd8c24838f066c0238005081231240c881c715f2599c0658e3d11b21e6408193c1014210bc6d441c78336169c0238c4903e200142b68409038e032c4a28da91c7a046c32841c786f64d9c2638ddc83370b2c00281f1033633e4065804708120d3c38e837d070a0e1c0e392d931461abc299885310124bbca658b8d16fa117c5cd819926850e1e0f88005008e066c67c80cb05960d3c1c284ad250e166c1c398a30d5e0e240c194a100e256d431884da870f07c4002819b19f2011c06582cb069e0e1420481c706f90e1620481f1000a011c0cd82cb19f2032c1a7837d0e3a140c943859b0b5a295c5d892d909ba03545c490b7172d0df638e8cf90196291c5928b290d1a1374c5186af0a66433447088530c6219ac97797610d3d0d3e52c8baf164e2ee496c855b01aa13145c586e102a2117c68397e50b06511a165c00503e2066c67c80cb0abe140c2d680470ada0b2c1a78149070e2ec403c84ad1d2e2df421784b901862d5c05b903c869f) (q (ReplayFast.packedGroup 6 0x66c06580af000e15b40ba8183034e4f0c31881d311e624c447d4007804a041c0c880af000e06a40cd80cb0a06030c05c85a5000a102404a81d3317e637c70b989f1af1025657480951619041e0578005035254b40838183034e074c4694107800e06a4012819b0196140c002952d018602e42d28c39007a317404ac71f012902be00381a9004a066c0658503018616940028409023a041c0c89321015e15ec357879927123824bad8e46820f06a40cd80cb000a54b406181070ada05d40d393c30c6225644988960820f001c0d480250336032c002952d0186102401e83df189d001e0d480250336032c06180b9000a10240838007045a074cc5f866f0d6a5324c6f8d69313e3812116c6b531be147c57d40078196041c281952d0172169411681d32eb262fc33786b52992312c6188c23180616ac26e8271089e001a116ca7526fa29c20f8c00d0a09079e012800d12aa069c62241c7801a14c2083c0b91165030e0d480c3038e102400280250336032ca9681070356040c4af87992526343c0f381832fa6074c55a41e7960e619c6f441c7800a01f470889e90bf106ae0c893210d5e14a43cc93892526384472985cd1a1e35ccb8a8de8820f001403e8c5712ba17e2061c0250352066c06581ab018606442ae86b50b4e0a3400284090166040c99987990f3a1e8c0889293267e22fc28b81c70e3e5694c4f873703ce041c8a989eb1a8d079e00281d3084a5c5455a41c795c63834ad081451a11030e0d480052a5a0a340128a7318a6074cc5f80c3180a039c20180d70636403a0cdc1a9000a54b4146807d19f2159c2d485010186125c0cd868f179a5bac0d088db2ac906ae002952d004a102435a93af023a4c8442e9511186506a61468432834f00140c6c07d0bf104060808db483174e9c61241019b523054562857d1b61009600281010316009400b93112a5a10245e68719165a2e7c5c8956d0e3e5f2cc1c4101804a00140c5952d002e4c440c6843508122f340d381a9020206ac348925283570cb41e38017179a54b45948b1b0b461adc38f84dd089e035c592944710961fbc405863b116e0dd41b984010a661cdc08881e704de032c33589b105a10406012818b000a54b400b9311031a2f340d386dd16422e6c5b1869102a2116c0808b9683532c745ba8b7d0b5e066434885a30e3e137445290b7149e140cb3380ca834f005ca969311163e2e145c685a303321c7c26e88a514a22e24b338f35019506365bd8b99164e547c5c5418b804a10c2080c5610073131401c408f87fe09aa023c4ad0b3a0afa012c08f19f2011c0d78025000a10240c1818d0582069c21780c3020262fc384869101ce062c2569017016e0282080c025008e023c0c1818d19f20b040d48101173d06a6012808f008e33e40c682c10306069c21781af08120e9435a866f016e5324083818a834f16742818bab174e2e54c4d881e831b023c0c68183830600120afc2d507920f345a24101976a17745e1408f800a01f4023802502021a44047856d02ea4c5c9fd8649124e24cc497890b00f6349a047c047000a04040d780250812023c21781d3092e030c0c585b50b6e057c280819b074a2d6a0cdc19b0e9a1fb40d087270cee0a620cdc6992ae60a620afc48301960ea4337815f0d6a02dca64418b856e2d9a0afcb9f12be2dba047c0470202009404785a30d2216bc5b28ba3174e2e5422a84dd098a5a1ca18871f03325c8a080c00500fa011c0d7868f02be05d446d810082bf0014347971500fa011c0d78025081216d42db818b090610bc0e98497179a5bac46d80350e361b6c0d082c107521674337815f0d6a1cdc45e884510b6284c4ff8bb082bf2e7c5c88a5f176a2f0c0cc81510abe057a0c5c047000a5c540c6862b031506360128047011f1d64047418b97562e1c5d188ed174d023e5cf97251785011e0238005011e060e372928702ea162c244408f808e33e4012808f16562cb45948b250d1a1574509937d10a6216497788352cc203b4bb5408f800a54b421998c719f20094063808f175629545c382c10bee2e9c5d1814d0dba0312063c00500fa18bc1f78c7b1032620402e858b2ac206b407291af03e6051c06382d0811f209400298c719f200943ac8b91178e2f0c4ba8bb4808f0014047804703062c8c484890705e9060e002856d2a5a249449093fa808f0014047856d008e073c0c18483000a05d42b68409281e192403e87c127f6233c49389170876246a0c1c56d0cda0012047c025000a10242d1808f10f2060c5918b211212241c596842f092e1c7c0618b190cde02dc01a8b2913fe210c45d87370d6a1c0406590870ace16a4bb34183804a0014a96843300ce54b452a8b87029a2eac1e9952d14aa24844928ba7174601e49cd818d0f1a12b497788172cc202a406b8b64811f120c21982eb004a001420481cf0eb22e7c52f8067172205341e5893712722f0c5da80790876063419084ad16de02a45e34067800a01f43b193db13364034b8a81e10c52019c3fa929b0e4a55140f9808e808f242448393fa804b0014495892d0bf22ef40128005008e2c9c3ac8ba5085e2d545cc895f16d2041ec5f8004808f54b43cb4025800a2ebc012952d03a6125c495892d164e2964b178bbd0afa2ee2012c005125624b43cb85f9177900162048183000a011c012818b0336) (ReplayFast.packedGroup 6 0x2aba0bcc435086229845238a4f02f2294221aca53170a4e9c5ba44338d3a033a218d197163a53cc58f4297852e1ea2217cbed02925aa20bcc6e102f110765c98a6102a2543a204cb9f080f1d4c5d0437d8e624022028c05106f9100e58b8a490dfa5d5a200c753183503f60a48077063e034c07e87770ef64a4c3c894d927662f2a1fcc3f907ff032c09f94ba87f32b343a98aca87c30f841f4cbe10ea62f8a1f0c1492a4a1ea43c8939b197a1d4c65d43df8e623f1a1e6ca910ea62a4a1e5ca7b0ea629e21e4c0d511d90ee64688b80828704740a143b78abe146a14bc79127362ed2110d793198107fe16b82d303fe4c2a0fec31f0cf906c680c800503fe07f429785e9036209f414b82d304424e7a1d4c41b183d0e9e03d9006872b62ecb19972a831306243d28394874b0c7c36c41cd839a0b5a18cc5db08e20c621cdc5490dd64bea1cbc01717990e56370845d31550e3e20d8abe871b003420d8dfe87130034ade4387801a106c6fb4385801a106c6fc437d8f1611121bdc00d1ba6522c71742ed85da03da1bac0050ba20fe21b9c6752c950d7eafb96190d3d068e059842b03450d462b5890e869f144427b434d847a1daa017c23f005d06a62a781a886330014aca42f9800a577a17ad6d128890bae1e9882c85c70f8443b42d5ae6621ea168c5a90fd10b361af834c85970c0c29142bf801a1afa15cc0052db50ade00296cc827b001409e429b800a5a6a14cc005093d09de002849884eb032c446426186021fd212dc6e30ad108b612e87b6844f1b8c3e74219800a0e520f8c005072d079e002838e838f00141c641c5800a08620ded32708d9067e002819e836301f418c40a980fa02a20d5c50f0ea106a62a28716834f0014a7b419b800a5c0a0c5c0052cc5062622e825a830701642d941758b520ae20afc00d02bd05be03e949482bb00140fe839700920b320a5c15b2ced045e597800d188d044e376882a820f110443540db8d92191a063d113241a145490940b988a2123a057c69728150256ab9863680df55cc27385550fe1019e0a686dd31a9009612a823b228d001e2c5865e800b0094002840900ce005c05c952d179a045c0039667019601bc04a80af018e064405a98df29a6391a063d8df1b7502be0c88db52322390204ac0e70da60be4083814b02ba4b9c878406f800e02e40e980252cce032c002811700ce005c5e693112a5a10240378191012a126c07386d301961ad4c6f90bb1a7502560c8855d093606446d88d871a7236a40a886dd01b655540d8406f81720094003966701960014033952d0aba044c037809518e621644218311081202d42898583032e14642764095982e1324a9a406f817200940039667019600140338017262254b460a8c250fe630ca003c117000a019c00b80b9179a4c44003807d00de0094033813f0172032c04a8117000a005c5e693112a5a10240638107015e637c586410798360494083411780ce00142b682e2820f039c36982f902ba4292063c0b9004a032c1888095000a019c00b8bcd262254b420480c703562b1455a812502de2b8a063cc15031629ca04ac005004a019c00b80b9179a4c44003807d08121bdc063806f002e2f34988952d0196157404a90af31ee637c563409581ce1bdc369813f0226025493b8a69024a429204ac6f7023a025427f911e818f1bdc002802500ce005c05c8bcd2622001ca96807d0812031c065806f99f2159c2d48081077a170c24b80350b9e174c09a82b9044e09b419882292df201ba063c55d018e42bcc7b8ac4818f1bdc60a809514e502e62188067800e42740028025001a019c0ba9317034e18c444789f913c6280450284c5095a156c0cb871f0a5620c426a4067804a003420480b91c5e019c0f881e680cf009400680b91c5e001471a84dd0b56001c4248dff1412169c03e840900ce2bd406388e90152389c6b281171209031e38f81970a06161c3d1852881730094002807d081202e40c880c70ade041c0c181c719f216a409b890f02525b4c0c48015028a00d421c88a3299d060e20480250172003406381070322637c71180338066284a083c56f004a00347158df9020e0f5467c85a9026e243c71093fd0ac219a46e94107804a00340028e2b000e21246fc856f032210242ae86b52666044471086691ba61bc40ad853f0cbe18c43198591195e263c21b40c7835e169c00698d706ce140c2ae8107215e2bc456f86b509ba1c7cb3680c6820f064400680c3a75a2bba05cc025001a001c42485a7081202e40618067188230bc2a08107111a04dcb188b5109565cfa083c19709ba16ac28181c52769030e05c800500fa009400684090186205cc6b810711de2bc457680a9120a2ac408bd2ef00d9041e002811726c200940068409020e388c6fd8dd5032e528a083c005004a003408b93610b4e10240839827071258c4255926f1082211c3c887a316a23714a918df6820f02d401240c38172009400685a70812140c288855d01862bc42cb8adf0b56137438f81c5018f1e6442988b50a2e1cdc2748b508187009435a8260817300940068007109230fc05c8aef00cf019c06340b9804a00346fc8197000a38ac447807d08124eb41ea811701524d846af8e210c3e374a057c86526425f5ca9c845b078a34fa003c0070a7902560b485110379001e00280c30352))))) (q (q (q (ReplayFast.packedGroup 6 0x14d2106c3b9083611120fec6412f8507de3308716811f1a7c16998af0aea023a0dec6d301960ffc0ac86a70ea64e9c5c841b382b21d4c5c04199b15e17920acc87f179501fe03f815881eb1b8c32485730e065fc434f81f7061a099a05cc1370379007e05c817901ea02e400f8299000a074c0e88199290606cc35780cb03fa298c2338bd483fb14d453f8a85325e2a2a0ccc005093210e405c829903a2074c07a829b003e0f341f480d92a4a032c3d3932310160b4430883e281eb02e407a817988c609da07ac0b90536007c5a382991666074c0e88a49162e05243e194d9290606cc3d38b3f167a1abc37c80ca8173007c14c800503a6074424c843901ea02e40bc8ca115062f4c3a980d9193e06cc06541798532007c0e981d101ea02e40028499087205e40cc814d0366032c08e80d917b62f649729337107506ce0028437044e113a0ccca6315262a2c5448151016a240c86b873108521cbc08894c91502199c065417987d20f341f083d30442262c66240b9800a10dcc35807d017205e45418bd31936327c2be8c9682f3001421b986b00fa02e4073817903322f545ee8bcf17c2106c06b83d321b5066600284990872549406c87a701964c8c40582d10c2232a41e9845e82f32a445318a85151a5f6c54440f5853207440e9801f166e292458b80f5168e1c7459f85a3167206644528b4081eb2c5c524890d000a10dcc358b390d2202e40cc8b450aca0f4c20140b9800a1b942b69389052e1c5a00fc005003e540414d81790196126421c829903a2074c07a80b9023a03640d994830d5e277c42c885d0efa1e8ca048c3317fe0e9461841b3800a01dc044845b0836054c2478fe282f3001424c85090ace16a41d983b1086623d205cc01f05360014a80829903a2074c07a80b9118629e40bc8089097206ca05cc29b000a54040e881d3017215b4a4186e90e2e0224357863102f2032c0fe820d156a2acc64298ec841b106c18f989f1fc602d403d8af883fb2b8c570839931d905e62b686e90e2e001421b85a92872089c80e83a105ad02e60028eb108363454069831f01ce434200fc29903a2074c00280f5093210e405c801f0196047400285a701b2022410680770c6207f41d48756803f001424c829903a2007c24081d30ace16a41d98089019e19d4339869d058a1a9412280812bc102e600284990532074421c81d301ea00142d380b914da065c20d871f14e6022420693d51cfe1e640568a74817302e456a898b15ad02e60448191000a508c3d3932302f2106c38f8b5101721d5c055826f0d3a0a520bccae313162b9207ec19108763ac4a11841b0f4e4c8c9ea8b090ea62c1a00fc005093210e414c81d103a603d407e801f0452032c00280d902f215b4a0580890c6208320bcc179183e054c615422981fa001428485672daa022416884330489007e07e8299000a12640bd81d103a603d407e807d000a126421c8437045215b49c48089265a52bc00f80ca8453001415e8a6d14f229ac93b8228857b001415e8aad159e0c7c069841b21a10af60c8800528461e9c3d493230ff610c420d8b5101560224257422988360f42106c11d0b4201dc06c81fd184a4d2461141fd879e50343978fee81b314d439797d6803f036400f81b394ce17d4206831f1fc9007e0c8801e81b32ab45698425063e01ec7f2401fb24208a404482450c62508c3d48833003e2acc55a8c8501b1007ec90822901120c7c10681fd238e3f541e187310e5e01ec00f8ac282f304742d3814d079e50349cc872f091e47e200fc31f01a608348e590c1239a19cc00f935a81fb0f741cb40f5853203f415e81d303a205e400280890ada1ba438b863129061abca8082eb00ee03d45908b1b164a2c9c18f98ed0912032ca1c8b1c81eb01dc0028499087215b437487170c62520c35781b32a0205241f3871d080e06645f687a70f521eac40587910efa03d45b38b690ac663b49b280cb28722d7a07ac56d000a0c7c0698fe31f4a03d4398801f2d1602ac7f4952b0ce61f44b56440796c60c7c069974d29b10f9e5d08b7129ae0c7c069974c85d7294c5268a4714ae535c18f80d300f65d320bcc29903a2074c15e80fd011205e45c98b1f170a29445c5871d0332168c4528b8c82f3001424c84390ada648421b82eb00ee0f3c7f7872f0e623fec7fb867307ce089c0658179232e24249ad42278ada64844b1822720310f9e48e87030d3a1c5a175ca53148e296452b8d0f0f56213ca658a5a857b0a6c07e86e50ada1c5c9c4829903a2074c002986b320a10dc14bc5590d3a4fec2ef86272c9503f614c82eb000a074c0e886a7052e540415e8b6f01fa2cb215ec407103610bc15e42978d4e54bc1f38b9f17222cb41e782971a1d0f9e203881b085e1072175c29b000a61ac14c81d103a609dc21c845902f60f9c1758b9116de0d141e7831f219d0baea9793b30f1a4a4c3fb9615163e0bac58d43e7973e2d8c59083e7063e034c867445994a6297c5288a4d08b2291a247c31f18110af65b88b2f17960af45d04489882a0f6c8fc44718e6242e2236c0c907dd11a6121914088bf2a146538a7d19490dce2e881f706e5116e61c8753187511663ec80d30ff90f8e1f18ca8889f0b4406742eb841a0baa223c005322911166cd87531b3110ee56e875315b510de0118015017e13ca218cae90fb2) (q (ReplayFast.packedGroup 6 0xde405043cb8e8a02821e1c28d09610efe1468486876f0a3427143af851a12a21d6c28d253d002e146800a87530a34b67419f833e02821d2c28d12510a2e14580a087370a349cb4399851a42d21cbc28d2789080e1468202845308a4050438f851a5fca1bac28d301d0a1e146828686cb0a342674361acfa02821adc28d2d610d4e14696b2869f0a34b57434b851a584a19ec28d2c3d0cce146957286530a34ad54319851a51e217cc28d09a10bd6146929c85930b2405041f583ea028215dc2bb01410b0e16180a084fb09f4050427b84f6028213fc27f01410816146820485070a3414142eb8ce60282144c28d051105be33a80a080fb01f4050407f8e42048a035c15700d6061c03f812f02de61f401540bb8a5a02ea0b6c16d03ff07fc15482911f2905b60b682a9053a0baa0b6c58f052241840b6902285d7477c0b6910a85af41dc14e91e683ff3e5c14e8fdc818f07fc06382a90556426484f85152059031e06382b5142d0b4e962876e83ff59cc40782ad224e48e428a924080fb01f40ff41b180fa06c2168c07d0d55058603e8160859b01f43b941dd80fa07720e4c07d03910af603e835a856f01f499642b380fa1c0a151c07d2b810a6e03e8616852f01f49c7403580fa00d2048c07d01210a2e03e9018848b01f4c38422980fa6172113c07d2fe1089603e9682844301f4957420d80fa4a120fec07d27f507ce03e935a83cb01f49a041bd80fa4e12015c07d005506ce17f822a81eb006c07a80a082b330fc0068b26820f041cbae8c4682971814be741418e7e07da09dc07d32424062087c10f02dd02f637881e103ca11cc0b183be804f00540138141027600140ef81e5017a05640de800d0666233a0a0c1bd001a06cc05e81590282073c483814b122e4d6448d41bd817a077c0f289b7000a06f40f98357017a25544db85e70bae1b44bcf935913c506f605e8005136e077c013801503ca04ec87981f303a906ce05e81b3037a25540f9c0bd136e009c00a8141039e04ec4908005039e23bc08d81df002a008c0f2888f017e02d4810902706a640a20dec0bd036607a445880bd036606f40f9979f124226dc0f484291206223a0f9c0bd124226dc99288ee83671d540f4414199f200140ef8027002a07940a081b306a907a605e81e8837b02f40de81e9941a003449d41bd80fa10e405e85e70bc6009c00a80230bae06f44f18453044a274a0dec00d0882246a028c05106c903860f181df09e603820d9c5e70bae1b5a05ec005003602840f181df002a008c05e88a6833301f40f1950883172d7c0068d3482eb37f46fb84ad1bf1059e0b38bff1ab611346a7416782ce1124afa41679876112c617414b8de2052a0aecdff001a2e7a0acc9b7001a244a090cbd7001a2c5a085cc83001a2cca080cb3b08162ce207ed03520760a8c81740f5ab32588414f40d9a2be095c7de40bba78a0aca05cc07b1585023e32097c080a3569c166836106964402021c57507f6059a014d1f90e0e481200fd55d287e0b5a00dc01f000a00a42b385a9003607ccb3380b9019e1a742e3401b803e006c4d080292cce007c002801b2a021a5422385a90a120dcc08082c506625b24a5681092a4100a600d8005003e00a40f98299093226840e9950100861d9c1ba818b2b1a0a2c75d404383e2079c08583af075a0eac021977e8053032c00d8005003e0a6414d84991342074c0e8843900a20ffc1fc802901b21002028c13f0da605640d986a70ea61af4090951b173d00a66e192731839006e00f805103e6006c014808f027202e60f98005019e1a74a71408f8b52159c0f982f92c6204a4009942905ea58f2014c567000a074c05c401b803e01440f980052cae12640e981d1027a02ec00d958b2b1a00a4240945503e6099417f9245056d00a6002986b011d006e2b681fd01b6595c0e881d3000a12640f981c705f20cf40108013005217a400d848104fa02fc15b401b8026006c002986b010a2fca05dc01f000a126421c80512cae07440e980cb01ea61ac05d811102ba1abc0ba80fd0a6a277c42e87a32812116a07ec0fd079505d62cf86a72a5e10241db933910a64a4cb0a8b2d07a62c7a0aec1f30216057402185e0817707cc17c818b033e008400996ef017503d600f81f30632595c0e997f7033e562c047d45517e50146002801f093e12640e981d100a205d44b1808f090203d437d408f811e007a0bac0510ada007c002849f03a212640ba84810c921bec0fb85d501e905d600f8051011f1b9437d4051803e001424f81d103a6066404785090b520e84080833102120144b2c96c9295a5482080c00502ea58c42e9878b086656b2047c01f000a127c0e884990332120416c81d304620a3424180cb0da604fc0de820d03665b9cb3983290fc21ed40f481f5020202d440782bb059202fc04780990d36097c18a41e9b08e07a488291b90a2a46fa0dec0050379066600f8017033216a4110839b02ea58c43a485d30d3656b2110c5a90a12005c002986b003e127c0e881d3066204242cc8373058a5b242704199802e0014c35801f0932127c0e881d301961b4c09f817b044e08a411096e702021dd405a880f033207d42da955684532c745278b7317022d7c06983d30d6a4382113c13f0da6032c1ff86bd086a105489590ed069e048493c422188360e3c6078d992d3a) (ReplayFast.packedGroup 6 0x19ac3268093000241b482e92bf0c2a0c6c94c818f110a222c43888050d061a1439d842708561ccc1f883eb0d1a35442af8d07175d024e00d810901061a7405285ef03721e2c14c85b50b6e02ec01481d103b610e40ff823104320a4430a8e950c6a4afc442818f0f9610ac20c868d01265c420edc1090106006c14c843903fe08c40dc81f10cd6418c8388e9b2126076c32982e103a2074c014869d0b6a16dc052878b0176185484680cb094217bc4369299110a21c434186850e76208c3598737259622d445e92bf2f621e840c7868d0a5217d2052d069014a423a0ffc1090532020c0dc801b03e208141ee83e3000a07fc008800f2c160b6418983150eda038a0ffc01b0172003c1158265043207fc82c829120b507fe00d80b905021fe412081fe8433086483d428180360bc4599842b20e23e6c0e8968b0f090996836906320ba3e5482b824105ce10ac599425185ce1d9210cc291212508462f192ca83e318240dcc0830212062e00280e882db0d4c1d480a30de5051e39f92ca8107006c14c81d30cba4b2c30286072cb2182400280832b1a06e2084d8cf003503b610c83550031034e09b8728818f096442a408383e20d8c00c407f8a1216a403b40298532006cc6786f7000a020c03f869d005102e6830906f0522420203fc6f70106006cc67869d00fe182430286fe80ff1bdc0418403003500a6014807f05520a7416b870723bd00a60148495052656048f8407f80fe41bc148906080ff01fc38380a5852241da041c0050932006cc67829501061a7c33183070509020e0e8801b319e001414a80a7128612640e984830f16180c1e18817010611ac2da80b9089a0294ac680c70d9e1a9463a40b9800a250c1e1829501c20a043328767018e562c02781092ef600aa041c1d30906006cc67800512861e2c1e18817052a020c3b380c72b1a0a0a041c285003501fe383906880ef0a1c1c792e10505006617d829901da01fc17d801b000a074c0e898cf02da250c074866b1f860064257877f04da02e403b8b34803306e400880190cba006c04180d3028e4b2a0b6c2fb00360744002818b06b6003c00880e305f600140c5801b06b600440dc80450cd6074c00e813f319e0744257816d158e29a45628211149d06e632e844c8317074c00d801d027e032c1cb98cf052a031c3068365002211342da85df2fc101de17d801b016601dc3af4179800a0a5205cc0b920a503b613b82fa81a70bfc226881104c902e619180b9209209447cb40b9855e42f40768fcc80ff0bec223807f0172062c069839305f61a541dc82fb003602ccc67800501ce06e205cc17905f501de17d801b06463e5c03b80b88727001417d86e9003626842b69483319e1c5c101877e80ff001417d969b183a006c60a95010932062c21c8c0f00fe2c7217ec5a503220844c6f872b0aed0bee0c18da11b3e2ddc0028d9d05f615bc17e8c1118f6073c2ca85a91b461114293918085fb13146858beb06da01c41c942fb830636746d08b771b3e02d40028ac100f2204c6d183a1077a16547cd423984724ac216dc0a70cb60ac2137c66b0745062e137801b031509bec678b5f1a7202dc002818b1a66105c1378aab03a640ea137c18b1a66105c69c85a5016e001430d903b0f3207449498bfb1a1e549469886950801060e0068b7d16f600340c18b1d2e4a2dd20c1c00d089e2dcc00284830eaa2dec5c1801727ce2d7c5be844301ae09bcc6780b707fe060c809908b04e2002c831426f801a1d545c1801727ce2d7c5be80d716f60c842278b730886001424184530eb22e042fe85950cf254fc42887db05f60bf4137820b052a35bc16d4453802e009c0b782eb03ca5b92227c00d0eaa016c5c14437801a120c21b842e80c716a4031429bab2e0ac201fc641007d02f605e829a827b04f4013444d8512006a0e2c1c5004d058600d8160819f0014067444b88561392224c6eb08f10b7e0f082de85a300141684445ae5a12fca528942886b12b441e885311fa14ca0c9c4ad086a03cc078819324dd10ee42c843b12811106693807124b910ee42c884310a64bbc256859d24de03b4b304437895a2f0221acd2701de204a050c64901b6506436185730142089a13cc13704f216a42b785c906a25b4c0e393fd2fb90a7e2eb81df0bc64b2c14f44338ea6389a218ce2300f22bc2217ce23001a2ec2212cd4f01ae37ea211c6df16c90df61b38b9c85c70df40068490834b06940af881d05c62bd220ece27001a2ed2209c6b503450df627d86b080eb01d4397837c881b10a45d142a583e61c420ccc05d033103f620680fd05520a92206c0fd22c20abc89a42798d8a5a3a049c653012609e2205c5ff096d059e1238fe6820f041c0b3425787da095c128919e84af095c1f644098b56617a203c00d14c1100e32e92ca808f526c023884b0e5a1be20d1c11d13be49c40d1440188aa13321cac4dd137a19ac1ca43ff96ea00346c843f98856108c20c8b94851b4b6c18a40bb851a02ea1f4c28d0a8504ee146853a814304ec050401f803e02821b9c37301410f9e21b80a0839b073405041b18362028200dc01b01410f8e1468746812b0a3404a406f851a01ba1f0c28d20fd0f76146961087a30a34b0e42cb851a0b2a1e7c28d26190076146801c85730ae405040cf819e02821e6c41301410ace15980a086f3))) (q (ReplayFast.packedGroup 6 0x77c14a803d200248b412a823b2476476c4cb834b00c208b4afe8625036657b40ad811300f900f60029207000a00f202ac03100ba01140434031800a46f402a803101fa400402e89430462130207ec0050492481a018c00500aa46f490382b1128605f48ed861903260c1491a803120020e94ab1923903da1ec4962820f245900c6002817d23b601540ff8943240e46f4018812b01fa1efc0b683cf0f6648e489398410bf649040f7834906b248841d792a8832700140be91db00aa250c0c998cf01f9064e002982f200105f6002805504c20ac207ec0051286481c8de812b25d203f20b6c04d063104c600282b080ab0014874920700aa03c480040fd800a05f40f6923b22b648e202ac005240e0a1c8de80fd00aa01848ed82330e161efc3d9813103da48e48c2915b30460e4491d9241224e0994a6d4131800a01041a782b081fb00141438041056202748749207038e19e4015869f000a13040b5823123b648b41d78493026103a619e82ba807b094c916400b800a0fe40c98043001a1ce40dc98cf0b4e3a64005871b0e4e0c8c07e92cb0d3a03a4302956702da00f47178e350aee311207ec005002e162c142800d052a250c1c785c92a5208940d3400b800a633c1fc80fd052a250c155874d0d3e002c1a584ae85571a3c19940fdb19e0fe400681b9000a3a6c021873901d20eb40ec85b501f903a6002869921261a74847861501d2418c304878b0ca60b8496583c30d061d9c44c9095064622249874193808600342b78567102e16841558af115de064c57642ab801a104c0d1811d083a38bc71a872d08f90a0e002828324810aa600282f9319e03a432e860525950a7e32e81ca853b00148c1429b801a5e3a147c005051d095e3548759068903d6002835701e9080e977812683cf1a0419b41d184ae07420a3c1f30676079a00ec01d000a051cc6780e8828f051c148801d803a0e6c1018710803b00742b6829a8197032c14a429b8c9207dc3069418828f19740a3429380360a46c678287800a250a142c1e3053d0a0e90582ad21290a062e883d08053006c215841900510296052854d0af109961b783712379074e020826883a33fd4ac78fce805301fc0148b9b173200145d08b97093e13142b681d103a62c84529814911c65a1c3748866805300a45cf42438486065c437424391e22c8a115cbc7001a38e210cc00d064e2cfc59e8b431682168c0c9420d8a9206840f242059c5e00345de41ff814602641c141fd800a0efc14a4195816a169417992e5095a06520f8d43b059d076e34d82252e1d071e0ef81e3056107162d280b517d660a4088883d078106e605981b880a301440e38018838738ac06a8c3e837302dc5d2419d8dd2075a06ec19d01ba070a0dbd1db23e643a48ac923a834f2cec6598cad195e589c28f418d801a57720c1c571059903d60f3801880ff00040c1807f000a03d20c1c00530d501fe002986b031a006cc6786eb0086001414c81d309320a5414183b700fe22ac0c1418d8036633ca9696eb01ce010c01483450002006c00286390036406c80982ab201d060eac681a682f721f46ea405180a2569a040c017010105d67f487311fc502be14d80958cc6195c158405980b2063400c404383b6010c241800d012a05ec411841f030602bca078b9b173a2e5c5cc8b6309ba01b49778434812b076c411804302f60034372856d142a00145cd8b9d172e2e640c984ad2405010e372856d03b6285400280432a5a61cc04a80190bfa016c09f82010cf24f0c3579809031a448c88b817503fe0cb40cb8ad11bae566c6e9418d882a10a45ca409583b6010ca969873031a23bc44789f9140a24842de84f880871b942b68043015e006cb75800127860254c67893d038a07f2057c6e50ada0b1c2a9874f0b164f4c39a820d11b611da021c56d0bfa02bc0db81b90d5217f433c80e700321b942b681db142a1bdc39c804303e2200c102813f009e5264c088716840b00143ad88cd104e07fc21490a321d2404c8728125112d07fe5d38ba50582011c5d141f1836e17f434380050535010e00282b103721b94002804303aa526414a96f50b76615a021c5fd0d16009c372856d000a4a1c2c48245052a615c2ba96f509965f644d080430aad06e60db80050036000404a98cf052905ee20884830dca15b400281db03e205ec0dc41f18ada5f24347940f036e162c46d820d27a5076e37285a906ba4c541628027056d05ee208800d104628540ed8321087a4804901817b21a2035c21b8bb883b734bc5b48b6b16ce2db40c9920283730034372856d000a28548b09181064234ba093c5a318cd032e331869e8177032c6fe40b984863302049c0931d363a7c1558e948127024c0938f3881270aa415a8f3a8107032c579800d14b9000600080830532042400d800501d2182404992cb0cb20014074801b005218e42a981d103a61e2c1e180cb016603a43c580b907862284327868d016e2ebc05d82a9037102ee5d788a100f202ec0dcc8dd177102ee14980ef1fbe5a8486440b98aa20a4c15491ee81270424041800501d21824049801a8003006c0f880010127195c9654001800a12640ed81090106006c0dc878b0002154414890668003006c0f892cb00360424041869d014a17bc0dc878b053216d42db80bb0196140c01481d103b607fc05c82310906) (q (ReplayFast.packedGroup 6 0x194142421980020b8c0d6809f04320802108c01d004e0acc37d41f380020162084c001083e1032002c2eb0009032e1598005052d01de2eb821080370aa407a40018002006c149404d8e221c5c37381f28053275cba8401b82120004014801b02f2013403b85b5053100a613b8109000205e4183869f04ee04240008179060a006c1a580290509001600280ca814b001405241c7800a071a028c00500a105d60028174812b001404a42b1800a1252157c0050efd01d60028074855b001416d42ab800a0f9a14ac00521f1038600280e0803f001400f407d800a01f20e6c0050399093e002824e850b00142574281800a1b02139c005101d09ae002837884cb00141e54263800a152a130c0052971097e002835680e70014039425d800a33fa12bc0052d09094600295668497001474c4237800a3a6a119c005212908be002908c845b00149014225800a44a210ec0052445084e0029104841f001477d420b800a413a103c005227507fe0028fd083fb00148d841f5800a40a20f7c005221907b6002912a83cb001489141db800a43ea0e0c005243d06f6002916e8373001488741b7800a44720d6c0051f5d069e002921c832700147404185800a39fa0bfc0051ea105f600291f682db0014902415f800a4682096c0051f3504ae002903a820f001489240ed800a474205cc00522c102c60028fbe815f00148bb409f800a3f8a04dc005217d0266002914e812700148f0407f800a47e2037c005210101760028fee80af0014868405585020fa2026c0050125012e2b7818480930afc083403d9946003459c402d800a0eac02840218e4a02c2009c005046d002e002800b002600f4057400b800a004c3458687007a002c021807f03be00b425a830f03ea092c01a81bd0032143401082951ade0fec04d8cd90b521b4c41086ad0092095c239833e809300140244021800a0064021807f014e112446585a90da61ef43568021094a0cfc8068257009343b4851836921b500b60028013319e0aac14a4013800a002c01e804b002600b4c678057052900b6002830f0d3e005c4cb87490d4601d2009c005009600f40058231008600bc14881cd019e071c34f89430562003c0088013005a013402482250c7e19140ed8d6f008208bc7fe874903ca3ea48018fd11fb217cc45687672b2242aa025c00500e200f4005805d038e012c02a82cb06e6029c12582df0b62112202ac055001601c4135404b800a071c345803d00160a5415898cf1ade0fec2ba804b096a00ac04d824b037a027c28685990b6a0bba02ec0550d3d015e0028273008601fc03b85b500de039c12b90b080ab001400580430c8a1a6c0e3822503b61d24375805512860ac4c6783fb013a033c1a392450d9e03b202ac005001619140e382250e920794326803500e200f4118804300fe1ce412f80551032015c0e08d6f052a0dd418782d50c39015e0028057238e03c48624057800a015c02e9209025a084a02ec00500ae017407890ea80bb0b9c1094055800a039c12b90eb21a20944862403d800a002c021802f0d1e54a4b8a863f0c8a071c04882bd037a00f43a480550dd6079413e98cf0efe1e2c1e186cf0e5a0a0a005c005008601fc02e812b001654a4b8a809901721de400286252c12192c2ba86030efd02e60028782813302243ae856f0171002e002805d01ce01fc021825701323ea4095800b21ce096486d412b824204ac07ec5071675002e002807f00ba039c021825701323ea4171856f1d5e1a6c87590d10f82002c006834d218a0d7c1d887ea81730014021868f2a5209cc3bf80450c06017e043805f096d0266002805d235e56ec3ae807f0112010c017901321b60264a9497152bfa43440af90c5047603f204cc0050eba404c86d90b1000a3abc2b785b502fe06041a883fd2146511486290e509d20f5428a90ed0816439c38380b880bb0014021807f00ba0fbc806809882570034082c759168903f62618b3a80bb001407e8d6f008601fc14a8261035a01740958819020904ae465899a820b00140d2908123a647e47f787c1047a003426140fd800a010c03f97150c5e02660d2808905c63fba02ac00505620a5418a857504be582201ec005060a172c14a40379c5638bc61f8e210afa2bba018c037285d00be0029207006248fc017900101e203cc8749091000a026405f8d6f00960c24158402f800a00f40209207006248fc34d923b319e55843ae81cd21d209748ed922d092600ba01ec005240e00c491f9091052a03bc10390e88063001401e9001240e03cc84880f121d20264018804b017d00f60028031240e00f409591f3052a0b84082809902fa476c30c805504c648ec9168377247217bc07e82d3061e1f74442801906860f6431a405580aa0416002812b00620114082816d23b5041600290e9240e47cc329803d0062082c30c97fb11361efc3e3834b0fca21cc91d922d043a490417c81fd05ea449c1a49221073a041419a85bf0e0e06da095c00502fa04ac8ed417d806201140b6c25d2d2d04ae002803101fa0aec8489207025603bc874412b800a03f409592c50fba481c173922d007a05b495d923482db001439e412b800a481c30c922d007a083cae592350e7a43a207ec03106964e4201ec005245a0014018803d0096481c118825304764004b4b91da807b001490382310062) (ReplayFast.packedGroup 6 0x31ec005866b2ece0b143578737117a1e843ca93d52a462bba033c001006a010c0168bab174a2e9c0338b87011616a463d8a5500f2137c3c692ef2cc203243798422811700045d586dd0bee0b0429980c510a605349778a5508da5982033c001006a2e9c5d28043175600b42f5899b029e19e43e2881680cb09c418d809280830004016804302ba01045ca806500022b7c03c8b95008605746fc8dfb016a204c40b814f1b8a14e406486f308490196000802d039e37e46fd8cf9016a4df46fe404180020102031c001174a0dec577405180f6009a027c11d029a1b741e981768083010c3ac815c806b1d64021800d17860004016815d001a104438f84c500162ef433584dd006a212c9bb806d2cc219e45b780c908ea1c1201ac5a3107e22dc2758737095612b43579659178d00b601a8043000200b43ac841c806b00d4016800d176d00d63aa802d80020104714843300022e8c71080b500a238940278c3d006a0b640168d9d024a018c57683ef02120e7c6b781f480c700040288e25174600b46ce812502d204fc0318dd113420b8c04481090359018e000802d1b3a01449d38e24805b00040288e25006a013c61e80411c522e8c710802d15da157c2b682d93242018c6e886a1195a50641e686af0345018e0008ba3006a013c61e80411c5238840168aed00a23894a418df7070e2352016c2d902ae073c153925d07de4b640868133272a032401681e70799014600085a9009e30f463d8aed00a20104714871d006a1d4c71386cb287200b4a0c8dd10312009a028c001008238a401a8ba31b3a046c0848e21005a02d406b8681065e54fa020c0011c4200b426e8ba31bee0e1c005866b100100d60008d5d00020144576804f187a2e8c4fc80411c52010c23a868f011600d49f3841d1bee17442c58153041a3892020c0011c4200b426e8ba300a202d42d387530e3a389c2b680031bee0e1c0cb8b5100821e6405080ad05c602240c240518002013c61e8ba30b4e073c31783ef08ca37dc67c8e292e0e0c140cb8e251c421d4c01685031c4e02d46a88003054e19ac33799110c59013e0008ba3070e00b4c6f8e2080831c842d68197082e186cc6787990496205201dc649061e09b2016c001085d009e000802d001a009c01d85a7195e130c3a98cb5196232b427d856300824ffc409810b095632cc8ff800280830004006811901ae21443c084c3318500f608e819480770004016800d00762f5c000800d195e262c658403b800200b40068cad195e2a1c0e78cf907de32cc0648cb10ab612b4b3084dd0405009e000802d001a32b46578cb7008632d465884c326fa32cc67c81c517ae053c0e78c95034a2a1c013817f00cd00c60a68a36805b000459d95dd00022cec0218104804f000401e838908222cea00ec041008a0a1a00dc01b075e062a00dc13b068e006c09d834701e9006e1548050800b00b41d5801a8007001402782af000a000c02780270062456c00c856d003a00ec02c8065000200340848e25024a018a032c00122b615b400e803b00b200c400680190852018c10085750eba01ec009828131225822031c2130372091c0db4059894a4912018c001001a456c0558019195a32bc2b6801d006200ec3b08cb2807716a4b2c869d012e0992013c003004e000402187c8804f009c01d80430eaa2eda01dc005004e000c3ae807b064e1a740ba402780022e8c0018b3b00f6001434e8001009e000c59d80590eba07fc0ba824700b9001600e8027000a0acc0eb40318852000408040058006013c0218019050e04c434f81f304f60c1c06792452a82093c10c80fc8007013c324801d0062013c0f980050006057c00e856d0c92006401382b30e1e00ec12d828b0436018c134403b827e052c0dc835902f9001600e856d0c92013c07581410061000e0f989a1003a15b43248231009e006401386f7000a000c1ac803b00620acc387980905b207042f8942f0f761ecc43987df04724a6498480ed043a0c340d34003800a19240f9801d0ada013c02180270dee026c01882b305d61c3c0d486a5000604fc19880650a4233e4156859928c606ec14240038006041a018c28702621a7c0e6830303a5000e11880030d320892001c5f100064a640f7888705861ecc01881f48137000417481d503b5001632481f3003a15b40278043004e06ac143818b000a082c15980a70e1e1a94107818d01de026c10385b507c906ae00080430032019410981ab136208020d5c213001a1d5453089b12edd063600081d5040d01961989244800717c494c8885110e1f2c3d98215000650ba027c211003a009c2b6804f0b520ecc32484b504b6089a027c56d009e265c3ff81f6809f15b4108802700ca07ac09f84a50a3a013c05f802b02f2055413b85570526188c0d540658422007401380650c9212d411386e30df50196108801d00ca09dc132826b0e21048603d807481fb0004090818d01f909de108801d004e09f415d82970c860a4a032c0010ada084400e8019004e09dc13e827b05760a4c321863d03960164286828500ca0c1410cc46504310a4e000869f06120164142427784ca09ac3874211803a05bc2b68277042207de4cb81f684ef15b400e8027056616a437d83b2842307cc00e82c904225b2c0078011009e09dc2e080e3050909de0f982112d96013c10c801880cb)))) (q (q (ReplayFast.packedGroup 6 0xb84c678575063e1df4865802701ee0aec37a40ff801a051c0bf81d1030a05d40db871d029a1b8422e802d0ac607bc0c680b5041a03fc0b99427022200643339523002103fe3c6879311821df43a182ed01fd07be00681d9807a06da0e8c147001a07440d480c783721b8422e871d0d021d0c464884f018d07460bf802d006b02d401a417f828e00340a58145043605f40b8c71d2a9200b2040c42b010105b605a81f124dd059e2b3807909ba18c43838097109a2104a4d848509e1051e0068006818f0464016403f842e0c3c0028229007e051a002c27d0009025e3c8820928ea05c204ad1351f6603c4853401d81121924a0c86c3061e00fc54e828b0039013600185710e220134364804f8bbe0bac113401b8bbe1974113400b8262062c3a5801b000a1a6434e80c700161d743dc95612f42085c1f783170396008404b401b87c20aaa002c5e30262177c2ec828b000a006c0984005809e02540c59561062a0c5c098800505d5013eb89802700ba04c42ef85d90bc6013c145415f82620a4413e40c784da009c0e880c707da059c7e940bd963e003405e400b84ce002a09dc04f0101029609d800d1709028e5b5800d02fd027e10081588103633c142808102f20ca40518287013e1a7c3c583c300a2192413180a505061d9c14440a58e020042040c285014a062c1cc82af010102960ec809f0d3a0294016878b02be134c079822e813f027c0968325016602dc083415f813e08840b6407f83de122c1da820303e642ca014c029051d017602e807f013e09340af407f84a6091c0ff405d80ba07f4124807e8443134c116421d82ee0034594421b94b200340a74219978a00340c241338b825e34099802a83d704040a2803d03d508563a9801080a301440164001800257c2010c0010041012600080488427000414d42118002090a0e1c001038505ee000817a841f0004211420d800210c2105c00111d505660008158822f000408b42078002237a102c0010b25080e00086a88403000421f41f7800208020f9c00105b907be0008a3c83d7000466841e78002334a0edc0012fcd075e000979e83ab000470c41d3800228020e6c0011241070600081d4837f000447741bb8002376a0dcc0011c6106de0008e2a835b00046cf41ab800230fa0d4c0011ba5069e00089fc834b00045d3418d800238ca0c4c0011b4106160008e3682ff00046b0417d80022bc20bbc001188105d60008dd482cb000471d415d8002375a0a7c00115dd052e0008ad0828b000457b414180022e5209dc0011b8904760008df88237000456f410b8002278a084c001170d041e0008ba4820b000452a410180022eb207ec001124503d6000891e81df00046a740ed8002357a075c0011ac5038e0008d44819f000455840c580022d92061c001164502f60008c20815b000462140a7800230ba050c0011801026e000847e812f000423d40938002359a045c0011c01020e0f081df01033f2c134802680df000447340678442044a027c00107f101060df83ba806f00045cd800d1bf500d606b831d00d900460208001006a2eac0278011188a637c01b401180660042027c001006a0e345d5404b800200d45d585a702ba1c7c0cb804f19f208aa01ac00102ba00340088041006e5c9401a8b2c808300045e1800d1c69004600080110faa2eac2d3815d032e0e3438f80371c6a02d40b28503049608ac2b385a92e8600b463d881115ea01e40c240118faa00046228011175500de00082048023000471785a51c6a00b40e280651c71002e47a8026800f000402080330b4e001c61f854118821374617841b16a241940054007800200cc00398d719f20104021802d032200440e28e2f0792374c378865f04f2005a008c001008238ac05a80112e2a37ecc4f8d60802300040208033000e635c71580b5008638d42d48cf906a2159c6ea8011026e00640408429078e01ba008c0012da626c4007801101c637ec20d8284800f00040208043006600b400381d50096064401b80010ade0c44021806704560f541e48d0b17d6261c6eb40678002010c0328e2f0792374c37886b51bf20e1466e871f04de002a025c0010086012a003c0010082010c019802d000e012e6228c3f0a8231049be8c42800f00040208043005a064400380379c6a38ac71980b5095a284c99f9402800f00040208311008600b40038e3900ca38ba003c02d098a01040c8831100660f242be80071a160db45f5806500e20514088804b0105001e0008043005a00dc6e993a10de2001a032c0b5305212b42854041806600b40008ba5174e13742628b2300862eacb6383c910a22e1c3d79715172a535c5b24033800201040338197006a010c20d80331c6a38bc26e800b0cd64542027c4dd0a06156c25680ad024d00ce00080670082106c0cb8035009e00cc2b385a9001619acbb380bd1baa45c46e940338002013c03380410836065c01a802d0066374c1ea85eb018500ce021806500660d9a027c00100ce010420d871f032e169c01a8043005a022c027806506ce140c509885310ba02b43b8952315e101960218c7b07de18bc2c58d6f00165b9405a869d0dd65aac128404f8002106c44783d51c561ad42d5804f15de31ec1f7862f0b16357c00596e525161bac37780650515022e00080670082106c38f81970b4e00d401685670b52) (q (ReplayFast.packedGroup 6 0x1c00681cf0bd6002404d809280c300d40018051018e15b40db802d007a01e40c686670b521b2c09c94190a4a022425e8075010205ba02fc051018e06bc0e08cf9005a07640c640558692000a028c035000601840bb8191006a010c0fd8185031a06dc05a802d00be12b402880552806007499f817b0a661cbc4814061854e00b402fc137031a04440ca81b680a300d402182a700aa01440db405580e201ec0408027061e0ae4047800505a101460bb954b0eee4a4c0ea81b4806b001c051402ba57e0a92014c0ed000e041a012c025006a00a411e8253228500a6012803500a24502012c231005600a4012869d026209ac0bc842d0e4600d402f402b806a00ac02a805f9f723ed411d8fbc80ab00ac1188025006a23e40748055228203cc8184055847a0146120915e805700d40158051228600ac02893bb2271014601a80512282091c8984051847608d489a402b806a01440158edd1dc208ec7724051846215bc044402b804a265c1188603006a0154015932702b60dfc31088f70c9500ae1188025008a180c02f8025008a265c301805500a206641a581e3006a09140c185df04fe09f41a3802b02c201fc172405584620222028c12f02aa061a01ac02500ee014431282312bda57f401a809500c20eac037805513ae1cc48ab4061811a01ca01ac99706961894af68061008a57f40f080e906d606cc13d806700690256118802500ee014404686252bda01bc04c408d932e0d2c31295ed2bfa078419d8339075606c2028c03700a200943128231011a5ba42e2825704a602c47db83f51f810236028808d0162094c057408d81f601dc11889d700a20f7c078847080a301dc1188051012a03ec4eb808c812b009431282312dd25da404a803680a302e403b80250c4a08c4afe80612bda0d2c4cb8037012a03a41b581b3006a458c19d8050812b02e48a4829507ea0eac8b1407780ee009489a915f049a3ee40b582ae80ef009403b869d026101de01282af04620094b74807702d6009203bc0950492091c7de4051806e0fcc0284025804a01dc8b3915f04b202947dc4025814e00948bd823f2285029e8b3846922bd029689e82310f11023605c873122d101de118807704aa44f406c823f0f12450a03bd13d22f6094c11d8fc50f12451a037c03700e60c2c14a807707ee02bc046825300de0972046c0af04aa0a72039c073006d01de17f914b215a00a418691750f9a1f2c3ee82d922ba06f48b6848d068645cc013915d04a63eec037c16b00ab1a740bc405180a20c04046981a80a3457402a805122e501560378055004d01be0b58807055d01568ae8fbb01f6092402a913680a3009c12a916c8097008c00a81df03c601dc0608382806f02942b385a9006e042c025802d00f2158c03780110b4601440a08007016a03bc9ff92b500050146028814a80df01443a9806e814b042c028806f009602ec3aa8141007a00b2048c6d303d901460218011009605a407f800701de029c028837d275e21743b8948b02860294881802680a3159c2d4805101fe001c07780a708ea024409a97672a51029e07f8043009605a407c81c119f20034025816906fa08149b3404b814e012c03780ef000e03fe0968140814f03fc01b804b00de010c00897150c5e029407c83c90059012e01680ff006e131408580a702ae073c1f78cf9019202ec3a984410095029e05380a50e7203e4103918a814f03fc3aa8141000e03bc38e810b006e029c05d8503001205042d280f9042215da053c0ff0282001c0778051038a029c0e781c881772e7400680ba81df2d8c00680ee82971d5403741478c7a132a096c04302471d64008411d8ab610ea032c5a502d9006e0f1801a809f178c02740538b4a0192014c02900a5015602a82ba82371d640dc411982960034528410b823a00345cc40ff8236003452940f99106029a063c17d001a296a05ec1b9001a2efa045c407028901f60dd800d172501be045800d174101a60df800d119d0146085800d123500d60e3807c803b06744149482800f00740038035001a0874c9781b6803b00d401b4007806a00dc20d8035000e00cc10c872108ae00340348197036e074c037816305b24f540918799101210143a9832b002215b437489a1003a01440c9821e80d300d400382d900d2073c10c809ba5b20852037c03500de0034106802d031205f40db80b5007a06341de83a1085204b2037c035000e0b6400681cf04264b6467c83ef036e35bc0c686d308420e7c05a827280db0ae40134035805a026c008814700da262c03780b50ea6003401a937d04160a840b2409b80da001c06b80b51342009c18f8051005a03e49e6966080db00340a381b9000e00b408c88510f021d4c00889a1074e009a003c00d000e03fc04d800d017a073c2d3806d035206ec3a996b50022212c9af814d02b901b604d800d018e03fc05e81cf0b4e026c006817119f20594036884b029b02d441f926f01ef12b401640bd813603dc05e811702e2056207bc09b001a03dca2487ab109e01b40dc86810e3a129a036c06d005903de04d819101ae00340d481bb0b4a1374340871d0812118204dc02d0136051c10c409b801a1ce40db80b501fe0b6404d81cf03b635bc67c818d0842530a04dc00d0e7206dc05a817508ba1c7416c80e70406087404d81912f22129c80a97110f56) (ReplayFast.packedGroup 6 0x7ec001800700921a042c2401d802a008400b84dd035e009467c802d002600acb30401b805a006600a8021002e137401184c52cc201e42b1884d10a200ac4198781002631ac26b85670b5218c425596593186025c05580b70e0e004436380cb0e2d005609187550086086400e808b002a032406a83ef022d005601680430eaa007404580bd04321374b30802b003633e40fd81cf0032000c20f801501ce0c8402b402ba5de12b42ad8126803b00b43aa8043043215b403c801d003616a4014801900060f5c00a809701ae00aa014c6cb0cce5964a0c813929aa00a200ec0790eaa010c10c84c5017a23fc41b801d0ee200c403e402b8ef65d2a014c4bd0976182c2d4856719f201d49c181810111009e00887530faa0032000c001041d00960008878804700040e640218002069200fc0010211006e0008bc8802f0004083401580022dc2009c0010581003e0008104801b0004080400b800203f2004c00101e9001e00080c4800b030c000c0090b4e00142d4856700020064214800f0022002c00980070d1e5c540d0802106821b44b6b825e800f001c0068035038a0282009c001002e16a463d805b27ce00ca007c5a9016a00b40008019000e00340308003038a028463d80cf00f262d41ed83c5007a009a005c001003216a421480b5005a00343a98185038a045c63d82f702890026009800d005200040d680550022005cb8a93e7006e06a4a8f81aa800b000400c84290016003c00280010032001c00680130da60184001800901d6140c09280b505fa07d405084a50a3a03941f7400b801e0014009800b016a08ca005c0010032001c00681e70d7a002a009c001001a00a405e80030429003e002800100320034021801103ce1b4c119800f016a00a41ea862f0aba63dc0d5400f8002010c3698019027e09840074005800200640068005027e07dc007800900221ae404840098002000c004802c801f0004003800d06ce002e00180ea800b002c00780050c1e0fba007c02d0016000400c8125000e003413086d32d7a000c0f284ad01d9002e0008058800b003413a840f0319000600298cf016610ac005866f005e1a741f1823700960004006812b038216d4158801100a200ac0c7844a8017001404080710166000400681ab038614dc0814005805a00142d485670002003c00293930d8a58c42b385a90252002c18784bd0026007c976828b0c7e09b2005c0050b52159c0008027004a07040698137025212f421692ed00160172007c137038216e2002c001001a0014056855b02ee06ac05a84ad298e204c0ca86af00f604440364005800a004400780270c6601ec0008007001a005435a98f1003603b41e48c6d035220bcb8a809f2f61005600683d51a160632007c005002200340078111002a0f545f5818c802b15840c886b500164cca007c30f033e066c136828702620274aa04005801e008c01d8015061e010401f8005023204340ee4041800e003401ec9a101c5005600780230076001c006802700f6005407580e3003a00a201dc00d03ae01a200ac015004e00f403d803a807b01ec0068d0b00bd00ee007800d029e0f542ad804d003618c463588d9105d005602180150179008e02180230322003400d83d51a4a06e2011c151001a0054676805e802b010c007800d028a05940298050801f00040b481c1001e00b403c803d002a003467c818c802b00040068d0b19f202b2007c00d036e00040b481c1001a06ac0a48191002a34243d48791001e33e41ea400f800200340d5814900224ecc013802902d2018c4498071001d006e00681b6802b00b42b18001008600340d381ab005206e40c880150352341c030401580f200040b481c1007e002c04480b0801f04ec1b04009800e003406780eb007a03b2000c001039e0024009856f00d6055c06e83ef08ca037c18281332ac2021c022818a801300040e78cf902ae001c00680ed006a03ac05a80090022497403888130059002601a800d000e005407640018012004400d85a7000200cc00980230152003a011c00d0002008c00980a90ea606ea011c0130b4e00343a980a9030a008c08d4033800e003406780ed01c600d4011c0b50aca16a4016952300f213143c9883502ce136200dc3670022003401b8153029e031c05a8015a6fa00b2009c023002a02fc070400f8ea6022a004c0010ada0024040803b004e004c36586c9001e006c31e870d0d3a1a6c09e82a302be09f4216838107165894087828c80371b24040856d0106013c1664013802600b403d869d00e9004e040856d0e1e020c15981210059003e0068061000e033c07680eb01ee0192004c56d3242004c37180890c92506406d86af0d9604f40e58009009e006c29798cf0316581c0fc80848013001c00680cf079a068c075400180120004374800f00271bec044400f800200dc20d86e90ada058c37d9483004e067401686e900f6064c2ab898f028e004c00780408017106c01b4001800211bc008800902c60034b8a85a70ea607a40a28185017a159405a8067005a07ac03c836727fe159c25596590a5a088c08980330d9a0a7c005406780120034000971500221d4c0a285a906ce054c01b4033817a02d4008800d028a15940c281e9005a07ac03c836727fe14242b386cd0d8a12ac113852d0c42057c0e54001800e003401980008013))) (q (ReplayFast.packedGroup 2 0x54422880388013000c0218011002a00842be8019000a03243794003802a002c00480170042003400d80c90002035406680d1000a0fbc007802d00f2158c01380030b4600a400984ad072a011c08e8517023e045433d867e803700b400a801b001e0074002800d0042005c26e966110a200ac3d78013004e) (q (ReplayFast.packedGroup 1 0x5401080170006000400396610032214400787af003a0014a6b80368007000c02180110ac2005400b8021006e5c5400f86dd0012003c317800501aa) (ReplayFast.packedGroup 0 0x5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39187 : (runProg 6 (evenMask 217) (s39187,get4 s39187 0) p39187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 54] [40] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,Z6852,(R u1 Z3 1)⟩,⟨Z930,(R Z4562 u103 103),(R Z7652 u88 88),Z930⟩,⟨Z1487,Z5225,Z1487,Z1487⟩,⟨(R u113 Z2551 113),(R Z5716 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z181,Z3773,(R Z6992 u92 92),Z181⟩,⟨Z1084,Z4939,Z1084,Z1084⟩,⟨(R Z1624 u93 93),(R Z5329 u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2807,Z5994,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),Z4100,Z7191,(R u1 Z408 1)⟩,⟨Z1186,(R Z5028 u100 100),Z1186,Z1186⟩,⟨Z2102,(R Z5458 u93 93),Z2102,Z2102⟩,⟨(R u64 Z3065 64),Z6330,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z602,(R Z4284 u102 102),(R Z7363 u16 16),Z602⟩,⟨Z1342,(R Z5124 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2309 45),(R Z5587 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3399,Z6646,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z6902,(R u65 Z28 65)⟩,⟨Z979,(R Z4637 u102 102),Z7701,Z979⟩,⟨Z1533,Z5248,Z1533,Z1533⟩,⟨(R u113 Z2603 113),(R (R Z5753 u100 100) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3842,(R Z7037 u16 16),(R u65 Z231 65)⟩,⟨Z1105,(R Z4958 u102 102),Z1105,Z1105⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5362,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2902 49),Z6102,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z475,(R Z4150 u78 78),Z7257,Z475⟩,⟨(R u8 Z1209 8),(R (R Z5062 u78 78) u93 93),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2200,(R Z5485 u102 102),Z2200,Z2200⟩,⟨(R u45 Z3121 45),Z6406,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z688,Z4360,(R Z7425 u88 88),Z688⟩,⟨Z1371,(R (R Z5147 u78 78) u93 93),Z1371,Z1371⟩,⟨(R u45 Z2336 45),(R Z5610 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z6728,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R Z6928 u16 16),(R u65 Z62 65)⟩,⟨Z997,Z4690,Z7792,Z997⟩,⟨Z1576,(R Z5270 u103 103),Z1576,Z1576⟩,⟨Z2663,(R (R Z5793 u100 100) u102 102),Z2663,Z2663⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3880,(R Z7083 u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1130,Z4981,Z1130,Z1130⟩,⟨(R Z1782 u102 102),(R Z5394 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2975,Z6174,Z2975,Z2975⟩⟩,⟨⟨(R Z510 u78 78),Z4192,(R (R Z7308 u16 16) u88 88),(R Z510 u78 78)⟩,⟨(R Z1302 u93 93),(R (R Z5081 u78 78) u103 103),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2224 43),Z5520,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3220 64),Z6497,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z758,Z4446,Z7481,Z758⟩,⟨Z1414,(R (R Z5172 u78 78) u103 103),Z1414,Z1414⟩,⟨(R u49 Z2493 49),Z5642,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3501,(R Z6771 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z6961 u92 92),(R u65 Z117 65)⟩,⟨Z1025,(R Z4920 u78 78),Z1025,Z1025⟩,⟨Z1592,Z5300,Z1592,Z1592⟩,⟨(R u113 Z2719 113),(R Z5851 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4068,(R Z7135 u92 92),(R Z347 u72 72)⟩,⟨Z1152,(R (R Z5003 u93 93) u100 100),Z1152,Z1152⟩,⟨(R (R Z1939 u102 102) u103 103),(R Z5435 u102 102),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R u43 Z3018 43),(R (R Z6246 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4226 u103 103),(R (R Z7334 u16 16) u88 88),(R u107 Z556 107)⟩,⟨Z1319,(R Z5103 u78 78),Z1319,Z1319⟩,⟨(R u43 Z2250 43),(R Z5544 u103 103),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3321,(R Z6562 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4503,(R Z7569 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1430,Z5205,Z1430,Z1430⟩,⟨(R u113 Z2516 113),(R Z5677 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,(R (R Z6819 u88 88) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z6879,(R u1 Z12 1)⟩,⟨Z934,Z4578,(R Z7657 u88 88),Z934⟩,⟨Z1519,Z5232,Z1519,Z1519⟩,⟨(R u113 Z2555 113),(R (R Z5722 u93 93) u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3795,(R Z6999 u92 92),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1093 u93 93),(R Z4943 u100 100),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u64 Z1632 64),(R Z5344 u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u120 Z2817 120),Z6010,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u78 78),Z7200,(R u65 Z437 65)⟩,⟨Z1190,(R Z5035 u102 102),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5465 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3071 64),Z6350,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4318,(R Z7368 u16 16),(R Z615 u92 92)⟩,⟨Z1352,(R (R Z5129 u78 78) u100 100),Z1352,Z1352⟩,⟨(R u109 Z2314 109),(R Z5591 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z6690,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z6908,(R u65 Z32 65)⟩,⟨Z984,(R Z4645 u102 102),(R Z7734 u92 92),Z984⟩,⟨(R u62 Z1538 62),Z5252,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2614 113),(R Z5760 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3859,(R Z7054 u16 16),Z244⟩,⟨Z1109,Z4965,Z1109,Z1109⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5370 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2934 113),Z6126,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,(R (R Z4156 u78 78) u100 100),Z7262,Z483⟩,⟨(R Z1223 u56 56),(R (R Z5066 u78 78) u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2204,(R Z5493 u103 103),Z2204,Z2204⟩,⟨(R (R Z3153 u93 93) u126 126),Z6422,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4380 u93 93),(R Z7434 u92 92),(R Z695 u16 16)⟩,⟨Z1385,(R Z5151 u78 78),Z1385,Z1385⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z5617 u100 100) u102 102),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3463,Z6739,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z6934 u88 88),(R u65 Z66 65)⟩,⟨Z1001,(R Z4905 u78 78),Z1001,Z1001⟩,⟨Z1580,(R (R Z5277 u100 100) u102 102),Z1580,Z1580⟩,⟨(R u120 Z2672 120),(R (R Z5801 u100 100) u103 103),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z300,Z3884,Z7098,Z300⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨(R u43 Z1802 43),Z5407,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2987,Z6190,Z2987,Z2987⟩⟩,⟨⟨(R u43 Z519 43),Z4202,(R (R Z7320 u16 16) u88 88),(R u43 Z519 43)⟩,⟨Z1307,(R Z5088 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2229 107),Z5526,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6514,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z775 u111 111),Z4459,(R Z7507 u88 88),(R Z775 u111 111)⟩,⟨Z1418,(R Z5182 u78 78),Z1418,Z1418⟩,⟨(R u49 Z2500 49),(R (R Z5655 u93 93) u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3508,(R Z6777 u16 16),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,Z6966,(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),Z4924,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1606,Z5314,Z1606,Z1606⟩,⟨Z2731,Z5953,Z2731,Z2731⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4076,Z7141,(R (R Z351 u72 72) u103 103)⟩,⟨Z1156,(R Z5009 u93 93),Z1156,Z1156⟩,⟨Z1962,(R Z5443 u93 93),Z1962,Z1962⟩,⟨(R u107 Z3035 107),(R Z6261 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z565,Z4231,(R (R Z7339 u16 16) u88 88),Z565⟩,⟨Z1323,(R (R Z5107 u78 78) u102 102),Z1323,Z1323⟩,⟨(R u107 Z2271 107),(R (R Z5552 u100 100) u103 103),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3325,Z6586,Z3325,Z3325⟩⟩,⟨⟨Z904,(R (R Z4522 u93 93) u102 102),(R Z7574 u88 88),Z904⟩,⟨Z1434,Z5210,Z1434,Z1434⟩,⟨(R u113 Z2521 113),(R Z5684 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3559,(R Z6825 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z6891 u92 92),(R u65 Z20 65)⟩,⟨Z958,(R (R Z4592 u100 100) u102 102),(R Z7680 u88 88),Z958⟩,⟨(R u62 Z1523 62),Z5237,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2574,(R (R Z5729 u93 93) u102 102),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3811,Z7005,(R u1 Z200 1)⟩,⟨Z1097,Z4949,Z1097,Z1097⟩,⟨(R u64 Z1640 64),Z5351,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2828,(R Z6037 u16 16),Z2828,Z2828⟩⟩,⟨⟨Z459,(R Z4132 u78 78),(R Z7231 u88 88),Z459⟩,⟨Z1194,Z5044,Z1194,Z1194⟩,⟨Z2155,Z5472,Z2155,Z2155⟩,⟨(R (R Z3100 u92 92) u128 128),Z6366,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4338 u102 102),Z7402,(R u45 Z622 45)⟩,⟨(R Z1356 u92 92),(R Z5135 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2323 109),(R Z5598 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R Z6715 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R Z6918 u16 16),(R u1 Z38 1)⟩,⟨Z989,(R Z4650 u103 103),(R Z7739 u92 92),Z989⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R Z5259 u93 93) u100 100),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨Z2628,(R Z5767 u102 102),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z258 8),Z3866,(R Z7059 u16 16),(R u8 Z258 8)⟩,⟨Z1113,Z4969,Z1113,Z1113⟩,⟨Z1744,(R Z5375 u103 103),Z1744,Z1744⟩,⟨(R u62 Z2947 62),Z6137,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z495,(R (R Z4164 u78 78) u103 103),(R Z7293 u16 16),Z495⟩,⟨Z1275,(R Z5073 u78 78),Z1275,Z1275⟩,⟨(R u43 Z2212 43),Z5509,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6442,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4400,(R Z7444 u92 92),(R Z746 u16 16)⟩,⟨Z1403,(R (R (R Z5158 u78 78) u100 100) u103 103),Z1403,Z1403⟩,⟨(R u112 (R u104 Z2472 104) 112),(R (R Z5625 u102 102) u103 103),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,⟨Z3488,Z6757,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z6938,(R u65 Z70 65)⟩,⟨Z1005,(R Z4909 u78 78),Z1005,Z1005⟩,⟨Z1584,(R Z5284 u100 100),Z1584,Z1584⟩,⟨(R u49 Z2688 49),(R (R Z5817 u102 102) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4052 u78 78),(R Z7109 u88 88),(R u8 Z307 8)⟩,⟨(R Z1144 u88 88),Z4992,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1847,(R Z5422 u100 100),Z1847,Z1847⟩,⟨(R Z2994 u126 126),Z6206,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4210 u93 93),(R Z7324 u16 16),(R u43 Z531 43)⟩,⟨Z1311,(R Z5092 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2234 107),(R (R Z5533 u93 93) u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3263 u111 111),(R Z6533 u92 92),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u112 Z813 112),(R Z4472 u93 93),Z7513,(R u112 Z813 112)⟩,⟨Z1422,Z5195,Z1422,Z1422⟩,⟨(R u113 Z2507 113),(R Z5663 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3522,Z6784,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3738,(R Z6973 u88 88),Z141⟩,⟨Z1044,(R Z4928 u100 100),Z1044,Z1044⟩,⟨Z1616,(R Z5318 u100 100),Z1616,Z1616⟩,⟨(R Z2757 u56 56),(R Z5966 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z359 8),Z4084,Z7156,(R u8 Z359 8)⟩,⟨Z1161,(R Z5014 u103 103),Z1161,Z1161⟩,⟨(R Z1967 u40 40),(R Z5447 u103 103),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u107 Z3044 107),Z6294,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4244,(R Z7345 u16 16),(R Z586 u16 16)⟩,⟨Z1327,(R Z5114 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2278 107),(R Z5560 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3339,Z6602,Z3339,Z3339⟩⟩,⟨⟨Z908,(R Z4532 u93 93),Z7600,Z908⟩,⟨Z1439,(R Z5214 u102 102),Z1439,Z1439⟩,⟨(R u49 Z2526 49),(R Z5692 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z6840 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z6896,(R u65 Z24 65)⟩,⟨Z968,(R Z4620 u100 100),(R Z7689 u92 92),Z968⟩,⟨(R u62 Z1528 62),Z5241,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2588 49),(R (R Z5737 u93 93) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,Z7018,(R u65 Z221 65)⟩,⟨Z1101,Z4954,Z1101,Z1101⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5355 u102 102),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6065,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z470,(R Z4144 u78 78),Z7240,Z470⟩,⟨(R Z1199 u88 88),(R Z5058 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R Z5478 u100 100),Z2177,Z2177⟩,⟨(R (R Z3104 u92 92) u128 128),Z6386,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4346,Z7414,(R u45 Z634 45)⟩,⟨Z1360,(R (R (R Z5140 u78 78) u93 93) u102 102),Z1360,Z1360⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5605 u93 93),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3451,(R Z6721 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z6922 u16 16) u92 92),(R u1 Z42 1)⟩,⟨Z993,Z4681,Z7778,Z993⟩,⟨Z1572,(R Z5265 u93 93),Z1572,Z1572⟩,⟨(R Z2653 u56 56),Z5776,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z267,Z3875,(R Z7064 u16 16),Z267⟩,⟨Z1126,Z4976,Z1126,Z1126⟩,⟨(R (R Z1778 u100 100) u102 102),(R Z5384 u100 100),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨Z2962,Z6154,Z2962,Z2962⟩⟩,⟨⟨Z505,(R Z4180 u78 78),(R (R Z7297 u16 16) u92 92),Z505⟩,⟨Z1283,(R (R Z5077 u78 78) u93 93),Z1283,Z1283⟩,⟨(R u43 Z2217 43),(R Z5513 u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3211,(R Z6458 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z750,Z4432,Z7454,Z750⟩,⟨(R Z1409 u92 92),(R (R (R Z5165 u78 78) u102 102) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z5632 u103 103),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,⟨Z3495,(R (R Z6767 u16 16) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R Z6947 u88 88),(R u1 Z100 1)⟩,⟨Z1009,(R (R Z4913 u78 78) u102 102),Z1009,Z1009⟩,⟨Z1588,(R Z5291 u102 102),Z1588,Z1588⟩,⟨(R u113 Z2712 113),(R Z5827 u102 102),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,Z4059,Z7119,Z318⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨(R Z1862 u40 40),Z5428,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2998 u126 126),Z6226,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4218 u100 100),(R Z7329 u16 16),(R u107 Z547 107)⟩,⟨Z1315,(R Z5096 u78 78),Z1315,Z1315⟩,⟨Z2242,(R Z5539 u93 93),Z2242,Z2242⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6542 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4484 u102 102),Z7531,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1426,(R Z5199 u100 100),Z1426,Z1426⟩,⟨(R u113 Z2511 113),Z5669,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z6797,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3763,(R Z6978 u88 88),(R u8 Z159 8)⟩,⟨Z1068,Z4934,Z1068,Z1068⟩,⟨(R Z1620 u93 93),Z5324,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨Z2787,(R Z5982 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4092 u102 102),(R Z7177 u16 16),(R (R u8 Z376 8) u40 40)⟩,⟨Z1167,(R (R Z5021 u100 100) u102 102),Z1167,Z1167⟩,⟨(R Z2018 u40 40),(R Z5454 u93 93),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z3056,Z6313,Z3056,Z3056⟩⟩,⟨⟨(R Z590 u16 16),Z4256,(R (R Z7354 u16 16) u92 92),(R Z590 u16 16)⟩,⟨Z1338,(R (R Z5118 u78 78) u100 100),Z1338,Z1338⟩,⟨(R u45 Z2300 45),(R Z5569 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3393,Z6622,Z3393,Z3393⟩⟩,⟨⟨Z923,(R Z4554 u100 100),(R (R Z7643 u88 88) u92 92),Z923⟩,⟨Z1477,Z5221,Z1477,Z1477⟩,⟨(R u49 Z2531 49),(R (R Z5709 u93 93) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3574,(R Z6845 u92 92),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,Z6853,(R u1 Z4 1)⟩,⟨Z931,(R Z4564 u103 103),(R Z7653 u88 88),Z931⟩,⟨Z1488,(R Z5226 u100 100),Z1488,Z1488⟩,⟨(R u113 Z2552 113),(R (R (R Z5717 u93 93) u100 100) u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3774,(R Z6993 u92 92),(R Z188 u72 72)⟩,⟨(R Z1089 u93 93),Z4940,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1625,Z5330,Z1625,Z1625⟩,⟨(R Z2809 u56 56),Z5995,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z4112,(R Z7192 u92 92),(R u1 Z411 1)⟩,⟨Z1187,(R (R Z5029 u102 102) u103 103),Z1187,Z1187⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5461 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,Z6334,Z3067,Z3067⟩⟩,⟨⟨(R Z612 u92 92),Z4292,(R Z7365 u16 16),(R Z612 u92 92)⟩,⟨Z1343,(R Z5126 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2310 45),Z5588,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3412,Z6674,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z6904,(R u65 Z29 65)⟩,⟨Z980,(R Z4638 u102 102),Z7702,Z980⟩,⟨(R u62 Z1534 62),(R Z5249 u100 100),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2604 113),(R (R Z5754 u100 100) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7044,(R u65 Z232 65)⟩,⟨Z1106,(R Z4959 u103 103),Z1106,Z1106⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5363 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2921 113),Z6110,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,(R Z4151 u78 78),Z7258,Z477⟩,⟨(R u8 Z1213 8),(R Z5063 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2201,(R Z5487 u102 102),Z2201,Z2201⟩,⟨(R u45 Z3124 45),(R Z6410 u92 92),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z692 u16 16),Z4374,(R Z7426 u88 88),(R Z692 u16 16)⟩,⟨Z1381,(R (R Z5148 u78 78) u100 100),Z1381,Z1381⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5611,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3458,(R Z6732 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z6929 u16 16),(R u65 Z63 65)⟩,⟨Z998,Z4691,Z7810,Z998⟩,⟨Z1577,Z5271,Z1577,Z1577⟩,⟨(R u120 Z2665 120),(R (R Z5795 u100 100) u102 102),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3881,(R Z7085 u92 92),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1131,(R Z4982 u100 100),Z1131,Z1131⟩,⟨Z1784,(R Z5396 u102 102),Z1784,Z1784⟩,⟨Z2976,Z6178,Z2976,Z2976⟩⟩,⟨⟨(R Z511 u78 78),Z4194,(R (R Z7310 u16 16) u92 92),(R Z511 u78 78)⟩,⟨Z1304,(R Z5082 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2225 43),(R Z5521 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,Z6498,Z3237,Z3237⟩⟩,⟨⟨(R Z772 u111 111),Z4448,Z7492,(R Z772 u111 111)⟩,⟨Z1415,(R (R Z5175 u78 78) u103 103),Z1415,Z1415⟩,⟨(R u49 Z2495 49),Z5651,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,(R Z6772 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z6962,(R u65 Z118 65)⟩,⟨Z1031,Z4921,Z1031,Z1031⟩,⟨Z1603,Z5302,Z1603,Z1603⟩,⟨(R u113 Z2720 113),Z5861,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4070,Z7137,(R (R Z348 u72 72) u103 103)⟩,⟨Z1153,(R (R Z5004 u93 93) u102 102),Z1153,Z1153⟩,⟨Z1949,(R Z5436 u103 103),Z1949,Z1949⟩,⟨(R u107 Z3028 107),(R Z6250 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4228 u103 103),(R (R Z7335 u16 16) u88 88),(R u107 Z557 107)⟩,⟨Z1320,(R (R Z5104 u78 78) u93 93),Z1320,Z1320⟩,⟨(R u43 Z2251 43),Z5545,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3322,Z6570,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4514 u93 93),(R Z7570 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1431,Z5207,Z1431,Z1431⟩,⟨(R u113 Z2517 113),(R Z5679 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3553,(R Z6820 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z6884,(R u1 Z16 1)⟩,⟨Z936,Z4580,(R Z7658 u88 88),Z936⟩,⟨Z1520,Z5234,Z1520,Z1520⟩,⟨(R u113 Z2556 113),(R (R Z5724 u93 93) u100 100),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3797,Z7001,(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1094 u93 93),(R Z4944 u102 102),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u64 Z1634 64),(R Z5345 u103 103),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2818 120),Z6014,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4126 u78 78),(R Z7215 u88 88),(R u65 Z440 65)⟩,⟨Z1191,(R Z5036 u103 103),Z1191,Z1191⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5466 u103 103),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3076,(R Z6354 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R Z616 u92 92),Z4320,(R Z7390 u16 16),(R Z616 u92 92)⟩,⟨Z1353,(R (R Z5130 u78 78) u102 102),Z1353,Z1353⟩,⟨(R u109 Z2316 109),Z5592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3418,Z6694,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z6910,(R u65 Z34 65)⟩,⟨Z985,(R Z4646 u102 102),(R Z7736 u92 92),Z985⟩,⟨(R u62 Z1539 62),Z5255,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2616 113),(R (R Z5761 u102 102) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3860,(R (R Z7056 u16 16) u88 88),Z247⟩,⟨Z1110,Z4966,Z1110,Z1110⟩,⟨Z1731,(R Z5372 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2937 113),(R Z6130 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z484,(R (R Z4158 u78 78) u102 102),Z7263,Z484⟩,⟨Z1254,(R Z5067 u78 78),Z1254,Z1254⟩,⟨Z2205,Z5496,Z2205,Z2205⟩,⟨(R u62 Z3167 62),Z6430,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨Z696,Z4384,Z7435,Z696⟩,⟨Z1397,(R Z5154 u78 78),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5619 u100 100),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3464,(R Z6748 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,Z6935,(R u65 Z67 65)⟩,⟨Z1002,(R Z4906 u78 78),Z1002,Z1002⟩,⟨Z1581,(R (R Z5278 u100 100) u103 103),Z1581,Z1581⟩,⟨(R Z2678 u100 100),(R Z5804 u100 100),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨(R u8 Z302 8),Z3885,Z7099,(R u8 Z302 8)⟩,⟨Z1141,Z4988,Z1141,Z1141⟩,⟨(R (R Z1833 u100 100) u103 103),Z5418,(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z2988,(R Z6194 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u43 Z521 43),Z4204,(R Z7321 u16 16),(R u43 Z521 43)⟩,⟨Z1308,(R Z5089 u78 78),Z1308,Z1308⟩,⟨(R u107 Z2230 107),Z5529,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6518,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z776 u111 111),Z4460,(R Z7508 u88 88),(R Z776 u111 111)⟩,⟨Z1419,(R Z5191 u78 78),Z1419,Z1419⟩,⟨(R u49 Z2502 49),(R Z5657 u93 93),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3517,Z6779,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z6967,(R u65 Z128 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4925,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1607,Z5315,Z1607,Z1607⟩,⟨Z2734,Z5954,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u103 103),(R Z4078 u93 93),Z7142,(R Z352 u103 103)⟩,⟨Z1157,(R Z5011 u93 93),Z1157,Z1157⟩,⟨(R Z1964 u40 40),Z5444,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u107 Z3037 107),(R Z6274 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z568,Z4232,(R (R Z7341 u16 16) u88 88),Z568⟩,⟨Z1324,(R (R Z5108 u78 78) u103 103),Z1324,Z1324⟩,⟨(R u107 Z2272 107),(R Z5553 u100 100),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3326,Z6590,Z3326,Z3326⟩⟩,⟨⟨Z905,(R (R Z4524 u93 93) u102 102),Z7579,Z905⟩,⟨Z1435,(R Z5211 u93 93),Z1435,Z1435⟩,⟨(R u49 Z2523 49),(R Z5686 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3560,(R Z6829 u92 92),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,Z6892,(R u65 Z21 65)⟩,⟨Z959,(R (R Z4596 u100 100) u103 103),(R Z7683 u88 88),Z959⟩,⟨Z1525,(R Z5238 u100 100),Z1525,Z1525⟩,⟨Z2575,(R (R Z5731 u93 93) u102 102),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3813,Z7006,(R u1 Z206 1)⟩,⟨Z1098,Z4951,Z1098,Z1098⟩,⟨(R u64 Z1643 64),(R Z5352 u93 93),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2831,Z6050,Z2831,Z2831⟩⟩,⟨⟨Z460,(R Z4138 u78 78),(R Z7234 u88 88),Z460⟩,⟨(R Z1196 u88 88),Z5046,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R (R Z5473 u100 100) u102 102),Z2174,Z2174⟩,⟨(R (R Z3101 u92 92) u128 128),Z6370,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4340 u102 102),Z7406,(R u45 Z625 45)⟩,⟨(R Z1357 u92 92),(R Z5137 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z5600 u93 93) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3436,Z6716,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R Z6919 u16 16),(R u1 Z39 1)⟩,⟨Z990,(R Z4652 u103 103),(R Z7752 u92 92),Z990⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R Z5260 u93 93) u102 102),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨Z2648,(R Z5768 u103 103),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z261 8),Z3868,(R Z7060 u16 16),(R u8 Z261 8)⟩,⟨Z1114,(R Z4970 u100 100),Z1114,Z1114⟩,⟨Z1754,Z5376,Z1754,Z1754⟩,⟨(R u62 Z2952 62),Z6138,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z499,(R Z4166 u78 78),(R Z7294 u16 16),Z499⟩,⟨Z1276,(R Z5074 u78 78),Z1276,Z1276⟩,⟨(R u43 Z2213 43),(R Z5510 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 (R u62 Z3174 62) 64),(R Z6450 u88 88),(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4426 u93 93),(R Z7448 u92 92),(R Z747 u16 16)⟩,⟨Z1404,(R (R Z5159 u78 78) u100 100),Z1404,Z1404⟩,⟨(R u112 Z2474 112),(R Z5626 u102 102),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3489,(R Z6764 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z6941,(R u65 Z71 65)⟩,⟨Z1006,(R (R Z4910 u78 78) u93 93),Z1006,Z1006⟩,⟨Z1585,(R (R Z5285 u102 102) u103 103),Z1585,Z1585⟩,⟨(R u49 Z2694 49),(R (R Z5820 u102 102) u103 103),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4054,(R Z7110 u88 88),(R u8 Z308 8)⟩,⟨(R Z1145 u88 88),(R Z4993 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,(R Z5423 u102 102),Z1853,Z1853⟩,⟨(R Z2995 u126 126),Z6214,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4212 u93 93),(R Z7325 u16 16),(R u43 Z532 43)⟩,⟨Z1312,(R (R Z5093 u78 78) u100 100),Z1312,Z1312⟩,⟨(R u107 Z2239 107),(R (R Z5534 u93 93) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6534 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u112 Z822 112),Z4474,(R Z7522 u92 92),(R u112 Z822 112)⟩,⟨Z1423,Z5196,Z1423,Z1423⟩,⟨(R u113 Z2508 113),(R Z5664 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3524,Z6788,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z149,Z3739,(R Z6974 u88 88),Z149⟩,⟨Z1063,(R Z4929 u102 102),Z1063,Z1063⟩,⟨Z1617,(R Z5319 u102 102),Z1617,Z1617⟩,⟨(R u120 Z2764 120),Z5970,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4086 u100 100),(R Z7173 u16 16),(R u8 Z365 8)⟩,⟨Z1164,Z5015,Z1164,Z1164⟩,⟨(R Z1969 u40 40),Z5448,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u107 Z3045 107),Z6298,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4250,(R Z7348 u16 16),(R Z587 u16 16)⟩,⟨Z1329,(R Z5115 u78 78),Z1329,Z1329⟩,⟨(R u45 Z2297 45),(R Z5563 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3345,Z6610,Z3345,Z3345⟩⟩,⟨⟨Z920,(R Z4542 u93 93),Z7601,Z920⟩,⟨Z1467,(R Z5215 u103 103),Z1467,Z1467⟩,⟨(R u49 Z2528 49),Z5695,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,(R Z6841 u92 92),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z6897,(R u65 Z25 65)⟩,⟨Z969,(R (R Z4624 u102 102) u103 103),(R Z7695 u92 92),Z969⟩,⟨(R u62 Z1529 62),Z5244,(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u49 Z2590 49),(R Z5740 u93 93),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7020,(R u65 Z225 65)⟩,⟨Z1102,(R Z4955 u93 93),Z1102,Z1102⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5356 u103 103),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6066,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z471,(R (R Z4146 u78 78) u93 93),Z7246,Z471⟩,⟨(R u8 Z1204 8),(R Z5059 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2178,(R Z5480 u100 100),Z2178,Z2178⟩,⟨Z3105,Z6390,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),Z4348,Z7415,(R u109 Z657 109)⟩,⟨Z1361,(R (R (R Z5141 u78 78) u93 93) u103 103),Z1361,Z1361⟩,⟨Z2329,(R Z5607 u93 93),Z2329,Z2329⟩,⟨Z3452,Z6722,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R Z6923 u16 16),(R u1 Z43 1)⟩,⟨Z994,Z4683,Z7787,Z994⟩,⟨Z1573,(R Z5267 u93 93),Z1573,Z1573⟩,⟨(R Z2654 u56 56),Z5778,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z272,Z3877,(R Z7066 u16 16),Z272⟩,⟨Z1127,Z4978,Z1127,Z1127⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z5387 u100 100),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u62 Z2963 62),Z6157,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4186 u78 78),(R Z7298 u16 16),(R Z506 u78 78)⟩,⟨Z1284,(R Z5078 u78 78),Z1284,Z1284⟩,⟨(R u43 Z2218 43),(R Z5514 u103 103),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3213 64),(R Z6478 u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z752,(R Z4438 u102 102),Z7456,Z752⟩,⟨(R Z1410 u92 92),(R (R Z5166 u78 78) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2490 49),(R Z5635 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,(R Z6768 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z113,Z3713,Z6950,Z113⟩,⟨Z1012,(R (R Z4914 u78 78) u103 103),Z1012,Z1012⟩,⟨Z1589,(R Z5292 u103 103),Z1589,Z1589⟩,⟨(R u113 Z2713 113),(R Z5836 u102 102),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z4062,(R Z7128 u92 92),Z320⟩,⟨Z1149,Z4999,Z1149,Z1149⟩,⟨(R Z1863 u40 40),Z5430,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2999,(R Z6234 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z548 107),(R Z4220 u100 100),(R Z7330 u16 16),(R u107 Z548 107)⟩,⟨Z1316,(R Z5099 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R Z5541 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),(R Z6550 u92 92),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4488 u103 103),Z7535,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1427,(R Z5200 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2512 113),Z5671,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,Z6801,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3765,(R Z6979 u88 88),(R u8 Z160 8)⟩,⟨Z1071,Z4936,Z1071,Z1071⟩,⟨(R Z1621 u93 93),Z5326,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2801,Z5986,Z2801,Z2801⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4094 u103 103),(R Z7179 u16 16),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1172,(R (R Z5022 u100 100) u103 103),Z1172,Z1172⟩,⟨(R Z2020 u40 40),(R (R Z5455 u93 93) u100 100),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u64 Z3059 64),Z6314,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4266,(R (R Z7357 u16 16) u92 92),(R Z591 u16 16)⟩,⟨Z1339,(R (R Z5119 u78 78) u102 102),Z1339,Z1339⟩,⟨(R u45 Z2301 45),Z5574,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3394,Z6634,Z3394,Z3394⟩⟩,⟨⟨Z924,(R Z4556 u100 100),(R (R Z7647 u88 88) u92 92),Z924⟩,⟨Z1478,Z5222,Z1478,Z1478⟩,⟨(R u49 Z2532 49),(R (R Z5710 u93 93) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,(R Z6846 u92 92),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z6854,(R u1 Z8 1)⟩,⟨Z932,Z4566,(R Z7655 u88 88),Z932⟩,⟨Z1489,(R Z5227 u102 102),Z1489,Z1489⟩,⟨(R u113 Z2553 113),(R (R (R Z5718 u93 93) u100 100) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3793,(R Z6996 u92 92),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1090 u93 93),(R Z4941 u93 93),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1627,(R Z5331 u100 100),Z1627,Z1627⟩,⟨(R Z2810 u56 56),Z5998,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,Z7193,(R u1 Z414 1)⟩,⟨Z1188,(R Z5030 u102 102),Z1188,Z1188⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5463 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3068,Z6338,Z3068,Z3068⟩⟩,⟨⟨Z613,Z4314,(R Z7366 u16 16),Z613⟩,⟨Z1350,(R (R Z5127 u78 78) u93 93),Z1350,Z1350⟩,⟨(R u45 Z2311 45),(R Z5589 u100 100),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3413,Z6678,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z6905 u88 88),(R u65 Z30 65)⟩,⟨Z982,(R Z4639 u102 102),Z7703,Z982⟩,⟨(R u62 Z1535 62),(R Z5250 u102 102),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u113 Z2605 113),(R Z5755 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7051,(R u65 Z237 65)⟩,⟨Z1107,Z4960,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5364 u93 93) u100 100),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2924 113),Z6114,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z478,(R Z4152 u78 78),Z7260,Z478⟩,⟨(R u8 Z1215 8),(R (R Z5064 u78 78) u100 100),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2202,(R Z5488 u103 103),Z2202,Z2202⟩,⟨(R u109 Z3143 109),Z6414,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4376,(R Z7429 u88 88),(R Z693 u16 16)⟩,⟨Z1382,(R (R Z5149 u78 78) u102 102),Z1382,Z1382⟩,⟨(R u45 Z2338 45),Z5614,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,(R Z6736 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z6930 u16 16),(R u65 Z64 65)⟩,⟨Z999,Z4692,Z999,Z999⟩,⟨Z1578,Z5274,Z1578,Z1578⟩,⟨(R u120 Z2667 120),(R (R Z5796 u100 100) u103 103),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3882,Z7086,(R (R Z298 u78 78) u102 102)⟩,⟨Z1138,(R Z4983 u102 102),Z1138,Z1138⟩,⟨(R u43 Z1789 43),(R Z5400 u103 103),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2982,Z6182,Z2982,Z2982⟩⟩,⟨⟨Z512,Z4196,(R Z7311 u16 16),Z512⟩,⟨(R Z1305 u93 93),(R Z5085 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2226 107),Z5522,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3250,Z6502,Z3250,Z3250⟩⟩,⟨⟨(R Z773 u111 111),Z4457,(R (R Z7502 u88 88) u92 92),(R Z773 u111 111)⟩,⟨Z1416,(R (R Z5177 u78 78) u103 103),Z1416,Z1416⟩,⟨(R u49 Z2496 49),(R Z5653 u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,(R Z6774 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,Z6963,(R u65 Z125 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4922,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1604,Z5311,Z1604,Z1604⟩,⟨(R u113 Z2725 113),Z5903,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4072,Z7138,(R (R Z349 u72 72) u103 103)⟩,⟨Z1154,(R (R Z5005 u93 93) u103 103),Z1154,Z1154⟩,⟨Z1950,Z5437,Z1950,Z1950⟩,⟨(R u107 Z3031 107),(R (R Z6254 u16 16) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4229,(R (R Z7336 u16 16) u88 88),(R u107 Z558 107)⟩,⟨Z1321,(R Z5105 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2252 43),Z5548,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3323,Z6574,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4516 u93 93),(R Z7571 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1432,Z5208,Z1432,Z1432⟩,⟨(R u113 Z2518 113),(R (R Z5680 u102 102) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3555,(R Z6822 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z6885 u16 16),(R u1 Z18 1)⟩,⟨Z941,Z4586,(R Z7669 u88 88),Z941⟩,⟨Z1521,Z5235,Z1521,Z1521⟩,⟨(R u113 Z2557 113),(R (R (R Z5725 u93 93) u102 102) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,Z7002,(R u1 Z195 1)⟩,⟨Z1095,(R Z4945 u103 103),Z1095,Z1095⟩,⟨Z1636,Z5346,Z1636,Z1636⟩,⟨(R u120 Z2820 120),Z6018,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4128 u78 78),Z7218,(R u65 Z446 65)⟩,⟨Z1192,(R Z5039 u103 103),Z1192,Z1192⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5467,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3080,Z6358,Z3080,Z3080⟩⟩,⟨⟨(R Z617 u92 92),(R Z4334 u100 100),(R Z7399 u88 88),(R Z617 u92 92)⟩,⟨(R Z1354 u92 92),(R (R Z5131 u78 78) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2317 109),Z5595,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,Z6702,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z6913,Z35⟩,⟨Z986,(R Z4647 u102 102),(R Z7737 u92 92),Z986⟩,⟨Z1540,Z5257,Z1540,Z1540⟩,⟨(R u113 Z2617 113),(R Z5762 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3861,(R Z7057 u16 16),(R u8 Z249 8)⟩,⟨Z1111,Z4967,Z1111,Z1111⟩,⟨Z1742,(R Z5373 u100 100),Z1742,Z1742⟩,⟨Z2942,Z6133,Z2942,Z2942⟩⟩,⟨⟨Z485,(R (R Z4160 u78 78) u102 102),Z7270,Z485⟩,⟨Z1255,(R Z5070 u78 78),Z1255,Z1255⟩,⟨Z2206,Z5498,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6434,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4396 u103 103),Z7436,(R Z697 u16 16)⟩,⟨Z1398,(R Z5156 u78 78),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5622 u100 100),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3465,(R Z6754 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R Z6936 u92 92),(R u65 Z68 65)⟩,⟨Z1003,(R Z4907 u78 78),Z1003,Z1003⟩,⟨Z1582,(R Z5279 u100 100),Z1582,Z1582⟩,⟨Z2681,(R Z5806 u100 100),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z304 8),Z3889,Z7102,(R u8 Z304 8)⟩,⟨(R Z1142 u88 88),Z4990,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1840,Z5419,Z1840,Z1840⟩,⟨Z2992,Z6198,Z2992,Z2992⟩⟩,⟨⟨(R u43 Z522 43),Z4206,(R (R Z7322 u16 16) u92 92),(R u43 Z522 43)⟩,⟨Z1309,(R Z5090 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2232 107),Z5531,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6522,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z809,Z4468,(R Z7510 u88 88),Z809⟩,⟨Z1420,Z5193,Z1420,Z1420⟩,⟨(R u49 Z2505 49),(R Z5660 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3519,(R Z6781 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z6968,(R u65 Z130 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4926 u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1608,(R Z5316 u93 93),Z1608,Z1608⟩,⟨(R u62 Z2751 62),Z5958,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4080 u93 93),Z7143,(R u8 Z354 8)⟩,⟨Z1158,(R Z5012 u100 100),Z1158,Z1158⟩,⟨(R Z1965 u40 40),(R Z5445 u100 100),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u107 Z3041 107),(R Z6282 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,Z4241,(R (R Z7343 u16 16) u92 92),Z579⟩,⟨Z1325,(R Z5109 u78 78),Z1325,Z1325⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z5556 u100 100),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3327,Z6593,Z3327,Z3327⟩⟩,⟨⟨Z906,(R (R Z4526 u93 93) u103 103),(R Z7588 u92 92),Z906⟩,⟨Z1436,Z5212,Z1436,Z1436⟩,⟨(R u49 Z2524 49),(R Z5687 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,Z6830,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z6893,(R u65 Z22 65)⟩,⟨Z960,(R Z4600 u100 100),(R Z7685 u88 88),Z960⟩,⟨(R u62 Z1526 62),(R Z5239 u102 102),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u49 Z2576 49),(R (R Z5732 u93 93) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3817,Z7007,(R u1 Z207 1)⟩,⟨Z1099,Z4952,Z1099,Z1099⟩,⟨(R Z1646 u16 16),Z5353,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2839 u103 103),(R Z6054 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z463,(R Z4140 u78 78),(R Z7238 u92 92),Z463⟩,⟨(R Z1197 u88 88),Z5055,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,(R (R Z5474 u100 100) u103 103),Z2175,Z2175⟩,⟨(R Z3102 u92 92),Z6374,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4342 u103 103),(R Z7411 u88 88),(R u45 Z627 45)⟩,⟨Z1358,(R (R Z5138 u78 78) u93 93),Z1358,Z1358⟩,⟨(R u109 Z2325 109),(R (R Z5601 u93 93) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z6718,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R (R Z6920 u16 16) u88 88),(R u1 Z40 1)⟩,⟨Z991,(R Z4664 u103 103),Z7772,Z991⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z5261 u93 93) u103 103),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R Z2650 u56 56),(R Z5771 u103 103),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u8 Z262 8),Z3873,(R Z7061 u16 16),(R u8 Z262 8)⟩,⟨Z1115,(R Z4971 u102 102),Z1115,Z1115⟩,⟨Z1755,Z5379,Z1755,Z1755⟩,⟨(R u62 Z2958 62),Z6142,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z500,(R Z4168 u78 78),(R (R Z7295 u16 16) u88 88),Z500⟩,⟨Z1278,(R Z5075 u78 78),Z1278,Z1278⟩,⟨(R u43 Z2214 43),Z5511,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z3176 62),(R (R Z6453 u88 88) u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4428 u93 93),(R Z7451 u92 92),(R Z748 u16 16)⟩,⟨(R Z1407 u92 92),(R (R Z5162 u78 78) u100 100),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 (R u104 Z2476 104) 112),(R Z5629 u102 102),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3491,(R Z6765 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z6942,Z88⟩,⟨Z1007,(R Z4911 u78 78),Z1007,Z1007⟩,⟨Z1586,(R Z5286 u102 102),Z1586,Z1586⟩,⟨(R u49 Z2700 49),(R (R Z5822 u102 102) u103 103),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z309 8),Z4056,(R Z7113 u88 88),(R u8 Z309 8)⟩,⟨Z1146,(R Z4994 u102 102),Z1146,Z1146⟩,⟨(R Z1858 u40 40),(R Z5424 u103 103),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2996,Z6218,Z2996,Z2996⟩⟩,⟨⟨(R u107 Z542 107),Z4214,(R Z7327 u16 16),(R u107 Z542 107)⟩,⟨Z1313,(R (R Z5094 u78 78) u102 102),Z1313,Z1313⟩,⟨(R u107 Z2240 107),(R (R Z5535 u93 93) u103 103),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6535 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4476,(R Z7523 u92 92),(R (R Z824 u72 72) u78 78)⟩,⟨Z1424,(R Z5197 u93 93),Z1424,Z1424⟩,⟨(R u113 Z2509 113),(R Z5665 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R Z6794 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z151,Z3741,(R Z6975 u88 88),Z151⟩,⟨Z1065,(R Z4930 u103 103),Z1065,Z1065⟩,⟨Z1618,(R Z5320 u103 103),Z1618,Z1618⟩,⟨(R u120 Z2773 120),Z5974,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4088 u100 100),(R Z7175 u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1165,Z5018,Z1165,Z1165⟩,⟨Z2012,Z5451,Z2012,Z2012⟩,⟨Z3047,Z6306,Z3047,Z3047⟩⟩,⟨⟨(R Z588 u16 16),Z4252,(R Z7350 u16 16),(R Z588 u16 16)⟩,⟨Z1330,(R (R Z5116 u78 78) u93 93),Z1330,Z1330⟩,⟨(R u45 Z2298 45),(R Z5565 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3378,Z6614,Z3378,Z3378⟩⟩,⟨⟨Z921,(R Z4544 u93 93),Z7607,Z921⟩,⟨Z1468,Z5216,Z1468,Z1468⟩,⟨(R u49 Z2529 49),Z5697,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R Z6843 u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z6898,(R u65 Z26 65)⟩,⟨Z970,(R Z4626 u102 102),Z7697,Z970⟩,⟨Z1531,Z5246,Z1531,Z1531⟩,⟨(R u49 Z2591 49),(R Z5742 u93 93),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,Z7029,(R u65 Z226 65)⟩,⟨Z1103,Z4956,Z1103,Z1103⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5357,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6069,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z472,(R (R Z4148 u78 78) u93 93),(R Z7248 u92 92),Z472⟩,⟨Z1206,(R Z5060 u78 78),Z1206,Z1206⟩,⟨Z2179,(R (R Z5481 u102 102) u103 103),Z2179,Z2179⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6394,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u109 Z659 109),Z4358,Z7419,(R u109 Z659 109)⟩,⟨Z1362,(R (R Z5142 u78 78) u93 93),Z1362,Z1362⟩,⟨(R u45 Z2334 45),(R Z5608 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z6723,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z6925 u16 16),(R u1 Z44 1)⟩,⟨Z995,Z4684,Z7789,Z995⟩,⟨Z1574,(R Z5268 u100 100),Z1574,Z1574⟩,⟨(R u120 Z2659 120),(R (R (R Z5789 u100 100) u102 102) u103 103),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3878,(R Z7070 u88 88),(R (R Z294 u72 72) u78 78)⟩,⟨Z1128,Z4979,Z1128,Z1128⟩,⟨(R (R Z1780 u100 100) u102 102),(R Z5389 u100 100),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u62 Z2965 62),Z6158,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4188 u78 78),(R Z7302 u16 16),(R Z507 u78 78)⟩,⟨Z1290,(R (R Z5079 u78 78) u100 100),Z1290,Z1290⟩,⟨(R u43 Z2221 43),Z5515,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u64 Z3216 64),(R Z6482 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z755,(R Z4440 u102 102),Z7457,Z755⟩,⟨(R Z1411 u92 92),(R (R Z5169 u78 78) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2491 49),(R Z5637 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,(R (R Z6769 u16 16) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R Z6959 u88 88),(R u65 Z115 65)⟩,⟨Z1018,(R Z4915 u78 78),Z1018,Z1018⟩,⟨Z1590,(R Z5295 u103 103),Z1590,Z1590⟩,⟨(R u113 Z2714 113),(R Z5840 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4064,(R Z7129 u92 92),Z340⟩,⟨Z1150,Z5001,Z1150,Z1150⟩,⟨(R u45 Z1892 45),Z5433,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u43 Z3009 43),(R Z6238 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4222 u102 102),(R (R Z7332 u16 16) u88 88),(R u107 Z551 107)⟩,⟨Z1317,(R Z5101 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2245 43),(R Z5542 u100 100),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3317,(R Z6554 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,Z7536,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1428,(R Z5201 u103 103),Z1428,Z1428⟩,⟨(R u113 Z2513 113),(R (R Z5672 u100 100) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R Z6806 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3767,(R Z6980 u88 88),Z161⟩,⟨Z1072,Z4937,Z1072,Z1072⟩,⟨(R Z1622 u93 93),Z5327,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨Z2803,(R Z5990 u92 92),Z2803,Z2803⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4096 u103 103),(R Z7184 u16 16),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1173,(R Z5023 u100 100),Z1173,Z1173⟩,⟨(R Z2021 u40 40),(R (R Z5456 u93 93) u102 102),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z3061,Z6318,Z3061,Z3061⟩⟩,⟨⟨Z592,(R Z4270 u93 93),(R (R Z7360 u16 16) u92 92),Z592⟩,⟨Z1340,(R (R Z5120 u78 78) u103 103),Z1340,Z1340⟩,⟨(R u45 Z2306 45),Z5576,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,Z6638,Z3395,Z3395⟩⟩,⟨⟨Z926,(R Z4558 u102 102),(R (R Z7648 u88 88) u92 92),Z926⟩,⟨Z1483,Z5223,Z1483,Z1483⟩,⟨(R u113 Z2549 113),(R Z5711 u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,Z6849,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z6856,(R u1 Z9 1)⟩,⟨Z933,Z4568,(R Z7656 u88 88),Z933⟩,⟨Z1490,Z5229,Z1490,Z1490⟩,⟨(R u113 Z2554 113),(R (R Z5719 u93 93) u100 100),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3794,(R Z6997 u92 92),(R (R Z190 u72 72) u100 100)⟩,⟨Z1091,Z4942,Z1091,Z1091⟩,⟨Z1630,Z5339,Z1630,Z1630⟩,⟨(R u120 Z2815 120),Z6002,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u78 78),Z7194,(R u65 Z434 65)⟩,⟨Z1189,(R Z5033 u102 102),Z1189,Z1189⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5464 u100 100),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3070 64),Z6342,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4316,(R Z7367 u16 16),(R Z614 u92 92)⟩,⟨Z1351,(R Z5128 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2312 45),(R Z5590 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3415,Z6682,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z6906,(R u65 Z31 65)⟩,⟨Z983,(R Z4640 u102 102),(R Z7733 u92 92),Z983⟩,⟨(R u62 Z1537 62),(R Z5251 u103 103),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2613 113),(R Z5758 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7053 u16 16),(R u65 Z239 65)⟩,⟨Z1108,Z4963,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5366 u93 93) u103 103),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2928 113),Z6118,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z480,(R (R Z4154 u78 78) u100 100),Z7261,Z480⟩,⟨(R u8 Z1218 8),(R (R Z5065 u78 78) u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2203,(R Z5491 u103 103),Z2203,Z2203⟩,⟨(R u109 Z3145 109),Z6418,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4378 u93 93),(R Z7430 u88 88),(R Z694 u16 16)⟩,⟨Z1383,(R (R Z5150 u78 78) u103 103),Z1383,Z1383⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5616,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3462,(R Z6738 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,Z6933,(R u65 Z65 65)⟩,⟨Z1000,(R Z4904 u78 78),Z1000,Z1000⟩,⟨Z1579,Z5276,Z1579,Z1579⟩,⟨Z2669,(R (R Z5799 u100 100) u103 103),Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3883,(R Z7097 u92 92),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1139,(R Z4984 u103 103),Z1139,Z1139⟩,⟨(R u43 Z1793 43),Z5405,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2986,(R Z6186 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u43 Z516 43),Z4198,(R Z7315 u16 16),(R u43 Z516 43)⟩,⟨(R Z1306 u93 93),(R Z5087 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2228 107),(R Z5524 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3252,Z6506,Z3252,Z3252⟩⟩,⟨⟨(R Z774 u111 111),Z4458,(R Z7503 u88 88),(R Z774 u111 111)⟩,⟨Z1417,(R Z5180 u78 78),Z1417,Z1417⟩,⟨(R u49 Z2499 49),(R (R Z5654 u93 93) u100 100),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3506,(R Z6775 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z6964,(R u65 Z126 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4923,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1605,Z5313,Z1605,Z1605⟩,⟨(R u113 Z2726 113),Z5943,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4074,Z7140,(R (R Z350 u72 72) u103 103)⟩,⟨Z1155,(R Z5006 u93 93),Z1155,Z1155⟩,⟨Z1961,Z5442,Z1961,Z1961⟩,⟨(R u107 Z3033 107),(R Z6257 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z559,Z4230,(R (R Z7338 u16 16) u88 88),Z559⟩,⟨Z1322,(R (R Z5106 u78 78) u100 100),Z1322,Z1322⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5550,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3324,Z6582,Z3324,Z3324⟩⟩,⟨⟨Z883,(R (R Z4520 u93 93) u100 100),(R Z7573 u88 88),Z883⟩,⟨Z1433,Z5209,Z1433,Z1433⟩,⟨(R u113 Z2519 113),(R Z5681 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3557,(R Z6824 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z6889 u88 88),(R u65 Z19 65)⟩,⟨Z957,Z4588,(R Z7679 u88 88),Z957⟩,⟨Z1522,(R Z5236 u93 93),Z1522,Z1522⟩,⟨(R u113 Z2558 113),(R (R Z5726 u93 93) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,Z7004,(R u1 Z199 1)⟩,⟨Z1096,Z4946,Z1096,Z1096⟩,⟨(R u64 Z1638 64),Z5349,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u120 Z2822 120),Z6022,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z455,(R Z4130 u78 78),(R Z7229 u88 88),Z455⟩,⟨Z1193,(R Z5041 u103 103),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5470,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3099 u128 128),(R Z6362 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z618,(R Z4336 u100 100),(R Z7401 u92 92),Z618⟩,⟨(R Z1355 u92 92),(R Z5132 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),Z5597,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z6714,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R Z6917 u16 16),(R u1 Z37 1)⟩,⟨Z988,(R Z4648 u102 102),(R Z7738 u92 92),Z988⟩,⟨Z1556,(R Z5258 u93 93),Z1556,Z1556⟩,⟨Z2626,(R Z5765 u102 102),Z2626,Z2626⟩⟩,⟨⟨Z256,Z3864,(R (R Z7058 u16 16) u92 92),Z256⟩,⟨Z1112,(R Z4968 u93 93),Z1112,Z1112⟩,⟨Z1743,(R Z5374 u102 102),Z1743,Z1743⟩,⟨Z2946,Z6134,Z2946,Z2946⟩⟩,⟨⟨Z488,(R (R Z4162 u78 78) u103 103),Z7285,Z488⟩,⟨Z1267,(R Z5072 u78 78),Z1267,Z1267⟩,⟨(R u43 Z2211 43),Z5507,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6438,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z724,Z4398,Z7442,Z724⟩,⟨Z1399,(R (R (R Z5157 u78 78) u100 100) u102 102),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5624 u100 100),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3467,Z6755,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z6937,(R u65 Z69 65)⟩,⟨Z1004,(R Z4908 u78 78),Z1004,Z1004⟩,⟨Z1583,(R Z5282 u100 100),Z1583,Z1583⟩,⟨(R u49 Z2682 49),(R Z5815 u100 100),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4050 u78 78),(R (R Z7108 u88 88) u92 92),(R u8 Z305 8)⟩,⟨(R Z1143 u88 88),(R Z4991 u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1841,(R Z5420 u93 93),Z1841,Z1841⟩,⟨(R Z2993 u126 126),Z6202,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4208,(R Z7323 u16 16),(R u43 Z530 43)⟩,⟨Z1310,(R (R Z5091 u78 78) u93 93),Z1310,Z1310⟩,⟨(R u107 Z2233 107),(R Z5532 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3262 u111 111) u128 128),Z6526,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u112 Z810 112),(R Z4470 u93 93),(R Z7512 u92 92),(R u112 Z810 112)⟩,⟨Z1421,Z5194,Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R Z5662 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3521,(R Z6783 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R (R Z6972 u88 88) u92 92),Z139⟩,⟨Z1042,Z4927,Z1042,Z1042⟩,⟨Z1615,Z5317,Z1615,Z1615⟩,⟨(R u62 Z2754 62),Z5962,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z356 8),Z4082,Z7147,(R u8 Z356 8)⟩,⟨Z1160,(R Z5013 u102 102),Z1160,Z1160⟩,⟨(R Z1966 u40 40),(R Z5446 u102 102),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u107 Z3042 107),(R Z6285 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z581,Z4243,(R Z7344 u16 16),Z581⟩,⟨Z1326,(R Z5112 u78 78),Z1326,Z1326⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5558 u100 100),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3328,Z6594,Z3328,Z3328⟩⟩,⟨⟨Z907,(R (R Z4528 u93 93) u103 103),Z7598,Z907⟩,⟨Z1437,(R Z5213 u100 100),Z1437,Z1437⟩,⟨(R u49 Z2525 49),(R Z5690 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R Z6839 u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z6894,(R u65 Z23 65)⟩,⟨Z967,(R Z4612 u100 100),(R Z7688 u92 92),Z967⟩,⟨Z1527,(R Z5240 u103 103),Z1527,Z1527⟩,⟨(R u49 Z2579 49),(R (R Z5735 u93 93) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3818,Z7009,(R u1 Z213 1)⟩,⟨Z1100,Z4953,Z1100,Z1100⟩,⟨Z1654,(R Z5354 u100 100),Z1654,Z1654⟩,⟨(R u120 Z2867 120),(R Z6061 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z466,(R Z4142 u78 78),Z7239,Z466⟩,⟨(R Z1198 u88 88),(R Z5057 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,(R Z5475 u100 100),Z2176,Z2176⟩,⟨(R (R Z3103 u92 92) u128 128),Z6382,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4344 u103 103),Z7412,(R u45 Z628 45)⟩,⟨(R Z1359 u92 92),(R (R (R Z5139 u78 78) u93 93) u100 100),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2327 109),(R Z5602 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3439,(R Z6719 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R Z6921 u16 16),(R u1 Z41 1)⟩,⟨Z992,(R Z4672 u103 103),Z7774,Z992⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5262 u93 93),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R Z2651 u56 56),(R Z5773 u103 103),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z263 8),Z3874,(R Z7063 u16 16),(R u8 Z263 8)⟩,⟨Z1119,Z4973,Z1119,Z1119⟩,⟨Z1756,Z5381,Z1756,Z1756⟩,⟨(R u62 Z2959 62),Z6150,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z501,(R Z4178 u78 78),(R Z7296 u16 16),Z501⟩,⟨Z1279,(R Z5076 u78 78),Z1279,Z1279⟩,⟨(R u43 Z2216 43),(R Z5512 u100 100),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z3183 62),(R (R Z6454 u88 88) u92 92),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z749 u16 16),Z4430,Z7453,(R Z749 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5164 u78 78) u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u112 (R u104 Z2479 104) 112),(R Z5631 u102 102),(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨Z3493,(R Z6766 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z6946,(R u1 Z91 1)⟩,⟨Z1008,(R (R Z4912 u78 78) u100 100),Z1008,Z1008⟩,⟨Z1587,(R Z5289 u102 102),Z1587,Z1587⟩,⟨(R u113 Z2708 113),(R Z5825 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4058,(R Z7115 u88 88),(R u8 Z310 8)⟩,⟨(R Z1147 u88 88),(R Z4995 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1859 u40 40),Z5425,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2997 u126 126),Z6222,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R Z7328 u16 16),(R u107 Z545 107)⟩,⟨Z1314,(R (R Z5095 u78 78) u103 103),Z1314,Z1314⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5536 u93 93),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3271 64),(R Z6538 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4480 u100 100),(R Z7526 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1425,Z5198,Z1425,Z1425⟩,⟨(R u113 Z2510 113),Z5666,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3534,(R Z6796 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3756,(R Z6977 u88 88),(R u8 Z158 8)⟩,⟨Z1067,Z4931,Z1067,Z1067⟩,⟨(R Z1619 u93 93),Z5321,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R (R Z2785 u102 102) u126 126),Z5978,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4090 u102 102),(R (R Z7176 u16 16) u88 88),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1166,Z5020,Z1166,Z1166⟩,⟨(R Z2017 u40 40),Z5453,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3052,(R Z6310 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z589,Z4254,(R (R Z7353 u16 16) u92 92),Z589⟩,⟨Z1333,(R Z5117 u78 78),Z1333,Z1333⟩,⟨(R u45 Z2299 45),(R Z5566 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3392,Z6618,Z3392,Z3392⟩⟩,⟨⟨Z922,(R Z4552 u93 93),(R Z7634 u88 88),Z922⟩,⟨Z1471,Z5219,Z1471,Z1471⟩,⟨(R u49 Z2530 49),(R (R Z5708 u93 93) u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,(R Z6844 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R Z6901 u16 16),(R u65 Z27 65)⟩,⟨Z971,(R Z4628 u102 102),Z7700,Z971⟩,⟨(R u62 Z1532 62),(R Z5247 u93 93),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u113 Z2602 113),(R Z5751 u93 93),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7032,(R u65 Z227 65)⟩,⟨Z1104,(R Z4957 u100 100),Z1104,Z1104⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5360,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6086,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z474,(R Z4149 u78 78),(R Z7255 u92 92),Z474⟩,⟨(R u8 Z1207 8),(R Z5061 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2180,(R Z5482 u102 102),Z2180,Z2180⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6402 u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4359,(R (R Z7424 u88 88) u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨Z1365,(R (R Z5145 u78 78) u93 93),Z1365,Z1365⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5609 u102 102),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3455,Z6724,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z6927 u16 16),(R u1 Z45 1)⟩,⟨Z996,Z4689,Z7791,Z996⟩,⟨Z1575,(R Z5269 u102 102),Z1575,Z1575⟩,⟨(R u120 Z2661 120),(R (R Z5790 u100 100) u102 102),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3879,Z7073,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1129,(R Z4980 u93 93),Z1129,Z1129⟩,⟨(R Z1781 u100 100),(R Z5391 u102 102),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2970,Z6162,Z2970,Z2970⟩⟩,⟨⟨(R Z508 u78 78),Z4190,(R Z7303 u16 16),(R Z508 u78 78)⟩,⟨(R Z1301 u93 93),(R (R Z5080 u78 78) u102 102),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2223 43),Z5518,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3218 64),(R Z6494 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z756,(R Z4444 u103 103),Z7459,Z756⟩,⟨Z1412,(R (R Z5171 u78 78) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2492 49),Z5640,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R Z6770 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z6960,(R u65 Z116 65)⟩,⟨Z1019,(R Z4918 u78 78),Z1019,Z1019⟩,⟨Z1591,(R Z5297 u103 103),Z1591,Z1591⟩,⟨(R u113 Z2718 113),(R Z5842 u103 103),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z343,Z4066,(R Z7133 u92 92),Z343⟩,⟨Z1151,(R Z5002 u93 93),Z1151,Z1151⟩,⟨Z1913,(R Z5434 u100 100),Z1913,Z1913⟩,⟨(R u43 Z3015 43),(R Z6242 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4224 u102 102),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u107 Z554 107)⟩,⟨Z1318,(R Z5102 u78 78),Z1318,Z1318⟩,⟨(R u43 Z2246 43),(R Z5543 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3318,(R Z6558 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,(R (R Z7568 u88 88) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1429,Z5202,Z1429,Z1429⟩,⟨(R u113 Z2515 113),(R (R Z5673 u100 100) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3546,Z6809,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,Z3769,Z6983,Z175⟩,⟨Z1078,Z4938,Z1078,Z1078⟩,⟨Z1623,Z5328,Z1623,Z1623⟩,⟨Z2804,Z5993,Z2804,Z2804⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4098,(R Z7186 u16 16),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1185,(R Z5026 u100 100),Z1185,Z1185⟩,⟨Z2022,(R (R Z5457 u93 93) u103 103),Z2022,Z2022⟩,⟨(R u64 Z3063 64),Z6322,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z596,(R Z4272 u93 93),(R Z7362 u16 16),Z596⟩,⟨Z1341,(R Z5121 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2308 45),Z5585,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3397,Z6642,Z3397,Z3397⟩⟩,⟨⟨Z927,(R Z4560 u102 102),(R (R Z7650 u88 88) u92 92),Z927⟩,⟨Z1484,(R Z5224 u93 93),Z1484,Z1484⟩,⟨(R u113 Z2550 113),(R Z5714 u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3581,Z6851,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39187 ok39187)
