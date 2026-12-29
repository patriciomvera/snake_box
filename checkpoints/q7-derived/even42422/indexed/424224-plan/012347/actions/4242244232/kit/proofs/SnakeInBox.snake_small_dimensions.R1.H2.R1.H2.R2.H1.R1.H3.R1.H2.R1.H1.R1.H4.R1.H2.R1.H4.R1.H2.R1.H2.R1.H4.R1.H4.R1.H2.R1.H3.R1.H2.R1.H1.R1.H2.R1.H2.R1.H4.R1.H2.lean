import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25186 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201071) (lf 3589) (lf 3589)) (node (lf 23264053893) (lf 6415946446563358) (lf 23264053893) (lf 23264053893)) (node (lf 16017949) (lf 21510516744) (lf 16017949) (lf 16017949)) (node (lf 60657319) (lf 8316591358901290) (lf 60657319) (lf 60657319))) (node (node (lf 4758337233296296964) (lf 26217594924) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 61692587) (lf 13767005999148) (lf 61692587) (lf 61692587)) (node (lf 7473132551373956) (lf 8597237677450252) (lf 7473132551373956) (lf 7473132551373956)) (lf 64875251)) (node (node (lf 6132957785691270) (lf 6766963657297936) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25681546895) (lf 14595934693452) (lf 25681546895) (lf 25681546895)) (node (lf 108179) (lf 8597238751192084) (lf 108179) (lf 108179)) (lf 205711)) (node (node (lf 9857679021583380) (lf 8738938850148376) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16792832795796) (lf 28363481126) (lf 16792832795796) (lf 16792832795796)) (node (lf 25475613) (lf 8315216164049956) (lf 25475613) (lf 25475613)) (lf 202035))) (node (node (node (lf 75403) (lf 13216054804496) (lf 75403) (lf 75403)) (node (lf 5299825134215644166) (lf 6767241756432424) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 50691759) (lf 8386818101245960) (lf 50691759) (lf 50691759)) (node (lf 65393353) (lf 16243057784880) (lf 65393353) (lf 65393353))) (node (node (lf 71179) (lf 17068649934900) (lf 71179) (lf 71179)) (node (lf 14642600485) (lf 13217518616622) (lf 14642600485) (lf 14642600485)) (node (lf 52791945) (lf 11703823127566) (lf 52791945) (lf 52791945)) (lf 32943483573)) (node (node (lf 38084233) (lf 7190825392963600) (lf 38084233) (lf 38084233)) (node (lf 5478632320136138768) (lf 14525346642952) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 45591) (lf 15964972306468) (lf 45591) (lf 45591)) (lf 216337)) (node (node (lf 81563) (lf 13216704909340) (lf 81563) (lf 81563)) (node (lf 13081309170838) (lf 14525355555882) (lf 13081309170838) (lf 13081309170838)) (node (lf 58983) (lf 16239836557348) (lf 58983) (lf 58983)) (lf 211265))) (node (node (node (lf 18106885) (lf 24470383644) (lf 18106885) (lf 18106885)) (node (lf 14105727527) (lf 8738253802859560) (lf 14105727527) (lf 14105727527)) (node (lf 50159263) (lf 12940773193740) (lf 50159263) (lf 50159263)) (node (lf 121453) (lf 16793889441848) (lf 121453) (lf 121453))) (node (node (lf 3896777227) (lf 17068653080640) (lf 3896777227) (lf 3896777227)) (node (lf 31855037069) (lf 8738942608244788) (lf 31855037069) (lf 31855037069)) (node (lf 31863445133) (lf 6909075267811342) (lf 31863445133) (lf 31863445133)) (lf 64868023)) (node (node (lf 11422415381) (lf 20426274840) (lf 11422415381) (lf 11422415381)) (node (lf 92725) (lf 14521860114452) (lf 92725) (lf 92725)) (node (lf 111193) (lf 16790411339818) (lf 111193) (lf 111193)) (lf 215327)) (node (node (lf 25677872783) (lf 23379074076) (lf 25677872783) (lf 25677872783)) (node (lf 8739121689) (lf 16246163167282) (lf 8739121689) (lf 8739121689)) (node (lf 100003) (lf 16789862899750) (lf 100003) (lf 100003)) (lf 216399))) (node (node (node (lf 37556871) (lf 14044987168798) (lf 37556871) (lf 37556871)) (node (lf 31317118601) (lf 6767379732257836) (lf 31317118601) (lf 31317118601)) (node (lf 50691232) (lf 8596413043723276) (lf 50691232) (lf 50691232)) (lf 62772943)) (node (node (lf 7189451020506244) (lf 8736188997316624) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14914708015) (lf 8740317266225206) (lf 14914708015) (lf 14914708015)) (node (lf 32132404879) (lf 6625951826855956) (lf 32132404879) (lf 32132404879)) (lf 55869)) (node (node (lf 77335) (lf 8737564460603416) (lf 77335) (lf 77335)) (node (lf 15719492133) (lf 28366684210) (lf 15719492133) (lf 15719492133)) (node (lf 65385113) (lf 13494292351036) (lf 65385113) (lf 65385113)) (lf 197931)) (node (node (lf 18979) (lf 17068231524380) (lf 18979) (lf 18979)) (node (lf 49637019) (lf 16383604743228) (lf 49637019) (lf 49637019)) (node (lf 64346853) (lf 12254897004586) (lf 64346853) (lf 64346853)) (lf 221537)))) (node (node (node (node (lf 9739) (lf 218023) (lf 9739) (lf 9739)) (node (lf 30780246661) (lf 6767927609027614) (lf 30780246661) (lf 30780246661)) (node (lf 50690733) (lf 11425701448712) (lf 50690733) (lf 50690733)) (node (lf 12674634408839208) (lf 23905461296) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27022135943) (lf 12530316241966) (lf 27022135943) (lf 27022135943)) (node (lf 6588487205) (lf 8739903607184428) (lf 6588487205) (lf 6588487205)) (node (lf 20746823) (lf 16786373242892) (lf 20746823) (lf 20746823)) (lf 30729813)) (node (node (lf 7259959083474566) (lf 11839102539792) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16380782793894) (lf 8740320487450702) (lf 16380782793894) (lf 16380782793894)) (node (lf 6128138514200037396) (lf 6909076073117716) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 222127)) (node (node (lf 21649238665) (lf 8740313239693336) (lf 21649238665) (lf 21649238665)) (node (lf 8470687283) (lf 14525086070822) (lf 8470687283) (lf 8470687283)) (node (lf 24418845) (lf 12941289087012) (lf 24418845) (lf 24418845)) (lf 212277))) (node (node (node (lf 99987) (lf 13421544225816) (lf 99987) (lf 99987)) (node (lf 6415535501558918) (lf 6767379195386920) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25954184863) (lf 5780426305054732) (lf 25954184863) (lf 25954184863)) (node (lf 8741766846058664) (lf 16798721298480) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 19667467) (lf 26220216374) (lf 19667467) (lf 19667467)) (node (lf 8199096845) (lf 14179591298094) (lf 8199096845) (lf 8199096845)) (node (lf 8177644761352328) (lf 15964430716942) (lf 8177644761352328) (lf 8177644761352328)) (lf 8742593090398388)) (node (node (lf 42279565) (lf 8738937776406544) (lf 42279565) (lf 42279565)) (node (lf 10700453750263824) (lf 14525079255052) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 6165082517612825622) (lf 22322114598) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 205077)) (node (node (lf 9996488740972556) (lf 11980286482460) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16930540702870) (lf 16383600024618) (lf 16930540702870) (lf 16930540702870)) (node (lf 6381115388755739682) (lf 8175715625236516) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198981))) (node (node (node (lf 51712645) (lf 26894700572) (lf 51712645) (lf 51712645)) (node (lf 7663276581) (lf 7472303592996904) (lf 7663276581) (lf 7663276581)) (node (lf 8740696625) (lf 16239308101644) (lf 8740696625) (lf 8740696625)) (node (lf 62248621) (lf 8386962519522364) (lf 62248621) (lf 62248621))) (node (node (lf 10346576397) (lf 17069861826636) (lf 10346576397) (lf 10346576397)) (node (lf 16241060825228) (lf 14180396604468) (lf 16241060825228) (lf 16241060825228)) (node (lf 62233229) (lf 11291507836948) (lf 62233229) (lf 62233229)) (lf 16271069753)) (node (node (lf 4974933053049678340) (lf 10878103600152) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15718443571) (lf 14523739169812) (lf 15718443571) (lf 15718443571)) (node (lf 23374361) (lf 25543343152) (lf 23374361) (lf 23374361)) (lf 198949)) (node (node (lf 13078217174158) (lf 14180391872540) (lf 13078217174158) (lf 13078217174158)) (node (lf 16255314457) (lf 28369779768) (lf 16255314457) (lf 16255314457)) (node (lf 27576901) (lf 15965226037286) (lf 27576901) (lf 27576901)) (lf 214357))) (node (node (node (lf 43851399) (lf 17068644167710) (lf 43851399) (lf 43851399)) (node (lf 15965644998792) (lf 7190004517333036) (lf 15965644998792) (lf 15965644998792)) (node (lf 102083) (lf 6626363069977612) (lf 102083) (lf 102083)) (lf 122575)) (node (node (lf 73231) (lf 12388846811152) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 8739493974675520) (lf 14910510631) (lf 14910510631)) (node (lf 106185) (lf 11702187873300) (lf 106185) (lf 106185)) (lf 126142)) (node (node (lf 40185491) (lf 6767789364766744) (lf 40185491) (lf 40185491)) (node (lf 25414690469) (lf 31999213678) (lf 25414690469) (lf 25414690469)) (node (lf 42523) (lf 16792827258940) (lf 42523) (lf 42523)) (lf 207147)) (node (node (lf 84643) (lf 27674057756) (lf 84643) (lf 84643)) (node (lf 25550742698) (lf 16798746208360) (lf 25550742698) (lf 25550742698)) (node (lf 64342693) (lf 16790399770666) (lf 64342693) (lf 64342693)) (lf 209251)))) (node (node (node (node (lf 71301) (lf 207221) (lf 71301) (lf 71301)) (node (lf 8034429471640226) (lf 7261196016713758) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 97855) (lf 12937530990600) (lf 97855) (lf 97855)) (node (lf 12674634408300584) (lf 25248690224) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 27022140041) (lf 13770113454126) (lf 27022140041) (lf 27022140041)) (node (lf 8199099941) (lf 6767792317556782) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 8386818638116876) (lf 102985) (lf 102985)) (lf 30714421)) (node (node (lf 6581132813) (lf 11976541494288) (lf 6581132813) (lf 6581132813)) (node (lf 6589012521) (lf 14519709476872) (lf 6589012521) (lf 6589012521)) (node (lf 32941386389) (lf 8601224480872468) (lf 32941386389) (lf 32941386389)) (lf 208137)) (node (node (lf 14864921996436) (lf 13215362726940) (lf 14864921996436) (lf 14864921996436)) (node (lf 8470160935) (lf 15971282112550) (lf 8470160935) (lf 8470160935)) (node (lf 49759) (lf 16377276031012) (lf 49759) (lf 49759)) (lf 198969))) (node (node (node (lf 5509637) (lf 14594741413912) (lf 5509637) (lf 5509637)) (node (lf 8104935922943110) (lf 7260372725164072) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 50163375) (lf 10189287729164) (lf 50163375) (lf 50163375)) (node (lf 29152811) (lf 16791473516594) (lf 29152811) (lf 29152811))) (node (node (lf 44898955) (lf 13769707917376) (lf 44898955) (lf 44898955)) (node (lf 25412589221) (lf 6767930561817652) (lf 25412589221) (lf 25412589221)) (node (lf 61710027) (lf 6626088460504078) (lf 61710027) (lf 61710027)) (lf 31780407)) (node (node (lf 40708755) (lf 8740312165951504) (lf 40708755) (lf 40708755)) (node (lf 10770135703634962) (lf 14522663851022) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 111255) (lf 12254925841450) (lf 111255) (lf 111255)) (lf 214297)) (node (node (lf 5119330265992800268) (lf 23110637596) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16255315509) (lf 28369254448) (lf 16255315509) (lf 16255315509)) (node (lf 117443) (lf 8316590553594916) (lf 117443) (lf 117443)) (lf 206149))) (node (node (node (lf 43330181) (lf 11566791020574) (lf 43330181) (lf 43330181)) (node (lf 14107824677) (lf 8739490753450024) (lf 14107824677) (lf 14107824677)) (node (lf 17070649) (lf 11288797267980) (lf 17070649) (lf 17070649)) (node (lf 62233261) (lf 8319479992864828) (lf 62233261) (lf 62233261))) (node (node (lf 4830535840239196676) (lf 28505325652) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 6589011495) (lf 17066620928052) (lf 6589011495) (lf 6589011495)) (node (lf 8318657665534092) (lf 21513662484) (lf 8318657665534092) (lf 8318657665534092)) (lf 33484826856)) (node (node (lf 28635902613) (lf 7048439709847576) (lf 28635902613) (lf 28635902613)) (node (lf 15717393941) (lf 14526155098132) (lf 15717393941) (lf 15717393941)) (node (lf 31765065) (lf 31985818672) (lf 31765065) (lf 31765065)) (lf 207141)) (node (node (lf 25946308241) (lf 14043220831260) (lf 25946308241) (lf 25946308241)) (node (lf 16255308313) (lf 31999188024) (lf 16255308313) (lf 16255308313)) (node (lf 28625445) (lf 6909078489036838) (lf 28625445) (lf 28625445)) (lf 221527))) (node (node (node (lf 9802355207) (lf 13426111840296) (lf 9802355207) (lf 9802355207)) (node (lf 10488109895271434) (lf 6767929488075820) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 5840188786643076100) (lf 12250870472716) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 62758575)) (node (node (lf 10615529999) (lf 19352533008) (lf 10615529999) (lf 10615529999)) (node (lf 14910508559) (lf 7473268886903872) (lf 14910508559) (lf 14910508559)) (node (lf 105105) (lf 8596688995374100) (lf 105105) (lf 105105)) (lf 62049)) (node (node (lf 41758355) (lf 8738114216421400) (lf 41758355) (lf 41758355)) (node (lf 32930883237) (lf 28362960932) (lf 32930883237) (lf 32930883237)) (node (lf 113355) (lf 6626091413294116) (lf 113355) (lf 113355)) (lf 219439)) (node (node (lf 84517) (lf 33317503004) (lf 84517) (lf 84517)) (node (lf 25548117146) (lf 11013942417416) (lf 25548117146) (lf 25548117146)) (node (lf 27577895) (lf 12942094397482) (lf 27577895) (lf 27577895)) (lf 207209)))) (node (node (node (node (lf 71303) (lf 199555) (lf 71303) (lf 71303)) (node (lf 85543) (lf 14177443814430) (lf 85543) (lf 85543)) (node (lf 8470158879) (lf 6697968228399112) (lf 8470158879) (lf 8470158879)) (node (lf 65393381) (lf 32779563056) (lf 65393381) (lf 65393381))) (node (node (lf 7048438653193348) (lf 13218341486644) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14645746219) (lf 8738254608165934) (lf 14645746219) (lf 14645746219)) (node (lf 11547632701049864) (lf 8601223407130636) (lf 11547632701049864) (lf 11547632701049864)) (lf 32947153589)) (node (node (lf 19499129481) (lf 12388858357776) (lf 19499129481) (lf 19499129481)) (node (lf 6589010449) (lf 28355616776) (lf 6589010449) (lf 6589010449)) (node (lf 8600134121530516) (lf 12254120535076) (lf 8600134121530516) (lf 8600134121530516)) (lf 206093)) (node (node (lf 8141339) (lf 17063668104220) (lf 8141339) (lf 8141339)) (node (lf 5588619561984085014) (lf 28364529706) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 52837) (lf 8597240898675748) (lf 52837) (lf 52837)) (lf 205117))) (node (node (node (lf 9705989) (lf 26213891100) (lf 9705989) (lf 9705989)) (node (lf 5513169417) (lf 6767928951204904) (lf 5513169417) (lf 5513169417)) (node (lf 97967) (lf 11703822603276) (lf 97967) (lf 97967)) (node (lf 62772939) (lf 15968178829368) (lf 62772939) (lf 62772939))) (node (node (lf 53288587) (lf 14182435036224) (lf 53288587) (lf 53288587)) (node (lf 31859235499) (lf 7050092735397940) (lf 31859235499) (lf 31859235499)) (node (lf 14649952781) (lf 12938336296974) (lf 14649952781) (lf 14649952781)) (lf 65400503)) (node (node (lf 11416119827) (lf 11977602119704) (lf 11416119827) (lf 11416119827)) (node (lf 48065203) (lf 14525348215822) (lf 48065203) (lf 48065203)) (node (lf 126663) (lf 13491876431914) (lf 126663) (lf 126663)) (lf 215325)) (node (node (lf 10069198377858070) (lf 13217510218780) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 7664849433) (lf 14525089216562) (lf 7664849433) (lf 7664849433)) (node (lf 118467) (lf 8596691411293222) (lf 118467) (lf 118467)) (lf 216397))) (node (node (node (lf 69127) (lf 13424767036446) (lf 69127) (lf 69127)) (node (lf 14105727497) (lf 14178785991720) (lf 14105727497) (lf 14105727497)) (node (lf 25954187937) (lf 6696319497816076) (lf 25954187937) (lf 25954187937)) (lf 12885122300288046)) (node (node (lf 27560059533) (lf 5921439209238544) (lf 27560059533) (lf 27560059533)) (node (lf 8468586023) (lf 13218592358454) (lf 8468586023) (lf 8468586023)) (node (lf 11759152057324558) (lf 5992633124538388) (lf 11759152057324558) (lf 11759152057324558)) (lf 33484296408)) (node (node (lf 14592728181394) (lf 6345027140737048) (lf 14592728181394) (lf 14592728181394)) (node (lf 7664323093) (lf 16795911120916) (lf 7664323093) (lf 7664323093)) (node (lf 65385173) (lf 26348652600) (lf 65385173) (lf 65385173)) (lf 202023)) (node (node (lf 25812090008) (lf 14044563013660) (lf 25812090008) (lf 25812090008)) (node (lf 5624718865319612440) (lf 15971287879740) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 62247653) (lf 8597928361883686) (lf 62247653) (lf 62247653)) (lf 213345))) (node (node (node (lf 9804456457) (lf 17068646789160) (lf 9804456457) (lf 9804456457)) (node (lf 45963947) (lf 7261197895761964) (lf 45963947) (lf 45963947)) (node (lf 30791799493) (lf 16236615327756) (lf 30791799493) (lf 30791799493)) (lf 121577)) (node (node (lf 21378702983) (lf 7188488930737168) (lf 21378702983) (lf 21378702983)) (node (lf 32123999911) (lf 8740318608402496) (lf 32123999911) (lf 32123999911)) (node (lf 43603) (lf 16237689069588) (lf 43603) (lf 43603)) (lf 197891)) (node (node (lf 78361) (lf 7050088977301528) (lf 78361) (lf 78361)) (node (lf 32932981397) (lf 16246159497252) (lf 32932981397) (lf 32932981397)) (node (lf 29583053978) (lf 6274522567693348) (lf 29583053978) (lf 29583053978)) (lf 204081)) (node (node (lf 5263725831013024772) (lf 11840981587998) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740166173) (lf 11015016163336) (lf 8740166173) (lf 8740166173)) (node (lf 61198023) (lf 6909079025907754) (lf 61198023) (lf 61198023)) (lf 203117))))) (node (node (node (node (node (lf 5637) (lf 203119) (lf 5637) (lf 5637)) (node (lf 30781297317) (lf 6767790170073118) (lf 30781297317) (lf 30781297317)) (node (lf 16013853) (lf 12940772145160) (lf 16013853) (lf 16013853)) (node (lf 8671741968485542) (lf 8319477576945706) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4758337233298133510) (lf 17065558470700) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 45962891) (lf 7473128763594796) (lf 45962891) (lf 45962891)) (node (lf 8036082504795268) (lf 12938067865612) (lf 8036082504795268) (lf 8036082504795268)) (lf 64349875)) (node (node (lf 7258857692533894) (lf 7189176125509648) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128196263) (lf 8740320219015244) (lf 32128196263) (lf 32128196263)) (node (lf 109141) (lf 12939141607444) (lf 109141) (lf 109141)) (lf 206083)) (node (node (lf 9857679021583368) (lf 13764321644568) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16791892478100) (lf 14523743888422) (lf 16791892478100) (lf 16791892478100)) (node (lf 24422989) (lf 8596691142857764) (lf 24422989) (lf 24422989)) (lf 205107))) (node (node (node (lf 83595) (lf 13426105548816) (lf 83595) (lf 83595)) (node (lf 5299825683971458054) (lf 11842323765288) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50691743) (lf 11014211902476) (lf 50691743) (lf 50691743)) (node (lf 65393321) (lf 16380497262640) (lf 65393321) (lf 65393321))) (node (node (lf 3938827) (lf 13218609922102) (lf 3938827) (lf 3938827)) (node (lf 8200149517) (lf 8738941802938414) (lf 8200149517) (lf 8200149517)) (node (lf 29178038921) (lf 21512085518) (lf 29178038921) (lf 29178038921)) (lf 17075377129684)) (node (node (lf 42279567) (lf 7261194137665552) (lf 42279567) (lf 42279567)) (node (lf 10700453750265896) (lf 16246152157192) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 60999) (lf 16239850215460) (lf 60999) (lf 60999)) (lf 220433)) (node (node (lf 79507) (lf 14041341775900) (lf 79507) (lf 79507)) (node (lf 16930540709030) (lf 14526160865322) (lf 16930540709030) (lf 16930540709030)) (node (lf 58987) (lf 16789594468388) (lf 58987) (lf 58987)) (lf 213313))) (node (node (node (lf 37032581) (lf 26220194844) (lf 37032581) (lf 37032581)) (node (lf 7661178377) (lf 7050091124785192) (lf 7661178377) (lf 7661178377)) (node (lf 98881) (lf 13078212148236) (lf 98881) (lf 98881)) (node (lf 28613165) (lf 16798721298488) (lf 28613165) (lf 28613165))) (node (node (lf 6047408653) (lf 14045667956808) (lf 6047408653) (lf 6047408653)) (node (lf 31859235469) (lf 13768079740980) (lf 31859235469) (lf 31859235469)) (node (lf 62233285) (lf 8175712672446478) (lf 62233285) (lf 62233285)) (lf 127609)) (node (node (lf 4973805503337735172) (lf 6344065068055576) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8202250803) (lf 14522128550932) (lf 8202250803) (lf 8202250803)) (node (lf 25473621) (lf 23932724272) (lf 25473621) (lf 25473621)) (lf 217375)) (node (node (lf 11016497343630) (lf 17065815596060) (lf 11016497343630) (lf 11016497343630)) (node (lf 16257413685) (lf 16383602121778) (lf 16257413685) (lf 16257413685)) (node (lf 8530729332999330) (lf 12254361707558) (lf 8530729332999330) (lf 8530729332999330)) (lf 218447))) (node (node (node (lf 39654023) (lf 14594742986782) (lf 39654023) (lf 39654023)) (node (lf 31317117577) (lf 11980299590700) (lf 31317117577) (lf 31317117577)) (node (lf 50690208) (lf 11701114131468) (lf 50690208) (lf 50690208)) (lf 62772911)) (node (node (lf 14041896524426) (lf 11564209944592) (lf 14041896524426) (lf 14041896524426)) (node (lf 14911036943) (lf 17066889363510) (lf 14911036943) (lf 14911036943)) (node (lf 16383071587470) (lf 8314801699702804) (lf 16383071587470) (lf 16383071587470)) (lf 47677)) (node (node (lf 8139287) (lf 6345164579691544) (lf 8139287) (lf 8139287)) (node (lf 15719492117) (lf 55394360) (lf 15719492117) (lf 15719492117)) (node (lf 47691) (lf 15968193531964) (lf 47691) (lf 47691)) (lf 199979)) (node (node (lf 20003) (lf 26868748316) (lf 20003) (lf 20003)) (node (lf 49632923) (lf 16795921606716) (lf 49632923) (lf 49632923)) (node (lf 62245573) (lf 22831718442) (lf 62245573) (lf 62245573)) (lf 197987)))) (node (node (node (node (lf 34323) (lf 199029) (lf 34323) (lf 34323)) (node (lf 24338844293) (lf 12528176360478) (lf 24338844293) (lf 24338844293)) (node (lf 49638061) (lf 6626087655197704) (lf 49638061) (lf 49638061)) (node (lf 12673603213496360) (lf 12943168136240) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 22720877189) (lf 13424771230766) (lf 22720877189) (lf 22720877189)) (node (lf 8200149547) (lf 14591639726124) (lf 8200149547) (lf 8200149547)) (node (lf 60658375) (lf 6909074999375884) (lf 60658375) (lf 60658375)) (lf 31779413)) (node (node (lf 7259959083209862) (lf 8737563386861584) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16378768215182) (lf 17070110589006) (lf 16378768215182) (lf 16378768215182)) (node (lf 6128983214411523092) (lf 8316450967156756) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 198921)) (node (node (lf 29165431433) (lf 17062862831640) (lf 29165431433) (lf 29165431433)) (node (lf 7664854567) (lf 12941566703654) (lf 7664854567) (lf 7664854567)) (node (lf 47645) (lf 13078728564772) (lf 47645) (lf 47645)) (lf 220469))) (node (node (node (lf 6836920372497540) (lf 13424497027096) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8104935923207842) (lf 7189591663598632) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 50691767) (lf 5991532539160588) (lf 50691767) (lf 50691767)) (node (lf 120427) (lf 16799258171440) (lf 120427) (lf 120427))) (node (node (lf 11279883) (lf 17066900647990) (lf 11279883) (lf 11279883)) (node (lf 14645746213) (lf 14591908161582) (lf 14645746213) (lf 14645746213)) (node (lf 20748875) (lf 16239308625934) (lf 20748875) (lf 20748875)) (lf 16868812368052)) (node (node (lf 42279561) (lf 14038125811728) (lf 42279561) (lf 42279561)) (node (lf 10700453749739536) (lf 14519711049742) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 111315) (lf 12941583743014) (lf 111315) (lf 111315)) (lf 208149)) (node (node (lf 9998687764228108) (lf 12392604915740) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739122741) (lf 16795916888106) (lf 8739122741) (lf 8739122741)) (node (lf 118501) (lf 8316453114640420) (lf 118501) (lf 118501)) (lf 200005))) (node (node (node (lf 39131781) (lf 42778652) (lf 39131781) (lf 39131781)) (node (lf 6587435529) (lf 13216713310248) (lf 6587435529) (lf 6587435529)) (node (lf 17071673) (lf 16376747056140) (lf 17071673) (lf 17071673)) (node (lf 31871310509) (lf 8176268602279996) (lf 31871310509) (lf 31871310509))) (node (node (lf 4829408839209325572) (lf 27700019278) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 16243074880652) (lf 8739904680926260) (lf 16243074880652) (lf 16243074880652)) (node (lf 29715958413) (lf 11703824700436) (lf 29715958413) (lf 29715958413)) (lf 31773241)) (node (node (lf 28635900563) (lf 6344752262828056) (lf 28635900563) (lf 28635900563)) (node (lf 8201201173) (lf 28358766612) (lf 8201201173) (lf 8201201173)) (node (lf 25473609) (lf 26348652592) (lf 25473609) (lf 25473609)) (lf 199973)) (node (node (lf 13078081645710) (lf 24184383516) (lf 13078081645710) (lf 13078081645710)) (node (lf 8739115545) (lf 28371355704) (lf 8739115545) (lf 8739115545)) (node (lf 27576869) (lf 16240104992806) (lf 27576869) (lf 27576869)) (lf 217429))) (node (node (node (lf 43855495) (lf 12392071981096) (lf 43855495) (lf 43855495)) (node (lf 31182900360) (lf 7471479496140844) (lf 31182900360) (lf 31182900360)) (node (lf 104131) (lf 6696731814679564) (lf 104131) (lf 104131)) (lf 122543)) (node (node (lf 10607664647) (lf 13213483677712) (lf 10607664647) (lf 10607664647)) (node (lf 14910510607) (lf 7473131447949376) (lf 14910510607) (lf 14910510607)) (node (lf 54366865) (lf 6274520420209684) (lf 54366865) (lf 54366865)) (lf 122046)) (node (node (lf 41759383) (lf 7049264343574552) (lf 41759383) (lf 41759383)) (node (lf 25414690453) (lf 14522132745252) (lf 25414690453) (lf 25414690453)) (node (lf 38427) (lf 16243339876414) (lf 38427) (lf 38427)) (lf 208171)) (node (node (lf 85667) (lf 17070110579740) (lf 85667) (lf 85667)) (node (lf 25550742682) (lf 16386966215788) (lf 25550742682) (lf 25550742682)) (node (lf 60132005) (lf 12254898578474) (lf 60132005) (lf 60132005)) (lf 199017)))) (node (node (node (node (lf 75397) (lf 209269) (lf 75397) (lf 75397)) (node (lf 8033879178167428) (lf 7472302250819614) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740695599) (lf 6626912288924680) (lf 8740695599) (lf 8740695599)) (node (lf 65393383) (lf 25517649968) (lf 65393383) (lf 65393383))) (node (node (lf 27022144137) (lf 14044991363118) (lf 27022144137) (lf 27022144137)) (node (lf 6051088909) (lf 12392884889646) (lf 6051088909) (lf 6051088909)) (node (lf 9816541705) (lf 8597924872222732) (lf 9816541705) (lf 9816541705)) (lf 6705586425683814452)) (node (node (lf 6581132809) (lf 8737700825816080) (lf 6581132809) (lf 6581132809)) (node (lf 8737021485) (lf 28361953288) (lf 8737021485) (lf 8737021485)) (node (lf 32939281045) (lf 11429486808100) (lf 32939281045) (lf 32939281045)) (lf 198925)) (node (node (lf 14863981684872) (lf 13765120637980) (lf 14863981684872) (lf 14863981684872)) (node (lf 15988452903) (lf 16246160021542) (lf 15988452903) (lf 15988452903)) (node (lf 48719) (lf 16789594464292) (lf 48719) (lf 48719)) (lf 205113))) (node (node (node (lf 9703941) (lf 21917384728) (lf 9703941) (lf 9703941)) (node (lf 86569) (lf 7471478959269928) (lf 86569) (lf 86569)) (node (lf 50163359) (lf 8313701114325004) (lf 50163359) (lf 50163359)) (node (lf 62773995) (lf 8601228507404338) (lf 62773995) (lf 62773995))) (node (node (lf 53287563) (lf 13770118172736) (lf 53287563) (lf 53287563)) (node (lf 23264578189) (lf 7190143030029364) (lf 23264578189) (lf 23264578189)) (node (lf 54367883) (lf 6696457205206030) (lf 54367883) (lf 54367883)) (lf 65400563)) (node (node (lf 47000211) (lf 17061789089808) (lf 47000211) (lf 47000211)) (node (lf 10774259140945442) (lf 14523737596942) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 108231) (lf 22858985514) (lf 108231) (lf 108231)) (lf 220441)) (node (node (lf 9998691925764108) (lf 17065547159580) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8739122729) (lf 31730751536) (lf 8739122729) (lf 8739122729)) (node (lf 117411) (lf 8600951750447140) (lf 117411) (lf 117411)) (lf 209221))) (node (node (node (lf 51718789) (lf 13422887981086) (lf 51718789) (lf 51718789)) (node (lf 14103628297) (lf 7473128226723880) (lf 14103628297) (lf 14103628297)) (node (lf 17070641) (lf 6274107029604364) (lf 17070641) (lf 17070641)) (node (lf 16317982808236) (lf 8389848737566780) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 23257750155) (lf 33328787552) (lf 23257750155) (lf 23257750155)) (node (lf 8468586027) (lf 7050093003833398) (lf 8468586027) (lf 8468586027)) (node (lf 106063) (lf 13490531108884) (lf 106063) (lf 106063)) (lf 33484826840)) (node (node (lf 28635900549) (lf 7189177199251480) (lf 28635900549) (lf 28635900549)) (node (lf 8202250789) (lf 15971277393940) (lf 8202250789) (lf 8202250789)) (node (lf 23368217) (lf 32791128112) (lf 23368217) (lf 23368217)) (lf 208165)) (node (node (lf 25946305169) (lf 14592978742300) (lf 25946305169) (lf 25946305169)) (node (lf 5622748059043647512) (lf 32804497464) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 30722629) (lf 8175715893671974) (lf 30722629) (lf 30722629)) (lf 221531))) (node (node (node (lf 5509485063) (lf 22591356968) (lf 5509485063) (lf 5509485063)) (node (lf 5372023466279846922) (lf 12530055408684) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5840189336398889988) (lf 18805186572) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 62773993)) (node (node (lf 10615537167) (lf 17061789054992) (lf 10615537167) (lf 10615537167)) (node (lf 5444222897855679502) (lf 14182007217216) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 103057) (lf 12251944214548) (lf 103057) (lf 103057)) (lf 62017)) (node (node (lf 41758343) (lf 6767926803721240) (lf 41758343) (lf 41758343)) (node (lf 32930883221) (lf 14525085546532) (lf 32930883221) (lf 32930883221)) (node (lf 113307) (lf 8174203796737060) (lf 113307) (lf 113307)) (lf 198961)) (node (node (lf 7125357093) (lf 6766965536346142) (lf 7125357093) (lf 7125357093)) (node (lf 96829) (lf 6624300948789256) (lf 96829) (lf 96829)) (node (lf 29150759) (lf 16240641863722) (lf 29150759) (lf 29150759)) (lf 209257)))) (node (node (node (node (lf 75399) (lf 201607) (lf 75399) (lf 75399)) (node (lf 7394316839) (lf 14589760677918) (lf 7394316839) (lf 7394316839)) (node (lf 21861400079406) (lf 6909074462504968) (lf 21861400079406) (lf 21861400079406)) (node (lf 61197001) (lf 13081949796400) (lf 61197001) (lf 61197001))) (node (node (lf 7048439726935172) (lf 24201969716) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14641550861) (lf 7050091930091566) (lf 14641550861) (lf 14641550861)) (node (lf 27030030985) (lf 11015017736206) (lf 27030030985) (lf 27030030985)) (lf 33484557013)) (node (node (lf 21647138445) (lf 8738113142679568) (lf 21647138445) (lf 21647138445)) (node (lf 8737021457) (lf 14523736024072) (lf 8737021457) (lf 8737021457)) (node (lf 8599858840176788) (lf 22053679140) (lf 8599858840176788) (lf 8599858840176788)) (lf 208141)) (node (node (lf 7616011) (lf 11979749609500) (lf 7616011) (lf 7616011)) (node (lf 25683650215) (lf 14523744937002) (lf 25683650215) (lf 25683650215)) (node (lf 54885) (lf 12941289091108) (lf 54885) (lf 54885)) (lf 207165))) (node (node (node (lf 18094597) (lf 26218093596) (lf 18094597) (lf 18094597)) (node (lf 14103629349) (lf 7190141419416616) (lf 14103629349) (lf 14103629349)) (node (lf 97951) (lf 21511561228) (lf 97951) (lf 97951)) (node (lf 62772907) (lf 16243057784888) (lf 62772907) (lf 62772907))) (node (node (lf 53302923) (lf 25812582464) (lf 53302923) (lf 53302923)) (node (lf 31855040141) (lf 7261198969503796) (lf 31855040141) (lf 31855040141)) (node (lf 11688645605233732) (lf 12938336301070) (lf 11688645605233732) (lf 11688645605233732)) (lf 126707)) (node (node (lf 7121154581) (lf 12389920552984) (lf 7121154581) (lf 7121154581)) (node (lf 47539859) (lf 16246153730062) (lf 47539859) (lf 47539859)) (node (lf 102039) (lf 15965777612842) (lf 102039) (lf 102039)) (lf 220445)) (node (node (lf 10069198377858062) (lf 13767268129820) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16255315497) (lf 14525357653042) (lf 16255315497) (lf 16255315497)) (node (lf 124651) (lf 22294847526) (lf 124651) (lf 124651)) (lf 210255))) (node (node (node (lf 3936775) (lf 13216058474526) (lf 3936775) (lf 3936775)) (node (lf 14107824649) (lf 14591102855208) (lf 14107824649) (lf 14107824649)) (node (lf 25953925280) (lf 8314800625960972) (lf 25953925280) (lf 25953925280)) (lf 25166254480430)) (node (node (lf 27560057477) (lf 6062176698642448) (lf 27560057477) (lf 27560057477)) (node (lf 6589009423) (lf 8738942876680246) (lf 6589009423) (lf 6589009423)) (node (lf 11759152057322510) (lf 11289871009812) (lf 11759152057322510) (lf 11759152057322510)) (lf 63085)) (node (node (lf 7471476828873860) (lf 6415395885439000) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 15718443557) (lf 28363014180) (lf 15718443557) (lf 15718443557)) (node (lf 56994457) (lf 31180509240) (lf 56994457) (lf 56994457)) (lf 204071)) (node (node (lf 25812090000) (lf 14182002491420) (lf 25812090000) (lf 25812090000)) (node (lf 50166451) (lf 16243057796668) (lf 50166451) (lf 50166451)) (node (lf 64344805) (lf 8316590822030374) (lf 64344805) (lf 64344805)) (lf 215393))) (node (node (node (lf 9808654857) (lf 13217267744812) (lf 9808654857) (lf 9808654857)) (node (lf 23533541003) (lf 7472304129867820) (lf 23533541003) (lf 23533541003)) (node (lf 30791801541) (lf 16786373238796) (lf 30791801541) (lf 30791801541)) (lf 62511336)) (node (node (lf 23529857679) (lf 8736601314180112) (lf 23529857679) (lf 23529857679)) (node (lf 25681548943) (lf 17068231540800) (lf 25681548943) (lf 25681548943)) (node (lf 109267) (lf 16787446980628) (lf 109267) (lf 109267)) (lf 199555)) (node (node (lf 7656975881) (lf 7261195211407384) (lf 7656975881) (lf 7656975881)) (node (lf 32930876053) (lf 16383598451748) (lf 32930876053) (lf 32930876053)) (node (lf 25475669) (lf 11704337454116) (lf 25475669) (lf 25475669)) (lf 208177)) (node (node (lf 5263726380768838660) (lf 8737565265909790) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17070621) (lf 6624850704607240) (lf 17070621) (lf 17070621)) (node (lf 61197991) (lf 8175716430542890) (lf 61197991) (lf 61197991)) (lf 207213))))) (node (node (node (node (node (lf 5639) (lf 205711) (lf 5639) (lf 5639)) (node (lf 24337795717) (lf 12390737405982) (lf 24337795717) (lf 24337795717)) (node (lf 11122667827517468) (lf 11288262494216) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 119401) (lf 8601227433662506) (lf 119401) (lf 119401))) (node (node (lf 4758337233298133508) (lf 17068647837740) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8245123388097674) (lf 8739766168229932) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8036632260609156) (lf 15961736376332) (lf 8036632260609156) (lf 8036632260609156)) (lf 16937804211378)) (node (node (lf 7259957204161670) (lf 11564224630800) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32123997839) (lf 17069842153548) (lf 32123997839) (lf 32123997839)) (node (lf 15727897157) (lf 16237689073684) (lf 15727897157) (lf 15727897157)) (lf 209815)) (node (node (lf 9857679021582344) (lf 7473126079240216) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16792832788628) (lf 28363485222) (lf 16792832788628) (lf 16792832788628)) (node (lf 47701) (lf 12254091698212) (lf 47701) (lf 47701)) (lf 207155))) (node (node (node (lf 99979) (lf 17068640497680) (lf 99979) (lf 99979)) (node (lf 24607806119) (lf 8737566608087080) (lf 24607806119) (lf 24607806119)) (node (lf 99007) (lf 6624438924614668) (lf 99007) (lf 99007)) (node (lf 61182633) (lf 16792815695920) (lf 61182633) (lf 61182633))) (node (node (lf 7084555) (lf 13426115510326) (lf 7084555) (lf 7084555)) (node (lf 14645748269) (lf 13767274434606) (lf 14645748269) (lf 14645748269)) (node (lf 31325522569) (lf 21512089614) (lf 31325522569) (lf 31325522569)) (lf 17075377129652)) (node (node (lf 21647137417) (lf 7472300371771408) (lf 21647137417) (lf 21647137417)) (node (lf 10699422554935312) (lf 16383591111688) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 36375) (lf 11704633152550) (lf 36375) (lf 36375)) (lf 198933)) (node (node (lf 79499) (lf 14591099686940) (lf 79499) (lf 79499)) (node (lf 16930540709014) (lf 15971283161130) (lf 16930540709014) (lf 16930540709014)) (node (lf 54851) (lf 6697971986495524) (lf 54851) (lf 54851)) (lf 219457))) (node (node (node (lf 39129733) (lf 25812566044) (lf 39129733) (lf 39129733)) (node (lf 14107824679) (lf 7190828614189096) (lf 14107824679) (lf 14107824679)) (node (lf 8740698673) (lf 13490529011724) (lf 8740698673) (lf 8740698673)) (node (lf 12814616116631596) (lf 16799258171448) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 10342375949) (lf 26894712904) (lf 10342375949) (lf 10342375949)) (node (lf 12942525941900) (lf 7473129837336628) (lf 12942525941900) (lf 12942525941900)) (node (lf 53840525) (lf 8316450161850382) (lf 53840525) (lf 53840525)) (lf 31779433)) (node (node (lf 4974933052512019460) (lf 6414433812757528) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 7664330277) (lf 14522665423892) (lf 7664330277) (lf 7664330277)) (node (lf 23374409) (lf 41971760) (lf 23374409) (lf 23374409)) (lf 218399)) (node (node (lf 13078217176214) (lf 12531118139420) (lf 13078217176214) (lf 13078217176214)) (node (lf 7664325145) (lf 16795918985266) (lf 7664325145) (lf 7664325145)) (node (lf 28627557) (lf 6626916315456550) (lf 28627557) (lf 28627557)) (lf 221519))) (node (node (node (lf 43848327) (lf 21918957598) (lf 43848327) (lf 43848327)) (node (lf 22726396040) (lf 8737704583912492) (lf 22726396040) (lf 22726396040)) (node (lf 35395) (lf 6274519346467852) (lf 35395) (lf 35395)) (lf 122599)) (node (node (lf 14041895736452) (lf 11839088900112) (lf 14041895736452) (lf 14041895736452)) (node (lf 8468059687) (lf 7472856570040384) (lf 8468059687) (lf 8468059687)) (node (lf 54368969) (lf 8596276678510612) (lf 54368969) (lf 54368969)) (lf 64872127)) (node (node (lf 14430743) (lf 6767377047903256) (lf 14430743) (lf 14430743)) (node (lf 15717386773) (lf 28369305660) (lf 15717386773) (lf 15717386773)) (node (lf 47643) (lf 16243071440956) (lf 47643) (lf 47643)) (lf 203051)) (node (node (lf 22051) (lf 27405621276) (lf 22051) (lf 22051)) (node (lf 50161323) (lf 16246166313022) (lf 50161323) (lf 50161323)) (node (lf 62245541) (lf 12942094393386) (lf 62245541) (lf 62245541)) (lf 200035)))) (node (node (node (node (lf 4650039322884967428) (lf 200053) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30783396517) (lf 7050089782607902) (lf 30783396517) (lf 30783396517)) (node (lf 25953659565) (lf 6626362533106696) (lf 25953659565) (lf 25953659565)) (node (lf 6489412817325690920) (lf 16241715602480) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 22722974341) (lf 13217536180270) (lf 22722974341) (lf 22722974341)) (node (lf 6588487181) (lf 8740315924047916) (lf 6588487181) (lf 6588487181)) (node (lf 52792967) (lf 8175712404011020) (lf 52792967) (lf 52792967)) (lf 31779381)) (node (node (lf 74257) (lf 6767375974161424) (lf 74257) (lf 74257)) (node (lf 16380782793870) (lf 17070915895380) (lf 16380782793870) (lf 16380782793870)) (node (lf 6128983214008076308) (lf 8597925945964564) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 201993)) (node (node (lf 29167530633) (lf 11978407427100) (lf 29167530633) (lf 29167530633)) (node (lf 15986880051) (lf 14525354507302) (lf 15986880051) (lf 15986880051)) (node (lf 58043085) (lf 15964957597732) (lf 58043085) (lf 58043085)) (lf 210231))) (node (node (node (lf 68101) (lf 13424765463576) (lf 68101) (lf 68101)) (node (lf 8104385361822854) (lf 11979762719784) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 50691759) (lf 10189285632012) (lf 50691759) (lf 50691759)) (node (lf 29153899) (lf 16799526607920) (lf 29153899) (lf 29153899))) (node (node (lf 37558923) (lf 17066889348662) (lf 37558923) (lf 37558923)) (node (lf 14641547789) (lf 8740316192483374) (lf 14641547789) (lf 14641547789)) (node (lf 28089931) (lf 11289065703438) (lf 28089931) (lf 28089931)) (lf 17075373451444)) (node (node (lf 11014615144584) (lf 8739762410133520) (lf 11014615144584) (lf 11014615144584)) (node (lf 91699) (lf 14521858541582) (lf 91699) (lf 91699)) (node (lf 111303) (lf 15965240741926) (lf 111303) (lf 111303)) (lf 211225)) (node (node (lf 9998691925767188) (lf 13217241782300) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 7664855593) (lf 28366627888) (lf 7664855593) (lf 7664855593)) (node (lf 120549) (lf 8386821859342372) (lf 120549) (lf 120549)) (lf 202053))) (node (node (node (lf 43326085) (lf 51167260) (lf 43326085) (lf 43326085)) (node (lf 14105727525) (lf 8738940997632040) (lf 14105727525) (lf 14105727525)) (node (lf 17071665) (lf 16789063919628) (lf 17071665) (lf 17071665)) (node (lf 62245581) (lf 8317006091683900) (lf 62245581) (lf 62245581))) (node (node (lf 4830535838627795972) (lf 17070130262094) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16243074877580) (lf 14592713467956) (lf 16243074877580) (lf 16243074877580)) (node (lf 31863442061) (lf 21513658388) (lf 31863442061) (lf 31863442061)) (lf 33485089513)) (node (node (lf 24333593221) (lf 6415121007530008) (lf 24333593221) (lf 24333593221)) (node (lf 7126927893) (lf 14525081352212) (lf 7126927893) (lf 7126927893)) (node (lf 31769177) (lf 31180509232) (lf 31769177) (lf 31769177)) (lf 202021)) (node (node (lf 21650813585) (lf 17066620905500) (lf 21650813585) (lf 21650813585)) (node (lf 16257413673) (lf 31193878584) (lf 16257413673) (lf 16257413673)) (node (lf 30726757) (lf 16789862903846) (lf 30726757) (lf 30726757)) (lf 221525))) (node (node (node (lf 52252295) (lf 12529536101416) (lf 52252295) (lf 52252295)) (node (lf 31182899336) (lf 12392616454188) (lf 31182899336) (lf 31182899336)) (node (lf 100933) (lf 8315212942824460) (lf 100933) (lf 100933)) (lf 62772911)) (node (node (lf 6316368399) (lf 14038120544272) (lf 6316368399) (lf 6316368399)) (node (lf 8468057615) (lf 14044568262720) (lf 8468057615) (lf 8468057615)) (node (lf 106129) (lf 11702189970452) (lf 106129) (lf 106129)) (lf 64609470)) (node (node (lf 40185479) (lf 7471476811786264) (lf 40185479) (lf 40185479)) (node (lf 32932981427) (lf 14522669618212) (lf 32932981427) (lf 32932981427)) (node (lf 6237280849675981850) (lf 11429457447972) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 215343)) (node (node (lf 87715) (lf 28479367196) (lf 87715) (lf 87715)) (node (lf 25550738586) (lf 16799283079276) (lf 25550738586) (lf 25550738586)) (node (lf 118375) (lf 8315766725174314) (lf 118375) (lf 118375)) (lf 201065)))) (node (node (node (node (lf 83589) (lf 203659) (lf 83589) (lf 83589)) (node (lf 8034428933981316) (lf 13215371132958) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8740695583) (lf 12937530994696) (lf 8740695583) (lf 8740695583)) (node (lf 61197993) (lf 31165804592) (lf 61197993) (lf 61197993))) (node (node (lf 5921439234722948) (lf 26218119214) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14641550885) (lf 8738117169211438) (lf 14641550885) (lf 14641550885)) (node (lf 11964549641) (lf 8316587332369420) (lf 11964549641) (lf 11964549641)) (lf 33484564181)) (node (node (lf 6581131785) (lf 6767788291024912) (lf 6581131785) (lf 6581131785)) (node (lf 6589012497) (lf 14522125405192) (lf 6589012497) (lf 6589012497)) (node (lf 8600134121530564) (lf 11704364717092) (lf 8600134121530564) (lf 8600134121530564)) (lf 199949)) (node (node (lf 14864921996424) (lf 14177439071260) (lf 14864921996424) (lf 14864921996424)) (node (lf 5586648824694721558) (lf 16383598976038) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 48671) (lf 12254093272100) (lf 48671) (lf 48671)) (lf 198973))) (node (node (node (lf 18092549) (lf 26212352024) (lf 18092549) (lf 18092549)) (node (lf 6587436581) (lf 12392079583272) (lf 6587436581) (lf 6587436581)) (node (lf 97975) (lf 8595176093132812) (lf 97975) (lf 97975)) (node (lf 62248651) (lf 13081949796408) (lf 62248651) (lf 62248651))) (node (node (lf 40705675) (lf 14044996081728) (lf 40705675) (lf 40705675)) (node (lf 31855040165) (lf 12531129150516) (lf 31855040165) (lf 31855040165)) (node (lf 8247326714725514) (lf 6626363338413070) (lf 8247326714725514) (lf 8247326714725514)) (lf 127735)) (node (node (lf 76309) (lf 10878086297624) (lf 76309) (lf 76309)) (node (lf 5516420680164066322) (lf 28357193742) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126675) (lf 12942120613930) (lf 126675) (lf 126675)) (lf 211229)) (node (node (lf 81439) (lf 12392873352220) (lf 81439) (lf 81439)) (node (lf 8739122713) (lf 31999188016) (lf 8739122713) (lf 8739122713)) (node (lf 120551) (lf 8601226628356132) (lf 120551) (lf 120551)) (lf 214345))) (node (node (node (lf 51726981) (lf 13423693290526) (lf 51726981) (lf 51726981)) (node (lf 7663276553) (lf 14041347037224) (lf 7663276553) (lf 7663276553)) (node (lf 17068593) (lf 11288799365132) (lf 17068593) (lf 17068593)) (node (lf 122479) (lf 8390123615475772) (lf 122479) (lf 122479))) (node (node (lf 27560057483) (lf 33337176160) (lf 27560057483) (lf 27560057483)) (node (lf 6589011471) (lf 7261199237939254) (lf 6589011471) (lf 6589011471)) (node (lf 11759152057324614) (lf 15964432289812) (lf 11759152057324614) (lf 11759152057324614)) (lf 17144231350488)) (node (node (lf 12389946041476) (lf 7470652178059288) (lf 12389946041476) (lf 12389946041476)) (node (lf 8202250773) (lf 16246155302932) (lf 8202250773) (lf 8202250773)) (node (lf 31765017) (lf 23932727346) (lf 31765017) (lf 31765017)) (lf 197927)) (node (node (lf 13215790084240) (lf 24452819996) (lf 13215790084240) (lf 13215790084240)) (node (lf 5624718865320142888) (lf 14525360274492) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 30722597) (lf 8316453383075878) (lf 30722597) (lf 30722597)) (lf 207763))) (node (node (node (lf 9808646663) (lf 26216546344) (lf 9808646663) (lf 9808646663)) (node (lf 10492233063875594) (lf 8738254339730476) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5840189336935760900) (lf 12938067861516) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 122605)) (node (node (lf 4865508142411944966) (lf 6132957760207888) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 25681548967) (lf 8739906291539008) (lf 25681548967) (lf 25681548967)) (node (lf 27702431888) (lf 19878928404) (lf 27702431888) (lf 27702431888)) (lf 49729)) (node (node (lf 48053911) (lf 7471614250740760) (lf 48053911) (lf 48053911)) (node (lf 25414683285) (lf 14525353983012) (lf 25414683285) (lf 25414683285)) (node (lf 108235) (lf 8596416264948772) (lf 108235) (lf 108235)) (lf 201009)) (node (node (lf 5262036981152760836) (lf 11566103679006) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740170269) (lf 11014210853896) (lf 8740170269) (lf 8740170269)) (node (lf 62771943) (lf 16790399774762) (lf 62771943) (lf 62771943)) (lf 199021)))) (node (node (node (node (lf 83591) (lf 213919) (lf 83591) (lf 83591)) (node (lf 5298136284355380230) (lf 8740314044999710) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 21861400075294) (lf 8175711867140104) (lf 21861400075294) (lf 21861400075294)) (node (lf 61196969) (lf 13494268229680) (lf 61196969) (lf 61196969))) (node (node (lf 7048439728771718) (lf 26219692084) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8200149541) (lf 7261198164197422) (lf 8200149541) (lf 8200149541)) (node (lf 52792969) (lf 11291506264078) (lf 52792969) (lf 52792969)) (lf 33484556981)) (node (node (lf 38084237) (lf 6767925729979408) (lf 38084237) (lf 38084237)) (node (lf 8737020433) (lf 28355620872) (lf 8737020433) (lf 8737020433)) (node (lf 8600133718083732) (lf 12941315307556) (lf 8600133718083732) (lf 8600133718083732)) (lf 206095)) (node (node (lf 41760403) (lf 12392068042780) (lf 41760403) (lf 41760403)) (node (lf 24608853655) (lf 28364533802) (lf 24608853655) (lf 24608853655)) (node (lf 58981) (lf 13078728568868) (lf 58981) (lf 58981)) (lf 205119))) (node (node (node (lf 9710085) (lf 24201947164) (lf 9710085) (lf 9710085)) (node (lf 7663276583) (lf 7471616398224424) (lf 7663276583) (lf 7663276583)) (node (lf 50163375) (lf 12253578421260) (lf 50163375) (lf 50163375)) (node (lf 61707947) (lf 16380497262648) (lf 61707947) (lf 61707947))) (node (node (lf 7118946179815563) (lf 26222837824) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25412586125) (lf 7472305203609652) (lf 25412586125) (lf 25412586125)) (node (lf 11688645605233676) (lf 13075775778830) (lf 11688645605233676) (lf 11688645605233676)) (lf 126695)) (node (node (lf 11416121877) (lf 13214557419544) (lf 11416121877) (lf 11416121877)) (node (lf 63793843) (lf 16383592684558) (lf 63793843) (lf 63793843)) (node (lf 126615) (lf 16240655521834) (lf 126615) (lf 126615)) (lf 210207)) (node (node (lf 10069198377856014) (lf 14179586563100) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16255315481) (lf 14526162962482) (lf 16255315481) (lf 16255315481)) (node (lf 124611) (lf 12941557522470) (lf 124611) (lf 124611)) (lf 213327))) (node (node (node (lf 10228231) (lf 13426109218846) (lf 10228231) (lf 10228231)) (node (lf 22726658697) (lf 8740315387177000) (lf 22726658697) (lf 22726658697)) (node (lf 50691260) (lf 8596275604768780) (lf 50691260) (lf 50691260)) (lf 25166253431854)) (node (node (lf 11839114384516) (lf 6765864145661968) (lf 11839114384516) (lf 11839114384516)) (node (lf 14911036967) (lf 14180665039926) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853350202382) (lf 6274108103346196) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 60013)) (node (node (lf 14592727393412) (lf 7470927055968280) (lf 14592727393412) (lf 14592727393412)) (node (lf 15718443541) (lf 28364587050) (lf 15718443541) (lf 15718443541)) (node (lf 65385161) (lf 31717382200) (lf 65385161) (lf 65385161)) (lf 207143)) (node (node (lf 13215790084240) (lf 14594320924700) (lf 13215790084240) (lf 13215790084240)) (node (lf 50166443) (lf 16246165788732) (lf 50166443) (lf 50166443)) (node (lf 61196997) (lf 8598065800838182) (lf 61196997) (lf 61196997)) (lf 217441))) (node (node (node (lf 4757210232804084740) (lf 13426112888876) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31587130027) (lf 13217250181164) (lf 31587130027) (lf 31587130027)) (node (lf 30791797381) (lf 12250872046604) (lf 30791797381) (lf 30791797381)) (lf 124531)) (node (node (lf 27824824975) (lf 6133644954980368) (lf 27824824975) (lf 27824824975)) (node (lf 32128196267) (lf 14595397822536) (lf 32128196267) (lf 32128196267)) (node (lf 108227) (lf 12251945788436) (lf 108227) (lf 108227)) (lf 201987)) (node (node (lf 7656974857) (lf 7472301445513240) (lf 7656974857) (lf 7656974857)) (node (lf 12943601780884) (lf 16795915315236) (lf 12943601780884) (lf 12943601780884)) (node (lf 25475661) (lf 6626366291203108) (lf 25475661) (lf 25475661)) (lf 197939)) (node (node (lf 5263726381305709572) (lf 6767377853209630) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8201198109) (lf 11703821554696) (lf 8201198109) (lf 8201198109)) (node (lf 62770855) (lf 8316453919946794) (lf 62770855) (lf 62770855)) (lf 209261))))) (node (node (node (node (node (lf 9735) (lf 209263) (lf 9735) (lf 9735)) (node (lf 30783394469) (lf 8738115021727774) (lf 30783394469) (lf 30783394469)) (node (lf 50690741) (lf 6625950216243208) (lf 50690741) (lf 50690741)) (node (lf 12674634408839240) (lf 8601364872617002) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 22720877191) (lf 12530341407790) (lf 22720877191) (lf 22720877191)) (node (lf 88621) (lf 14179322862636) (lf 88621) (lf 88621)) (node (lf 8036632797480068) (lf 16236615331852) (lf 8036632797480068) (lf 8036632797480068)) (lf 125557)) (node (node (lf 7259959083474570) (lf 8737288508952592) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32128196239) (lf 14596203128910) (lf 32128196239) (lf 32128196239)) (node (lf 15725791765) (lf 16787446984724) (lf 15725791765) (lf 15725791765)) (lf 220075)) (node (node (lf 21649239689) (lf 14588955371544) (lf 21649239689) (lf 21649239689)) (node (lf 93751) (lf 12941563557926) (lf 93751) (lf 93751)) (node (lf 24422941) (lf 22026412068) (lf 24422941) (lf 24422941)) (lf 208179))) (node (node (node (lf 83603) (lf 26212317208) (lf 83603) (lf 83603)) (node (lf 24607805063) (lf 6415535471877160) (lf 24607805063) (lf 24607805063)) (node (lf 25954184879) (lf 11015017211916) (lf 25954184879) (lf 25954184879)) (node (lf 33481396905) (lf 16243326221360) (lf 33481396905) (lf 33481396905))) (node (node (lf 11278859) (lf 24470405174) (lf 11278859) (lf 11278859)) (node (lf 14642600461) (lf 14042152343598) (lf 14642600461) (lf 14642600461)) (node (lf 61182601) (lf 12940773718030) (lf 61182601) (lf 61182601)) (lf 17075377121460)) (node (node (lf 38083209) (lf 13213492084752) (lf 38083209) (lf 38083209)) (node (lf 10700453750265872) (lf 14522663326732) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 60951) (lf 22322110502) (lf 60951) (lf 60951)) (lf 202005)) (node (node (lf 8194894349) (lf 22573764636) (lf 8194894349) (lf 8194894349)) (node (lf 16929599868054) (lf 16246161070122) (lf 16929599868054) (lf 16929599868054)) (node (lf 58947) (lf 6909078220601380) (lf 58947) (lf 58947)) (lf 222127))) (node (node (node (lf 43324037) (lf 26222821404) (lf 43324037) (lf 43324037)) (node (lf 14103629321) (lf 7261197358891048) (lf 14103629321) (lf 14103629321)) (node (lf 17071677) (lf 15964430192652) (lf 17071677) (lf 17071677)) (node (lf 62248653) (lf 8316593774820412) (lf 62248653) (lf 62248653))) (node (node (lf 10346570253) (lf 17069324955720) (lf 10346570253) (lf 10346570253)) (node (lf 16243074880676) (lf 8739767241971764) (lf 16243074880676) (lf 16243074880676)) (node (lf 58038925) (lf 8386818906552334) (lf 58038925) (lf 58038925)) (lf 31779385)) (node (node (lf 4974933053048890372) (lf 6766277536267288) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 7664330261) (lf 28358762516) (lf 7664330261) (lf 7664330261)) (node (lf 31765077) (lf 25274906672) (lf 31765077) (lf 31765077)) (lf 220447)) (node (node (lf 13078217176206) (lf 13218315528220) (lf 13078217176206) (lf 13078217176206)) (node (lf 16255314473) (lf 28369254456) (lf 16255314473) (lf 16255314473)) (node (lf 30724709) (lf 12941557526566) (lf 30724709) (lf 30724709)) (lf 212309))) (node (node (node (lf 52236935) (lf 26213924894) (lf 52236935) (lf 52236935)) (node (lf 31182900388) (lf 6767792049121324) (lf 31182900388) (lf 31182900388)) (node (lf 101059) (lf 11701116228620) (lf 101059) (lf 101059)) (lf 62770863)) (node (node (lf 14041896524420) (lf 11976528377872) (lf 14041896524420) (lf 14041896524420)) (node (lf 6319525391) (lf 13769690353728) (lf 6319525391) (lf 6319525391)) (node (lf 106189) (lf 6626089265810452) (lf 106189) (lf 106189)) (lf 126190)) (node (node (lf 14433815) (lf 6415945641256984) (lf 14433815) (lf 14433815)) (node (lf 5552520258781464596) (lf 31730778220) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 42571) (lf 16380510395452) (lf 42571) (lf 42571)) (lf 204075)) (node (node (lf 26147) (lf 17069842143260) (lf 26147) (lf 26147)) (node (lf 50157211) (lf 16386429344872) (lf 50157211) (lf 50157211)) (node (lf 64342725) (lf 16240641859626) (lf 64342725) (lf 64342725)) (lf 202083)))) (node (node (node (node (lf 69253) (lf 205173) (lf 69253) (lf 69253)) (node (lf 6345029317903492) (lf 7190827272011806) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 25819441324) (lf 18268315656) (lf 25819441324) (lf 25819441324)) (node (lf 12674634408824872) (lf 16791473513520) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 22722978441) (lf 13426113413166) (lf 22722978441) (lf 22722978441)) (node (lf 14642600491) (lf 17065547186220) (lf 14642600491) (lf 14642600491)) (node (lf 8106588688450694) (lf 8316449893414924) (lf 8106588688450694) (lf 8106588688450694)) (lf 16271059509)) (node (node (lf 2285640201) (lf 7189588442373136) (lf 2285640201) (lf 2285640201)) (node (lf 16380782791822) (lf 28364553770) (lf 16380782791822) (lf 16380782791822)) (node (lf 32941388501) (lf 8598063384919060) (lf 32941388501) (lf 32941388501)) (lf 206089)) (node (node (lf 11015690987656) (lf 12528165338140) (lf 11015690987656) (lf 11015690987656)) (node (lf 8470687271) (lf 14526159816742) (lf 8470687271) (lf 8470687271)) (node (lf 58042572) (lf 16239836553252) (lf 58042572) (lf 58042572)) (lf 214327))) (node (node (node (lf 3412485) (lf 13216056901656) (lf 3412485) (lf 3412485)) (node (lf 8104935117636742) (lf 8737704047041576) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50691743) (lf 6273007517968396) (lf 50691743) (lf 50691743)) (node (lf 28628523) (lf 16241715605554) (lf 28628523) (lf 28628523))) (node (node (lf 40704651) (lf 17068650459190) (lf 40704651) (lf 40704651)) (node (lf 14645746189) (lf 17065815621678) (lf 14645746189) (lf 14645746189)) (node (lf 61709003) (lf 6625951021549582) (lf 61709003) (lf 61709003)) (lf 126583)) (node (node (lf 13380115) (lf 14587881629712) (lf 13380115) (lf 13380115)) (node (lf 15449482771) (lf 14522126978062) (lf 15449482771) (lf 15449482771)) (node (lf 126681) (lf 22858981418) (lf 126681) (lf 126681)) (lf 213273)) (node (node (lf 9998691925767180) (lf 14591636559900) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 7664855577) (lf 55341104) (lf 7664855577) (lf 7664855577)) (node (lf 124645) (lf 8597928093448228) (lf 124645) (lf 124645)) (lf 204101))) (node (node (node (lf 51714693) (lf 33337176092) (lf 51714693) (lf 51714693)) (node (lf 7661177353) (lf 13766469128232) (lf 7661177353) (lf 7661177353)) (node (lf 8740172337) (lf 5992632050796556) (lf 8740172337) (lf 8740172337)) (node (lf 62245549) (lf 8387374836385852) (lf 62245549) (lf 62245549))) (node (node (lf 4830535840238408708) (lf 28496937044) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 89647) (lf 8740316997789748) (lf 89647) (lf 89647)) (node (lf 31867640461) (lf 12253580518420) (lf 31867640461) (lf 31867640461)) (lf 17144231350488)) (node (node (lf 28628560517) (lf 6766964731039768) (lf 28628560517) (lf 28628560517)) (node (lf 15717393957) (lf 14525349788692) (lf 15717393957) (lf 15717393957)) (node (lf 25473561) (lf 31717382192) (lf 25473561) (lf 25473561)) (lf 204069)) (node (node (lf 25946308249) (lf 13218583964700) (lf 25946308249) (lf 25946308249)) (node (lf 16257413657) (lf 31730751544) (lf 16257413657) (lf 16257413657)) (node (lf 28625477) (lf 6697972254930982) (lf 28625477) (lf 28625477)) (lf 214359))) (node (node (node (lf 70153) (lf 13216730873896) (lf 70153) (lf 70153)) (node (lf 87595) (lf 8738116900775980) (lf 87595) (lf 87595)) (node (lf 11428729413) (lf 8596687921632268) (lf 11428729413) (lf 11428729413)) (lf 62770863)) (node (node (lf 10611335695) (lf 14175560022032) (lf 10611335695) (lf 10611335695)) (node (lf 14914706983) (lf 8739768852584512) (lf 14914706983) (lf 14914706983)) (node (lf 105161) (lf 8315214016566292) (lf 105161) (lf 105161)) (lf 64609470)) (node (node (lf 48050839) (lf 12389932099608) (lf 48050839) (lf 48050839)) (node (lf 24340417173) (lf 14523743364132) (lf 24340417173) (lf 24340417173)) (node (lf 113363) (lf 11429459545124) (lf 113363) (lf 113363)) (lf 216367)) (node (node (lf 91811) (lf 17070915889180) (lf 91811) (lf 91811)) (node (lf 25279681690) (lf 16799551514734) (lf 25279681690) (lf 25279681690)) (node (lf 29151847) (lf 8597241703982122) (lf 29151847) (lf 29151847)) (lf 202089)))) (node (node (node (node (lf 99973) (lf 215971) (lf 99973) (lf 99973)) (node (lf 8034429470852228) (lf 8738939655454750) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740691487) (lf 16785836371976) (lf 8740691487) (lf 8740691487)) (node (lf 33481412265) (lf 31703724080) (lf 33481412265) (lf 33481412265))) (node (node (lf 7047339141565572) (lf 17068648362030) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8199099917) (lf 12530323844142) (lf 8199099917) (lf 8199099917)) (node (lf 14112033289) (lf 8600948529221644) (lf 14112033289) (lf 14112033289)) (lf 33484564149)) (node (node (lf 18698144586764) (lf 7190000759236624) (lf 18698144586764) (lf 18698144586764)) (node (lf 8737021481) (lf 14522662278152) (lf 8737021481) (lf 8737021481)) (node (lf 7755433910044820) (lf 22053675044) (lf 7755433910044820) (lf 7755433910044820)) (lf 203021)) (node (node (lf 14864921995400) (lf 21231582236) (lf 14864921995400) (lf 14864921995400)) (node (lf 5588619561984091174) (lf 16795915839526) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 24202299619416) (lf 8315765919867940) (lf 24202299619416) (lf 24202299619416)) (lf 203069))) (node (node (node (lf 5511685) (lf 17068642594840) (lf 5511685) (lf 5511685)) (node (lf 7661178405) (lf 8738116363905064) (lf 7661178405) (lf 7661178405)) (node (lf 50159263) (lf 11291505739788) (lf 50159263) (lf 50159263)) (node (lf 62248619) (lf 13494268229688) (lf 62248619) (lf 62248619))) (node (node (lf 44899979) (lf 14182024780864) (lf 44899979) (lf 44899979)) (node (lf 25412589197) (lf 8738255413472308) (lf 25412589197) (lf 25412589197)) (node (lf 105037) (lf 19073622030) (lf 105037) (lf 105037)) (lf 65400551)) (node (node (lf 11415071251) (lf 11565283686424) (lf 11415071251) (lf 11415071251)) (node (lf 10774258872239122) (lf 14525079779342) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 108183) (lf 13079559568426) (lf 108183) (lf 108183)) (lf 212253)) (node (node (lf 10069194215795726) (lf 12530312829980) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 16257413687) (lf 28366630962) (lf 16257413687) (lf 16257413687)) (node (lf 124647) (lf 6626366559638566) (lf 124647) (lf 124647)) (lf 212301))) (node (node (node (lf 6907426824589445) (lf 12528863702046) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14107828777) (lf 8739765631359016) (lf 14107828777) (lf 14107828777)) (node (lf 11263474171670576) (lf 6625950753114124) (lf 11263474171670576) (lf 11263474171670576)) (lf 25166254492718)) (node (node (lf 23257750149) (lf 10464695169040) (lf 23257750149) (lf 23257750149)) (node (lf 14911036971) (lf 7472305472045110) (lf 14911036971) (lf 14911036971)) (node (lf 11758050531118094) (lf 16239310198804) (lf 11758050531118094) (lf 11758050531118094)) (lf 33484820696)) (node (node (lf 14588969297028) (lf 8737289582694424) (lf 14588969297028) (lf 14588969297028)) (node (lf 15719494197) (lf 16383594257428) (lf 15719494197) (lf 15719494197)) (node (lf 56994505) (lf 25274906680) (lf 56994505) (lf 56994505)) (lf 200999)) (node (node (lf 21650550928) (lf 13769684058140) (lf 21650550928) (lf 21650550928)) (node (lf 5624718383880622104) (lf 14526165583932) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 26511909) (lf 8386822127777830) (lf 26511909) (lf 26511909)) (lf 211297))) (node (node (node (lf 5509489161) (lf 17065021599784) (lf 5509489161) (lf 5509489161)) (node (lf 10492233332311050) (lf 7050091661656108) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 28642218693) (lf 13075507339276) (lf 28642218693) (lf 28642218693)) (lf 122601)) (node (node (lf 21378702987) (lf 6766276462525456) (lf 21378702987) (lf 21378702987)) (node (lf 23533014671) (lf 14594324080704) (lf 23533014671) (lf 23533014671)) (node (lf 108115) (lf 12939141603348) (lf 108115) (lf 108115)) (lf 31769153)) (node (node (lf 6414433838244998) (lf 8738251655375896) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32932981413) (lf 15971281588260) (lf 32932981413) (lf 32932981413)) (node (lf 108187) (lf 11704335356964) (lf 108187) (lf 108187)) (lf 203057)) (node (node (lf 5263726381306497570) (lf 6767240414255134) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17070645) (lf 6624438387743752) (lf 17070645) (lf 17070645)) (node (lf 64869095) (lf 6697972791801898) (lf 64869095) (lf 64869095)) (lf 200045)))) (node (node (node (node (lf 99975) (lf 211867) (lf 99975) (lf 99975)) (node (lf 5299825684777029154) (lf 17063668138014) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50691767) (lf 8316449356544008) (lf 50691767) (lf 50691767)) (node (lf 33481411241) (lf 15968178829360) (lf 33481411241) (lf 33481411241))) (node (node (lf 7048439728771716) (lf 17066632212532) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6588484109) (lf 7472304398303278) (lf 6588484109) (lf 6588484109)) (node (lf 61182661) (lf 11428945218574) (lf 61182661) (lf 61182661)) (lf 33484548789)) (node (node (lf 21647138441) (lf 12526297312272) (lf 21647138441) (lf 21647138441)) (node (lf 8737018385) (lf 14525078206472) (lf 8737018385) (lf 8737018385)) (node (lf 45639) (lf 13078754262052) (lf 45639) (lf 45639)) (lf 211217)) (node (node (lf 41760395) (lf 12529507520540) (lf 41760395) (lf 41760395)) (node (lf 25683644055) (lf 14525087119402) (lf 25683644055) (lf 25683644055)) (node (lf 54887) (lf 15964957601828) (lf 54887) (lf 54887)) (lf 209815))) (node (node (node (lf 18098693) (lf 24176781340) (lf 18098693) (lf 18098693)) (node (lf 6587436553) (lf 12529518537768) (lf 6587436553) (lf 6587436553)) (node (lf 50163359) (lf 21511565324) (lf 50163359) (lf 50163359)) (node (lf 16386972554410) (lf 16792815695928) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 72205) (lf 17068242825280) (lf 72205) (lf 72205)) (node (lf 31859235493) (lf 13218323922996) (lf 31859235493) (lf 31859235493)) (node (lf 53843597) (lf 6697969033705486) (lf 53843597) (lf 53843597)) (lf 126647)) (node (node (lf 11422413333) (lf 14588952197144) (lf 11422413333) (lf 11422413333)) (node (lf 8527149196461202) (lf 28361959444) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 16934037458070) (lf 16378094476330) (lf 16934037458070) (lf 16934037458070)) (lf 213279)) (node (node (lf 5155429569463331854) (lf 14591904996380) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8739121705) (lf 15971285258290) (lf 8739121705) (lf 8739121705)) (node (lf 124579) (lf 15965226033190) (lf 124579) (lf 124579)) (lf 215375))) (node (node (node (lf 10231303) (lf 13770109259806) (lf 10231303) (lf 10231303)) (node (lf 31317118629) (lf 17065010315304) (lf 31317118629) (lf 31317118629)) (node (lf 25953925280) (lf 6626088192068620) (lf 25953925280) (lf 25953925280)) (lf 122603)) (node (node (lf 14038137640068) (lf 10464712994832) (lf 14038137640068) (lf 14038137640068)) (node (lf 8468585999) (lf 14592981903414) (lf 8468585999) (lf 8468585999)) (node (lf 62758543) (lf 11289873106964) (lf 62758543) (lf 62758543)) (lf 59965)) (node (node (lf 14592728181380) (lf 11840176281624) (lf 14592728181380) (lf 14592728181380)) (node (lf 8201194005) (lf 55394352) (lf 8201194005) (lf 8201194005)) (node (lf 56988313) (lf 13081975487548) (lf 56988313) (lf 56988313)) (lf 208167)) (node (node (lf 25812086928) (lf 25795002396) (lf 25812086928) (lf 25812086928)) (node (lf 49637035) (lf 16243057802812) (lf 49637035) (lf 49637035)) (node (lf 61196965) (lf 8601364335746086) (lf 61196965) (lf 61196965)) (lf 220075))) (node (node (node (lf 4758337232222555140) (lf 23128227884) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 45438603) (lf 8738941534502956) (lf 45438603) (lf 45438603)) (node (lf 8036632798268098) (lf 8315762698642444) (lf 8036632798268098) (lf 8036632798268098)) (lf 30729779)) (node (node (lf 27829019279) (lf 6344751189086224) (lf 27829019279) (lf 27829019279)) (node (lf 32123999887) (lf 17069305282632) (lf 32123999887) (lf 32123999887)) (node (lf 124627) (lf 8315763772384276) (lf 124627) (lf 124627)) (lf 203659)) (node (node (lf 9855475836790792) (lf 13214565826584) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16792832795812) (lf 14522670142502) (lf 16792832795812) (lf 16792832795812)) (node (lf 49757) (lf 6696735035905060) (lf 49757) (lf 49757)) (lf 199987)) (node (node (lf 24338846373) (lf 11978420542494) (lf 24338846373) (lf 24338846373)) (node (lf 16017965) (lf 21510512648) (lf 16017965) (lf 16017965)) (node (lf 64868007) (lf 8386822664648746) (lf 64868007) (lf 64868007)) (lf 197999))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae8a8643d90fa35a94e27b794ce7b5833279493ed530d4c253d54ef3489ed5530d4fa53b94fe2c58d6a2a294c1538cd6a3698dae34b9e19530cb2278c9ebe3738dd253894c2334887653c93ee07983320b38b2e39e836d7b7cd0e3695edb07b81f201542a72aa8b160a95ed72c588027885ed30b59cc553fd4fe37894f979fcb2a0b183713efc3d279f4f6b40b8f693a2ce8a3ef88ad3d2c62e2c98f4939dcf4e39d4f4b0798f497b3c8827a85ea71d99ea53c0d02a3c05ecb35c8dad7b1c87e77a4a1327c8a117b0c18a0d75ebf21c8dd17aec27a78b4f4b3d288ad7adcf7638f5e3f2b08da5788c2827885e0f35a8da5381c01a3ea8e0572dc86a783503f2ca883272d4e473d38e453ddd03e3dd430b0f69e3d0bfc30a29082fd7accd9e3429e19390cb022c889567aa8e3e390903e4048f763ee89ae28f8b2d7abc9f22a382823478b0e28548ef27d88ed7aac18a08b5df327d9df124cc91224c5ea718b882622b5ea33358dd57a7ca6229e8da5783c6727835e6335a8dd1736cd7e7369e617a6c1f60ef544b2a49449740c4361cc4edf4048edd397cb1609d9e823978301736c86a0d082ea1f69cda74042a727c827a7a642970a9829601542eb0ba87470d083951d0c74229e87457a6cd162855e9726f820d3c6d03e3c64cdb3369e9335d8d7a2e14f834048f817a3c0f20c1544b09e8301511cd1678b544351194423789449731c8767315e8b19c87017a1c9fe2bc5e8309d88020d65e7f2ef842179eca962cb5e772119cc53a3cf4e3a34f1f40b8f1d79ccfb6398d02e3985e6f35b8d662e15e4b2178dd139ede4a39e5e6b02582aa01081c9342c9fe3425e671759c45798c8763774a3327d8b1a28c4a2b27d8a3123bc8ee28a4f4b3d29e160dd5e5f27d8a29781c35a397ce6e3975cd70cc82c6781837104fdcd60c0413b04e801e04f5e1b30c9e19337ccda3378b85796cd2e34e8b85795c27a788c9f27885e5321d8dd1793ccbe3328b85792d03e3eb5e2f2a489f278b4fbf3ef8f49791cd72790caba3108dad78fcc6e1425e3b19c874978dc8660ba9cc578cc86a77a4f9340b8f9178bca160c08f8f3e3903a3975443511944278acd6a789c84a3745e232858f9240b8e720d65e1f2fa8dcd786cd6a3098b8632f8dcd510cdea5105e173ef8e8939bd03a39b5e1339e903e3d05e0f0b78d7e1d25e0b0cc9cca781c35a780ce7a40f8e6977fcd6a34f9dfb2ac8da577dca9e2cb433f0cf83890fcc0820fc5df32c688ee28b5def3008bfe29f5deb35f8dd1779cb8e3628c11778c09607250072e88c893b1ce663a4464f3b190363ba864d3acceb240a900632b5d5f7578e95771c71e2f99dc5776cbf677641cf2f08ca5071c1c600881cd777cac20c95d1f2fe8c767478461776c0d21185dd725c8c89774cbce3525dcf31885d605584e53ccd00a3cc5dcb05585ce1395dc70f0846e177843d770c8ca25c88e976fdd2a3a45dbb00782013d8cfaa3d85db73aa8e91260c9822678af176cc0960aa5daf2328a0e2395dab0d39da7051822206550270298a260ae4e0b3248b8536cce0a4094da33688a5e36c5da31918c12767ceee3f7d02a3f743470d283460155d9b0f2888a74e4e2b40d8e29765ceca37f9cf537ccdf20065d930888641763c5c21915d8b0f187161995d8740a8ff1760dd4a194490f233899a2435d7f2328ba628388e975ec3d202886ea10b4efb3648c1d399d0323be4e133848e6575dcf0240a8ec975cc8ce24340db0368a7d407cf5e402901d75bc64675add5e3fb4e0331b8ca537dc25e33f83ce3d48f5e37d8e023be8e52407866a349877a0a25d670f4809a15e841d756cc5e0f2814e25c9d59758c0d21165d5f40d8ee9756dcfe1394ffb3828ff93aad0323aa5d57053897273f84e9754c3d202a8bd610a5d1325b9d1137fcdfe3ac4fd32d48e0a3f44ec33b08df63b98645753c646752ceaa40c8ee5751ceae750d0363b15d3f09786613c1ce023c15d3b0d3814e14b880a1389d2a3ca5d3774a8e2574cc8ce02a8bd62415d2f23380aa2f5890974ad0323b04eff3ab90363bf5ce30f3848a1c59ce1749dcf6748ceaa37d8fd63045ce3738800e19a5d1f00c85093fdcff638ccfaa38c5d1b38b9d1740a8f59744cfea3225d0f0f480aa2f58425742ca0e4ae5d073fc8e9b40a8e993f3cdfe3f38b51740c16e31d850973fcc8a3b090323fa5cfb25c95dd73dc3ca02f85ce110421340f8e79083c20e00c82111e8c7761e892e573cc0ba2f8844173bcd062ed8d4573adcd20e59ce70cf8055738cbe21114c7331c8af1737cabe0c94f872af8329308d03a3e34c1f3088b32307496725989c5383ce0e3e15cdb35f8dde17f87d9735ce7a40f8e590cbcc7a2bc431f0cb8a620c75cd30b8833a0e55ccf1828461732cb2a0cc9cb9731c3420e25cc329c8a5e72fc1262545cbb20a9cb54bbd2ee72e95b61d795814bbd3024bb87564b85cbb1e0876a55b5cb70b38371059c15e0598af172cc26619f5caf0f083f1) (ReplayFast.packedGroup 6 0x802ce1e3f8600702181bd800c95626c5fff13c87d17fecd2255b413f09e8a920cc813d7fdccd633d5ebb2c382ca7ae5e7f0cc9e7d0c1caaa03c830578bc27e78b5fb30799fb20df5a1f3489a1d04fc2ce04f9edd7fcd8f61499bd17f9dfe67fd9ff26f285526315ff7144853e14e98d17fcc52214998e97f9dfe66c498a214b9aed7f9dfe662785466be5fef144854214e9bf97fac52214a9c417f9c51a14598ad7f8c51214f98dd7f7c0a27f6cbd210b4bf3277812d2fbcbf22fb8a7d7f5caf627c53072a18a922a293057f4cbca160842d78bcb0a78b5fa705585aa138457715d83097d9c5022e15d437508ee95fad8465fa822a651544740e94467d95f9b1d78e5d7d9df665455f933358dd97d9de2a7e4430309d83017bdce6e0d742bf1e49a0d0acc2be00982b178bc2ca3489e2d511d03a51192be78a9f99511de327e99f6640e9fce09e8b0e7bd94e654782ca1de94457bdcde253a9fd27bd93f62178dd57bddef6532885a3755fd3378827a2c38caa3358cd253295127bd93f60e892160789f8a3eb8fb23dd8e6e30889b227c8ad636f83597bdc27a2c3833220c9ef57f3de2a40e5fcb7868da17f1c80e22e5fc32fd84617bdd03e4068e7e36f9ef5284ca8a2845fbf02681b97eec83e22e4853214880e0d086721f55fb731d85f21425fb379589b578bc75e78b5faf21388b90c0c75e0c05fab05885097e9d03a4d88de278a93657e8c1e60db5f9f4af9f9b37892c17e5c84a7a85f9337895197e3c84222e5f8b2bd8b2d30fcc3e3685f8729e8395113c44e0155f832fa8bb62e15f7f20c81da0de5f7b026842d7ddc44a1335f732f09f6f3198b857c1c1de7c189b1313cc4e36b5f6b077836d7d9df664ae8a9e5455f672a48a864af5f6303b93597d7cf663a95f5b29e8dd17d3cdce3748caa2089f4e26d5f570cc83717d4c91e29f5f4f3e28e8e0dd5f4b08483757d1cb6e3525f430b681317cfc15a06e5f3b0cc83597cdc09e2405f3329e83217cbcbce24249ab24489a97cacac27c9cc4636b4a170348a157c8ce7a2cb5f1f047831d7c6cd6a3735f1730f8b857c4cbd675c5cdf0499cdd73bc6fa73b87093eecf823ee5f0f27c8c223ec8b2d7c2c1e60df5f072b5836d7c0c0ca1335e7379c9cd57bfc2ca1de94497bec09e2415ef730889f17bccc463685eef2c2827e34889f17bac0c204b5ee704b9e8300d82a979ecdd2373882232a837a26c9e573e08e85788c9920704f8f02581b90bfcf8e0bf450714187d977dc1660705dcb01082a9770cf7626d4c733a08f7e2c949c331c89c225a43070b2877a0c15d9b24489ad761cc123e78fd9756c0922404f972578af13dcc2c60cc836d356cfae084836d284c8de28489763dc8f950e1c3420e14d4f3568b5e3535d5772b9d5e1955d3f25589ad74ecad626b5d1f2ee890573cc0aa2f5842d26ac95626a5cd72c09ed5733c6721d053ef4fb9e5d53fca7236b53ef02989054d6c77276150fb0338a7d43dc8f6797503b4d693ee43d94fd40dc0a228d4b272c99df540ccb9e755502f2b094e140acb0e788501b2ca9cd5404cb0e7954df71a48df5403c3ca74e500b2c59e813ffc53675645a71699d991b1c6c643e4b232c89e790fccbae0fc4fef0f19dc93f9cb9e7704fcb0f69d1d1e8c79a1e84f4f0f39d3d123c48e73c43772ca837510ec3c610e4a170f59ccd19ac3ce19a46670f3866519bc3ce19b46630f38661110c3c6110443f0f1843d139c3ca13944e30f284e113ac3ca13a44ef0f284ed238c8ca23848e723288e523ac8ca23a43ef0f083ed0fec3c20fe49af2c989ad27cc9f22854a1b27c8a190dfcb2a0df436f2ca836d0decb2a0de49bb2c989b926dcb2626d49ab2c989a926ccb2626c43f70f083f50fac3c20fa4f173d38f15006d02a0064e4f40a8e4d386d02a3864f9f40d8f9d3f1d0364064f5740d8f553a5d0363a54fab40d8fed3dcd0123dc4dfb40b8df93dbd03a3db4f1340e8f113cfcf3e4034fa73cf8fe53d9cf3e3d94e3b3ea8e39387cfaa3874f3b4028f393c9d00a3c94e534028e512d4d0322d44df340c8df13e8d0323ff4b533f18b513e7cfca2d44adb3e98ad9294cfa22944dfb3e78a51006cdfa0065ee32f884470f184457b7c2ce0dccb2a0dc5ed72a78b2f2c88b2d23bcaae2c688ed72ecb2a72e5ecb2b09ec975fc07e75f5ddb0f59dd9773c3ca7735d630f59d6110bc3d210b442b0f4842923fc8ce23f490b2338909108c3d210844270f48425107c3d2107445f0f5845d118c3d6118445b0f58459115c3d611544530f5845128ec9f628e4a2f27d8a2d28dc9f628d496b2358969240c8ce24049072338905247c8d2247450b0f6850919fc3de19f5cb30f79cb10bac8660ba5e1f35d8d09245c91629f5df70db8ad626b5d870b28a9e2c8830679c9df5367cc4236754fb095813953dcd7a78754f32fb8c5143ec6ba1b29b3543dcab243d90fa533cd6a3698dae34a9e19530cd6a36b53ef53f94f653093ee53e4f5b3229d863d653ef)) (q (ReplayFast.packedGroup 6 0x89bccea373626b0288429899c0a288d62630568201897cbb213640d711484560359ded896c3fe1624697708869670462570ff8599747c93e747491b2f28429044c91a0448951894cb5a2dd8d49893c0c204a5deb2159de92f3cbce0279d71892c2c67da624782a9a0a671a2431a299fd88fcd7e376623b341a2112a3ca8e2a895f988dcbca10b62337e5955588bc162070622b2f48429889c84a3755f031369f0204b60878218cf5888c84a22f444f187844e186621f321818e25e621b21288b9885c0ca04c62132f48d49883c3d21be620b0078022080620779589ad733c86273362033468d1655e61ff0ff84c987edbe63649c0987dc8d227e8a7d87cc1a606b80556dadb6a87c85421449c0987cdc5614a9bd187bcb5a2da8c517ccca5e7cc50b361998521509859421c3de0f5874d420c0c20218131042d0864208055041c106000810942bd0ae42c805582fc86e806609735f8d7619f601f126a01d81ec48282f5ec32c49ec10c0c2ca0c05f0f022a079762c6927624af72bd9f0d293c6ba2935feb1449fe97dfc2ce7df5f3b2c09f39289cbce289606b2fea06981bc2d681b473f035873d7bbc1628254a932a49eed0fcc3c20fc4fe701d8fe53f2c5f23f261e70b5a1e57f7c6f67f761eb19e9e1d879c39e79d49c335d9e4e37541732bc817227061e31c286fa3418d45877c95676661db37a8de246061d727e88d22b08d6a29f61d371d990625c9c6d873c81a2314f8766e9a0e1a299c929dca763e161cb31184d5871c7ce2bc61c386f9be61509bc586fc51214a9c2d72fcabe23388d23129cbd86edc3a66085aa6fc61b7639990e14798cd86ccab228b61af2b089fa2348d720b78a7d7c5c7ea7c54c4f2ae8c4d7c5c2822c39e09289ca262424c2f30b9f15404ca9240460c305b8c7683061ab0078032070490f0278bc624361a7007802208545770588575868c3de0f687dd867cd0a2e1619b31f8b85123c3c61234ec73b1866d865c0ca04a61932da850981cc09a81c618f2ef809a109618b76fa0e1861c4ca51061832fd845585fccfe19b617b2ef84c6023842585ac4c285a61773a88e1e03e60cb146a0c985ccbfa1175dab01b9da985bcbf611744f703280c2185444f13d844d3ffcb9e3ff616b2fd80ca117616731784e5858cbfa115615f034845154ed53a0779219856cc5a32261570328459854c0ca114614f2fd8459852c222195614702d80fd850ccf2136613f08780b603e5d4b02f9d4984eddb684361372a595c984cc0ba840612f1c4866584ac71e10f612702e8445848c0ca847c4c2846c94e04c50073169005845cc62139601f2e58bde80783ed844cbde305610f02f85e2840610b753843d841c81616361032f9844183fcc6283160fb2f78cad752cbe675243570cc8b020d560f72bf8b2d7e2ca867e260f31b787dd83bcc1683acfa63af60c78318641839cbfa75860e301c83e9687cac236b4a4f1aa86b26d7472f0a09a1d1cac72e2938729837c16e17b8509836c06672b60d77418c89832c14e83260d374c890602484d9833c94274c60cb31885ae192a0c775084e582fc0be82f60c317f850982fcbe2752c5b61929d4a11060bb2cc8b3e32260b73d98e211cfca7a3738dd22fe86061cf846182ccd0619f604b021823281260af1ac868e6c260ab82a86b21a39b2d82adb421a69c5d252c94a2ee80922425f5b50a9cc773188767d6416b098816a01560a70348ddd828ca3e2928b2e39e8371827d8ea6c4855a7105d8b33f9d89826c0922ee894a2416097159809a0725ebb454906a4269eba468609300a804606e608f6c9855263d5dbb76e81bd822cc767ea608733489e9820c4761209b1181fc04a00b81c981ec31204a607781da07a6d8854a6d2607b14e854272360776c59c4e1559c3581ccbca1095f0f2a19f0d3f0cd966414e473918fc181bc39e0e2606b17c8455819cbd21085c633479c61818d872148986d7bddef639f4a173198bca285842d7abc512147851a6ca9c5e7f498f9718deae0a08f173e68f161b35b6b6c19b6a1479b256ccd8ba6da854e6c959fb67e9b3270685126cb5b33147852a6c25a0301082b967edbda6f085426bc59bb67e9a026cc86ba66e5a031ad86b268059fb71899fa1b29b29817e05e6298512638605f149851a6c2605b6329bc214f9af1815cbca1084a1700a802e7a443632c481920d843672fe8a150d4c3522b28365814c9b22b1cac62cb4acf2b38df9813c09e812c15a06f604705881bd810c9ea80fc9be33d603b0288a39377c46235e8bfa3776037201835d80cce863e08e822ca81de2448dfa2b389ad338cce2375602f2f08d4980acd4a2f38a2d7b6cee61945df300781bd0e3caae77c42e30b8838d739dca224b9c990e3deda0b883920e382e6739410f045810e0155fd30269fd1809c15a0825e7379c9449808ca723734cdb3748cda375601f3058fa63a9601b0d0838d29dca6229d89510b8c33a0b88389805df5e238601314f855a67c600f30580fe) (ReplayFast.packedGroup 6 0x906c54e60f6417047832507dc1f682f64132ae8dad813c98a81346f72f486f51d0c3de0f58741681cb92681639f0d088761f65d232f98c62174a39d3fbceaa74a9cf62cf8fed2b3dd2211049bb3a18f823a08b2a24481e62b389b98d6c6328d6640f7f9858a40e640b1a29c65901c3de0f687e143ed87608797fd0b6c2da43e62038809a2d8fec5366bb6203697852661d5fef88095f2348958124ec93a033891d7fac3d60f686156beccd27c64a5339d8a511b1c9aa2a58afa3ee46c31b09fee7fa9bc91b0db126d5851e6be46bf1b086c61af4ddf0328ddd3c5c7ee1e0827e3c58a918cec39a7b4606f33b9f197ecc0622e3892e28388e68c18c19498c0668499db672b525f16e8cb1492d24a4988de2497524b8fe9e2a49249af10d9b9d0e7c9127ec43933a389ad05ac85e0e782d681b816a0e450170ae83253eecfba2cb4f8b4058d25291ca4626e4e8f2ca8f7e3e28dfa3a3a3393e5cf962e1640316586ea1645e3b35c9e398ffcd6a7945e1320988ae78483798fecdea49763f73818ed13a2c7563a29edd8fcc6721f863ef3268b858facbb23685e9b06a81b6015438b0e29e9a0e563e71918eee37fa10d8f8c8421425d977658fed8f7cd6a3764ec72cd8b463b183f98f6c5ee2fd9d61866c9fa27f8aea86663d72ee8909407ca0e76b901e34962b33b28e9a3c0a2b10b7c2de2af89158f4cc5e13a63cf33586198f2c43664f63c7876917a37991a98f0e3c25578de655063c337aa3bf3789545517d45e378945984ee13a0fd63bb00c802204c63b701fa309684e3b601e808268463b7670807e6d363b309782898ebccfe19a46cb2ea86ca01e83f58eacb960fd60b71c5a0b58e9c46e0fd63a33af8ed68e7c44200284e50dec1e60b383798e6ccd28e5de923735e8f2a99e8d8e4c0c280942ff09f82fe2a46207079882e0dda0a28815f430c89f420c7638f15ea18d8c2c28a8c288e90a1c25e0a1638b25889c58e1c03601082098e0c3a62305eb72109eb58dfc8122314e47391822d8dec4da13380ca118637721d83423748dd629ea0c20e560b73aa8e668498b4219a5e4b2e4892e041a0b6238416b7928a5e0ca8322030808a05a6373023a36f2ef84297c7df1e0479d7a132626b28089f60ae46f71bda2698dac0b6017821e03f63672e4848e2388f563ab636308a9805827c02208258af82798ad7e1c1727e142e7377a0a60b9839584ac47a84a635f2c287f68cb602b2ad8b1a80a8a318d6c43617961b3355a1b2352635701b834e065635325ca34f05181998d2c0be16d84418d1db0e6cf84826b759bf66f86a26d1609f8d1a09e14e853e647609f8d198f2154a09d8d1c556156854263a58af8d198ae628855e82758af15298ad8d1db1e62d85466d55f5377b9f511e7c8861e792ed406c2764065eb720488b57aac95607889b27ad9ea98d0c9f627f8d558cfcd621dd9d018cecad20df60532929fd63eba0518cdc05e2e28972681c92e23846c36819a0e1b099bd8cccd6a7ca4c7b31e85098cbc27a40662fb45190870b78d7242160530de8376290a2f97c1cf760849f057f5ce868148f8228f89b543dcd362ac90f57e6ca867f54a8f2a68a8d420c23242054ff0b29f9940cc3ca40c495f2578c7d341c6e23418d55296ca5a53f632b30c8da98c9c1e62b24b2709f8af52b1c1de2a58b222448fae2b18f762c963233359f1962bc54e62b631f2efa31b028842d8c5c7b61d448f77f688f610b631328089fe19f625b51481e65234c2f30b84d94d6cab228c40f703d935974ec4f28964a4b3dd8212077837a0dd8a4a74e5ccf73392d21d892e58c3c312135620f0f7a20d8c2ce523d763073d58fd97c1c1de7c18a4a26d630321c8cd92b1ce860848f823eb8ac626b4acb3738dd232a882281483762b28ad62cb8fba26c62ff2be8b2d7a1de862e162fb2b28b2d35fcd7e2158dd9814ce860848f823eba0510d8c7fa0d862f720c83327b762f37879e4d141c34614180558bbc9c237462eb0198ba20fd62e702882b9289c0a628962e32f589098b7cf3e3af62db028841d400cfaa40062d714ea01d218c67221862d311fa1311f4c3de0f687d18b3c7f28ad62cb32885998b1c0d211762c3373a1ea7935d030b3883274062bf02582ad841c3fe13ca1058aecc8286d85361539bc50a6c0c2015411b046829a0c75f372629f35405cb5240562b72c481920d74ff70668ff63224a3b35088f723d8a398acc66e2ce83f97ffc1860d748632189ffd8abc0d20805fff2059ffd7d2df4a3d05dd328b9dd228a62ab13c85911e7c76e1e1879e4b35553334a295360ccd23359551245cd8224562a7159a22d8a8cdfe38b496b31e89698a7ca6a3735ea321c9ea1733c7921de9561112c44a733629b35f887a7e4629735f8dcd8a4ccd6185628f3818eb98a2cb662df8d497d1c09a88a5c7f2d59f451afdc7e1af9b458a1cb622de8d498a0ddee117627f1329dda136627b056a277030820189cc0aa7c4490324088fe74c80922ee84d9))) (q (q (ReplayFast.packedGroup 6 0x3d88b423f88c0d108cd922e7806a12da30632188e1048da664a89a722e788f6248a05668a8c82143812223b9a8248b8d1a1078422028808e2ef99965fe8a7669d86ba12d82fa4a548ef14398722f48d1a109809a2dd412348ba05668a92a269c8b9e23d89223468466320850e90fa43a026a4466a09f7a2ef9a763648c1e3f68f56625999626597fa048812691288ee0ac589701f9dad346cd1a1ba807e66552a323d89228159a2a1438bd602a9d0e10b84661a09a664a897fa85e84ba69d9a5e6928b8a2f8854a3059a6a3f5a4461b48eaa3999a826988cfe73852a3699a05668a80aa14392a26a0a44648b52a38159a2a02a850e2f59d0e11988f62488c824a89a4a12fa43e6979a7690e854a3649a6a3079d7a3f8999638780620be98954a8e05668a80aa1438bd610b8682743846623d892202e92a266580620be8102385994269886d248b5943097a0b54a8e05668a850e2f59d7a48bda6a1529a5d388cf562654d1b1ba86ee6659a823469dad36ccb1a80e4d1b1bb9a8228386d26988df669948f765097fa8159a2a320850e90f9a5e90e854a0269a6a23da38e743841e69d9a721ba892e12c9996699831e0be92a123dc50e8159a2a320a43e90e809a697854a69aa4466a08b9a65097fa11988f675e86ea2ef8bd669d9a7224b89963d88fe23468c1d265c06a24b88e66818a0625b82ba0109de123dc466143a05668a8c8290fa43a0269a5e1529a6a9119a822e699425fe99960188e2269c9d328b8899628188f61a086d26989a660978cfe0be828a3928e5682d8db26928d2612f922d388c062119850e8159a2a320a43e90e809a697854a69aa4466a08b9a283a17e3d98e2269982fa37d9896698892e1b49a762ef9f7985fc50e8159a2a320a43e90e809a697854a69aa4466a08c8675f59438159a2a320850e023a17a69d8b8a90f9a5e90e854a69aa4466a0a17e11984ba6929a662f88d923048fd63aaa34a650a44308c9f3d85fc50e023a4466a0a43e90e9d0e1079a721b486ea6989996699807e283a0eb37d9d7e25b824e9126057150852a6975e7700c81b96a8c96e071589b097a17d625c10204180b60869f3e65058731438bd27dea43e90e4b772dd988261c8532624588f2f88acd622ca0e01d8df63f9587b61e9a2a1549a6961ec52e1499a394c2e0ea3064f8b25c8a0e4c24d57355818606393cd346cd926994b772dd9a7a14b9ac92ddc55e14d9a69175c50e912a45213b987a69f8bca1759d7a01680aa0238f8a146999669c97fa08a8b766a08a0e4928a362ab8ab23298b6a3558d1a1028c52699922f3649a75346d88a0648d1a48b588b34691d1355d25a06491e52ddcbca1bba06632984662dda2523558d863118a069169a753e2e45213b9a7e61e85d602380aa016a44a2f2850e62297e23e2989a1bba06632984662dda2523558d863118a06916988d3e2e45213b9a7e61e85d602397e202a988a143a44a2f29d7a6138d0e3e2a0561198cea33c98966238bde3629fb169fda7e61c851261b5a7f14f851a68a587b3d78546562c51a69a4f5f620851661c45d7143a44a2f28426119a2361a0a45291186d23d7987e626987a33f8f8a74c9f122488a06312988e2e38d921758c1d3e2d89a1b4987a33f83ce2f2850e75e987e329989a6228ba66138a0e2328c666258c561a08cf26238d8e2f78f893d7e44a143a2362f29d7a911842613b851a6a099963f18c6669f8f5e2818a0e9104fc71438bca3294f5f13b851a69986d2698a44a2f2850e75e99966a086820978cfe0f3806e2f2850e3298c563d79d3269c88ca2e98df675f81920a38e4a33c8b522f79a753d7c4662488c4a69d8b8e2f78d921758c1513be452912850e697987614b85266a39a2e2f29d7a666806e3298c666a8a45e6a984ee74c9d0e02a9f122488c4a119a2362819a9a1a086d22e38bde6a19a8a3058cfe36485d73f68fc634944ef143852e6a3852668b8bca75e999a01b8ca69179aa63199aa23158b6a6a58a0e13b924a061818e75f8f5e39485d656286ba6a245d71a086d20a3825e6a144ef6a99a962e9852668b852e6a3850e2f29d7a6668a0e01b814e28d8a622ab8ab213ba2361b49a866a28df675f818e0648d8e47944ef2e98bca75e999a283808e5ff84ee1b4840a6a19a8a3148df66a6892e76b44ef02397fe2e98bca75e999a815881e1199e7617584ee3b28dfe745a13276b9a4e24b84be6a645d7008801e16785d60809945917cb761bba066911a252355846602a808e3618c462819a965ff9a9a916cb9224b88e68c1e30630764572dd8ca5914c50e071644f3f78ec9912c50e90f81c690e64471bb9fd9910df1269c643f90f854e14d9a5d90fda7a1469a9d90ed876624851e61c5f5f2eb88e67d783f190dda4e68b84725ff603b02aa03990cc3be0ed82d61d1413f20a876a04f642f24489b57accd6a7ac57035d7975a1c5970190ac7f218988ad909cd3e4d6642300c81bd0e1c2d60e68385907c62e22b6037061a035) (ReplayFast.packedGroup 6 0x32e47932aa879234654df09481c5362d4de3628d8e70a9b3e14f9909537d4de5398d966d1853e64454e76d9853e64b54df7148d9670c4e0b3278e09341cbd234154db22e88c608f838217da275535c2225f854c70ae801e827545363998aa14498cd4fdc6ee88a4fd30f18be63f453f382a9a094d9c4ca7f084d94d5c46e70a52bf2bc897e77d52a30ba83428a59cda830a3f220752170a88a35484c2a290951cb76da0d92b4e03237e8ad27da48bf20388bd440cd727c950ff21fa23d407c18a611501336599513f8c3d60f484cd3f6cb1206283327bd9cb93dec8223884f6b1d59e113c5c3820834e5f1cf80db0369f51383c3324044c270cc9f3a78083710cbc32e1f84b0b6e69ade1a79b851cccb0a1cc4c1b69684a26894c0b35b8c2636b4bd720f88c12a4d81e604846a6024a2f20388c5270c3a223049b70229ee524cc3a6472485774183f11e2c84a23044132c083327c8903d098c06a681416b32f8c7d03bc26203b8c1a40e9ea205a93f221788c222e83a27898dd68dd83422038a7a33487e20e5a386825416b7a8826253180ee306903a05a9f9e78ca21a20394e65368a464d8426303b8c1a40e816a7e78fe23f69ea22bf8de253282624fd9e32886880e39787e64d994de20c9019098d03a21788c251183a2485878a78c9e262978d7a35d89c230ea37a2f48bd6103841228d9cb20aa82628dd87e11e2d4427d89ec653a40ef38380ed0bfca2e34f82a9045c03e01482ee87d40ef03ba06e36840ef05a92be35a811648482fe03b80f25108c4e54042ff7c68caa045921205a92be7a894c644090fe35a9e423328cd232f9502796950e2a994da24481e226d8f7a3df8c223da8a9224c95163028ab236b41170458b6a2d58c263328cf62788ca5045d10243f8f1604582fe7f345e76e4849a6dd42ff510816a4af94da1e29ea2531862e35a9f1a3749e3221d8caa3348822179411705a92be44090fe045903a31194c22ac951621584da0378f1653687820bf4f1734e8d2e2a2de4e7c64857343910243f83e23c594da7c68cbe796411735a816a7a888863118dae2ac944623088c6215a37a1bb9fda007811611884d51ccca8a27c416b05a9ea24a8910243fa33240b94da5108d6a5319e3278994e61cc903a10d875a18b9b7505adea24a894c644090fe5478c1a40e816a4fc901e4d59e322128dd65398cd220c820e65e87627f194d94d5cc1a4c290394a8cdea378903a38392a2485930b212a3814a8dea23838de23f88dea40e8fda05a93f653281da78c884a3758e5e32a8cd220ca052544437b20c83793b8ccd28894a430db8fae2908b2d3b6c84a7f14e0f37a9fcd291c83244145cf6de99721739bc91cce1627c645e753993f254384360b3901e1798ee23b69e163838f1e0df87322b58a45349c6068584b773498b764d5522f2a78301441cb162009019408c4568588bfe376501f07681e648489da5434fe343f8de24414fdb4408de24424b6f2ed8d462db8c51397d4ea37894e5349c2763494e3b7d288ad388cb0e8cb4d2709e94d5346c3320b18e5d306cdea379951d303cd362e6cd2a7934b7709f82764d748f702d892e03fa00a30741eb17380be73d81ea38e8eb9048d45237a945902ae056048851e02a9a2d23bc98a74744ef3658c1d0c5cbe21229d2502ac316048851e02a9a95108c09a91186ea2dd40ab23d812214d851e1438bd602a9d7a10ba4461b498766a29aa66669a862e68cfe02a850e2f5842e1a09d0e119898a7479d327c4a0ce13b9a9a2488a065ff821a3648d260be810638790210c5c122147a05668b8316048851e6a6842223d812214d851e320a43a1438bbe75e806a2e7809a7dea4461a086d26a2999a6a99a860be8a0e0978c868c244230c5812214784225ff850e85e9a99108e056048851e68b431723d88da0488536147a0561438422248892e23b9a2e0289fde1ba98765ff824e07181ba2638032010812e0ae83167974b7707181ba26380420ae82aa29dcab679748ef048851e6668122147a05668b842224b88f62e7812214d851e32088ee61c9aa661d97fe6a29d660938d9211984ba9129a4e25b8be275f8f623f88c1123bc8f6048851e1bb9aa6048851e6a288f61b488ed265cdf66a888e923bca0e01f842224b8b9e04885361478c8261d97fe83a9a85108c8f60488536147a056143842268b98760269d6691186821ba9aa66669a8a36488ed108c8f6048a056108805a01a84662e78536147850e68b97fe91184ba29d9aa66939a8a3648be24c29cf5108c8f60488536147a05614389962f89a2e61d9a4e02684ba9119a8a5ff84226a9499711988f62e7812214d851e815850e2659a2e61d8a7602697fe9119a8a6a98d927ec8c1a6668fda1ba8e21265c4662dd8b9e0489cf62658fda3f88f5638788e225b8466048851e8159a2e69384ee12e821a85197fd265c4662654b772e7a0ed29dc50e68b9876651808e91049972e78c1523dc12214785326a348ef01f8b9e625901e)) (q (ReplayFast.packedGroup 6 0x14788cd416c6a2626505708ea04d414c23289e504f2e9989525ac58281c417705d896931ec17631e504b2c690f52c1c9da014462b18d862a40e444f7fa844d284cb0628450333179031407c1b28b24fb71ba80a20aa4e132da8461356cb025454ca30cca0351fcc7f27ff4bf30b38c252f5c0867cf4b7362b8afb16680ed2b5c086058824e06e4ac72269d8d2a4c2fa0404a4b2eba0160fc49b3182a0e525ecba272b48cf16a8156859486b90d88ce21a9a25233c47e11e8a9121bc53e03b486b1249a51218db4215398a9179c5e6218a34611e848a6c645e721a85e612484a26df486b6b79ada12b9ae5218c46a11d9355214c7226ca482f31b81cd0e4d9b661499c615380ed0e2d86261a869261743872e8a0d90b0ca6e2bc42bf6b69b221789959085c69a54040f36959a8e16e9acd014c0f2361805287682150a9c1e620b8375085c0f20e280538898caa2129e322dc838601482be0cc836a45c804a00f82c24549ea2085846244a81e620c903e6598e8610d8f8243aa42e0a9438703c8d860e49e262978eda0e143932149e320e48de241a439337883927ae48533789845112c3fe73b43931de91510afc2c242642a772f918907dc2ce25581e62448aa20e440530b0909a112906a07d80f2361802e2de80522d888624688d460ab8d1609e82a63e68e12379917a7bf915221482be44e48630b0844a03c81f6361838a21188620e18a5e374486307d80f20b0918e0e2444b07da1e60b080f20e2cde645e4387233802e01482aa8a18a350bfe43280642eb21d83427af8a7a0e242c337880f107dc0f237890cd042c3320dd40f30bf80f207d810a21c886a44a9e2a45e909a4548d6a43387f673282123d09ea643aa33241a811604f8ab2468410b79881f503cc1f68ff81f603c810a7c689e645c8caa0b090c21b190bd0b0c9e60b091862a591728c88d6a44942c345c9e2a32a86c62be895627982c245983328818cd644842c337a908d042c1f645c810a0bf82c27c68caa45c9e2a35a8dd2208a0520ba42c38c882c10bfe3fe07d40f307d80f2278810b78a8dea41140f307d89e203c91960429e2a0ed410b8c8803e278804a465820645c802e0148b720b0a1ae118993e8758a7a0e1810a42b84367ca90a5042d1720e182c2112802e014804a00f9e2a452919a042882e0bf444b7df9fd632a8dcd0e1c2c242a911678a911e466907620a82ff0cca0a27d342c3077981d03cc1f603ca3fe45c82fe4189f8a3eb821200b80520ab904e278804a00f820641483ae0778a4a0cc99362089f6a0a082c20b3905678e905903cc1f68ff89e245c919a0bf89de2a78b2e3eb821200b80520ab83ae00f812e03c82c67da8ac60cc909103cd0be41c90c603c827a5fc42eb37a90b907dc2ea27891aa07d9f9637a918107dd1aa42782ea07da33a434833245c82ea46481f644ba33a4348afa0e1895688191820e98bd644b915e40f9e56112438707481e60e190d107dd17246489560ba906e46a909e7358fae0848f7626c81f644b8362434844a0748876806444b76698710d8c2c60cc9fa107dd1924279cd63ec8f6e39b8fae0848afa25581f643483320d89142112915e732886e460444b427919200b8b621128862109910a81f81928ad897a155986d0d8c3322be82760d683621fa910a7ad918126cd06e45c82ea46a909e60483a2434886f7358fae08482c60cc836e0799f9644b42eb412901e41b91aa45c8afe7b58fb63988d5a434886e07482ea4579f6243c81e244ba0be42783be48b914220389b205f81862fc49b3407886e0748d5a434917241281e244ba0be0ef906e46a8afe7b58fb639882ea457909e48b91422039f6243c8fb23db802e01289b24648ad606e8ca28414ad72b58bf374e91092b5d04a00b803e20198ea0898bf25f949b3412802e012896e255897a06fa21e3209512442486f35690d24079172012803e642820a41b91aa26c886e37549b332a85fe4279cd63eb8fb23dd8e6e26c8ad640291428e7880e876590b35690d20ba915e46a909e407906e7358fb6398922e8769142463c8467f14d5b412901e41b91aa45c81de0b1909e0cc8d5a735501f45c804a00f990a08190d2412909e40783b646a8a4232aa225407d1aa4278b02412901e64b8ac6277918d64bd04a4278a4232a82ce8a5915d290cb020cc81de7f59f06290501f427904a00b804a4079191642c2d60d0804a00f88760e59ea208258cf19f87e1407c1be4075873279918d611cd16468581f07890a9604e1da46a580b3eb97ff3dda42d5fec60a08251278c99125270c85e2704f873e199ba1a4869e66f57e32a58411545df227d555031ac9aa9466cafe2c59099407c1de40751970b5a1d50bfc8ce00b80522ac8b1a0bf9e5d45cd1964668dea45c521734f9215466de2a5409199544c81a895550f0619881485cab6485550337891953e1d9ba3e1868e1a69b4553ac4c68dc54e731ba0dd391cd163834cbb62a98ce14a990d32dce462cb4aab32d8b3e) (ReplayFast.packedGroup 6 0x43a86a51ecc9f6130946609e93391ebc66a58b832a5a2807a10e81025bf89fe27d973212487b2130894a85a94665d1870e2eb8a0e0fd97563a78bb63c987ae35447b30ca9732124968a01e843a5d2a3aa3a78f265cc86e75d286cb36588aa1ec42730ca968a01e9732124843a5d2a3aa3a481025bf866a58b80ca0f583e20f089fa27d8a0243594661b990ea5d38542510859287c80860a691fe0158132598933a05089d209c86ca51846e75d28a6a295975636a8d9251b46cb0758df119ac32a5a2843a04096fe0f589fe27e89f629b8a56037849e0be83264a592da19a97561b28a0e3a8974638786e62fd8bba5cc88ee2e18a92593822a14f81064ac892232589012a4d7320f8974e15085924ac48ef02788ed1b9d75629a8a565d28daa36492e119ac43a295832a29b80de0c9968a0be849e4a5807a04096fe0f890ea5d3a2ea3a88e1e1b9964e2a4966202d866a03e4a9303783d62ba908e31f89fe27e89f61368c2e43046e743a974e0f8817e15686a716480ed0cac9f62808a260ae80a61a990ea0ca97551a9d74610e964e0f88aea2b7974e268855a25c8592534432b10e89f60ac82f229b8a5628082ba022832a58b849e02997462eb8a2659380720fd8e9e3c986e63a88e1e38c86a620746e72218d8e1ec46a741b966227d850e5cc822a03e8106002819a2378c1510ec6821ac86b61a2968a5d5973610e974a1288a265938a0240986e65d186a658b4a27025a2691a9d0ea5d3843a5d2892e15690a910ecbb68d041032cc81021a9868a5cf87b65cd410311b89f63398ea238781022eb8ba22ea8b965d1974e5d5974a243894a593962e01c80ba2a480fe03e89220be8a265a2410311b8102593843a1c597360f78b420a6962e08e815a2cc87b65cf84320f88a6e2959732132889e14e94425ae858e0e0899206f8096882968a0c988420be929d2d0c46e33996622cc843a1c597361ed973e3a58eea5cc889e14e85b6191466b089973110ec1025938ce63a48e663aa8b3211b918619a962e02ea12610e8be65d48b4245796612d0c23a4629e9519ad1865cc919210f843a2d0800e02f866a59897360f78299464c5b65989052462c3825ae5187167843e10e8be602f97521839661457c5b65cc41033398e9e3c98e923998b3211b810246191925d5915e1c388a236387a9457d6ba0408b323398e9239991861f983e24648a0227f918a5cd867e1c2808a27d915d464cb323398e9239981023a79186154918a5cd8f321b9968a0d388a220246e727d8a0202286e60ae518b1f98aee19687dd461d73e46196b91ebcd861eb5187284968a1ed97361c58f4d449c9f628382564924a1327d8a02022915d040cce604097460208ea23878e92399846e10c89f658b80ba2a4912603e968a0bc8a120ac86f21b597567629735284c17e0f8973e154858a861419727d8196068814605489722849662305c24649241033a88e1e040964e3058ea63e9846e27d918658b894a250974a7cb8be27799755461c07211b89f628080ba2a4912603e968a0bc82ad305c092029962e5a280ba4498a9308a9731040cea63e98ea2387846e27d809e305974a252a3d658b892201980ba0408a920bc91734549689305c9f60278be23058c122488d927cb9755339cce611b89f64624b3311b843227d8a6a29b875245c8b323ab8e96461918b2eb8ba25d1974e243964e838853e5cc51872cc8eae3a58a6a29b84321d49172339e3a6016806601e962e5a291665ae4b3329a8a6e10c875245c97421c7846e27d8ce63998e924619ee2111974a2cca3a602080665d1894a58b518711b89f600080ba8e9a3aa58b8bae5d2894a5d145db02f85da10e51731a0868a8c49735339d7421c7846e339918a10f4ce745c973e5d0871e11b8b42339973619a800e4644ce72f8974a5d09dc65d4871e29a8a6e10c875211b89fe28083de19f86d61b6968a5d58ce61b2974e3a88f62461919310e918b16c9731461c9f602f80ba598962e252829a5d1964e25c9d7d45ccaee1f987d90a6c08627e8a020568299459c9f6280915f0c482ad454c9f6280a2bd452d69e0be9641450d69a0be963d44ed62a0be968544bd68e0be963144ac5f63c5512711c80661ac82fa85da3a532ce2de32c5123145991d14cd12244998c614c98e9449c55e14d9bc9448d8f26f3852e710511f8aea1b61469be5445e2ba70b510b442853e153851a6c0510b44298b614498d9442c51e150989d43dc53e15396f143cc6b690250eb2f0a34142fc03e01282011afc6be1ed8f85293cdea50f46bf1af90be29399c21ad9a19434d5de37895d9431c0360108201430cbb635450bf1af8a4e1a986ae67250bb37f8ff142bc3f225e9c9942ac97229244e731885d284c9d4613950a751490a66c3851a6bd50a714f85266f1509f69fa201224da3e68b889268d50930d087d5423c15a08e89be03497f941dc06a8d9507301a9e49292c082292506f017a13d41ac0827d75063077a05140cc53640c48cf)))) (q (q (q (ReplayFast.packedGroup 6 0xbe80625d2859219a964e026857a0f0810291192d61ae975519ac0125b689f619aa2722779d2d19ad73258b822a16480625d280125b682b6190968a0be8a5629b832612a8a665d1895241c892e25c92d65d386ba43a9755164c0625d2962e00496da0ad86425a282fa2958a6e0c9973212a89f629a86ee5d58daa36493124ab8a0e0ff97464b0a27274b83c25938986153974d018d62e00496da0ad86425a282fa2958a6e0c9973212a89f6018964e16484be4aa866a1bb975628397461b2c93e74b466b59382b600496da2ba8ade3ef9d5215f9746268974e25c92a5190c9f628080a21ba82b9164d6fe02e805e5cc822a12a82b60be80fa385859218e97361a3994118ec9fe2808a6a29ba31619f45935cc84aa0ad80125b686821b499425cd406300496da2ef962e5cc84aa0ad8a6a29b8a56026857a8e3842e75e84be1a086d25a283265bf874e5cd80620be994202e87163858f224ad80fa18e87a5161c96e89c42b700496da0ad843a1b8975636f973d13bc80603b443b2bb87dd0fbc23e89342b700496da27d8a028b9973e28089fe2bb87de19f870e1f6883e1cd96fe0ad964e5cc973a227968a1aa834e4e342b75cc973a227847a00496da0f49fd25d3854a0ad94ea0a6974a5988be216da1090adc0125b6809a5cc973a22789f6280962e0fb82b65a282fa1aa92d10fbc9f62808a6e29590150f0c9f62998a56254898a89c42f72f8a34909cc24e164426f16ea2d1052cbea0f0410327d826d029ca0e25c9505024c92e41d40135ce83e204096fe0f5843a004973e5cc889e14e84920248bf60298e9e3a58f263ba8272190859e0bd9662171975205283c327f89fa2ec9f6d0bdcbf65cf973222789f67769d621c384c21e9962e0bc82fa5a296ba454858a51142735cc82f659880d25cf889e09c859e19142f70868222089964e58b808684842732fd845a11884c21c3962e1e9822a0bc82fa45c964d029d73212480125cf853a10e83ea0fb80a62e8974d024d732004973e14e83e2024814b16380ed024c0925ae40a727d808201c9746243964d024c0a658b9732124843a004973e14e974a2e583ee3a98fa63fe814a2508091052c0a658b9732004973e14e974a0f8974605281d716280ed052c1025bf80ca5cc849210e80125cf853a2e583ee3a78f26021824a459968a052892204b82f21b2414b5cc849210e80125cf853a2e583ee3a88f6204096fe0f589fe27ea2d641397525d58bfa7dc40a75d2973212480125cf853a0f889f603784da51081d6162892e243974501ec92e57440135ae973200480a6092807a143854207189925d3407b284968a01e824a04096fe02180ca124843a0fa8ea63e9814a09ca11e5d2427312484ed052ca125a2807a10e84920fa8e9e3c981025bf80ca021824a248813204b84c20bc86e5029c0125cc83e227d962e05280a65d284da075826f248892e7cd9745075c06610e84920fa8ea238781025bfa01e065975226c9661052c542052974d065c0b608980fd029c1d6029968a1bc97560528dba5d340a758b81025bf8bf607583d629b8a5609a82fa0c980a60899662423814a5d3a19a2ed8dba5d5414b161899253740a709491b620683bd004d73212481d610e81025bf89f6593807214f83ea3a48ea23a58e6638c8e1e3ba826e09c962e08a83c224880125d18bba8f588fe029896e5a2819a0be800a03e401301c843a0fa8ea23878f6238c8e9e3948e9239981d600482fa03e800a003819a2378289004c7e658789ee5a281961bc86d65d597360048fe633c974d004c92624a8a0a237819a002801205280fa8eb835a0bd871a29443c308aa36a04180fe59882fa003968a1bc86d65d597368eb870e1da9dda167864109ccbf65cc964e14f83d60f889fe27e84c25108e0a164426f593807210e9732124853e0fa8e9e3c9974a09b86c9024c09227d9f2e756890a5d5896e2f18d925d3a0ba304426f5d2973212481d60f889f62808a6629a8a560bc826e58b84da0be968a1bc82ae5d58daa0298d925d1895224b94a109bc2f259381025bf83d62bb8aea27e8a02032826e09c9746024805605e823e2509ee909ccb96593807210e849214f83ea3a88f6207589f623a8256492818a205935d09bca125a282f22e5807210e849214f83ea3a98fa63a88e323a48e6607581025bf827a09b9da6598823e09c80925d18a0e5d586da5cd83c25d48bde304877a19843c329a8a6e0d9860a1d2832b0e0a20909cc07210e849214f83ea3a88e32769966204096fe03283d627e8a020159eea0508922067a01e5d4894233a974625c974d075c43a04096fe27d8a6a295832a5a2866a58b87ae5cc84921ec974a075975636a8d92567827a4e641d70ca968a01e87ae5ae9732124843a0f881025bf866a58b87b25d2a3aa3a88f623a48b9609c82f203283d60f089fa27d8a0243a974e1508902021829a09280567c096622dd814224881aa0758bce2399745075c27a09b91d22749392075907e37c4903) (ReplayFast.packedGroup 6 0x1c84920fa40a73c08e9a146814e0f2868201b825e4168f4e19b870e1c587122ce8b4e0fe801a02c80a6119a16e03ad7125cb86ee5b540a776480a659696d65ba8602776401714685ae05382b674a8ee622a80e63b28f023a68c620f2868200596a65ec97d201b825e1bb866e5bb8b3a1249cad039c4ae191401733f905a19b96a600584ae2f78b8e3649d85029c0a612f83fe1029712911972d029d44285b84165c493f65cb407f2ef8aee01f806202984be0ff80e675ea0f1039d75e27d8a6a29b8a560c980e65a3912e1b48a0e5c0874e4ba40a7018807e004814e2ef83ca029850e10980a22958a6e0c98ba601d88ca1a089f658c975e039968e0be86d228392aa5d6825e37da3b24138e4a03a8df1029c06201f80122ef80a604084260288a5629b832627d975e5a3912e74241030f4814a2e988ca05383ca27f89fa15f976a31880e61b7975a33f810213a40e75d7976227d8a6e29583265a3912e283834e49f40a701f806205f8ade2368aea26889f629b8a5602983265a3975e5d9912e3e240a701f8062029817e90040a72ef8a6e29584260288326029968e05f8ade2368aea26889f628392ba54182fa25c979d029c17e2b788da2ba89a227d96460299621018c07e236817e2ef80122ba89f62b7851a03989a20f083ee5918972018842654180a22839621018d64625c817e2b788da2ba89a201d8012053859690086d2206962201896350fbc17e004851a2e989f629b8a5608a83ee165a4021b4881a0c9843a12a843e5aa8a0e0be92a910fc51a01d814e25c8c5e3fd443b05f8ade2368aea2688076053979e5a5976e25c806328380610fbc17e2b788da2ba89a227d842651080a212a9696029979d0f0c0120ff818f14680ed039c012146807e2e988ca05383d227d8a6e295814a039846612f83fe06383c209a8a0e0c992ba0be913a59296261688be60ad94463b2876a37f843d0f0c4be1198012146814e0f086ea5ab962213996850f0c4be1198012146814e0fb8c620ad8ed60f0962258a86de3f48cfe58d43c3146814e08a83c10fbcaee83c96ad0f0c4e6164889e5c4418f58e97a21399709039c3d20528012146807e2e988ca0538bbe0f289fe27e80e60f096965e880a21b78c620ad8426063976d0f0c07e004851a0f4814a03983c205383ee13d822a10e86de5a696ae227859110ec07e0f4814a00480e614683c210e459316ba0fd13dcaee83c96210fbc3d22ef89fe27e84aa11e962258a80a22fd8e0a10943c31ba857e5a5962212a9441039c51a3438076232814e27d8a6e295826a28383260f086d215f92ba51080e612a87965119625039c3ca58e976e5e880e6097a3f60ad43c32958a6e09a8326146814e1a089f61c083c20d385a64d2927e0fb963a5e8822a0ad9d368d543ef27d84aa452847a1dc962a1cd93a50f0ca5629b832627d978e58f914212a92a90a4ca0e01d801205389f60d383c23d9904e24883ee8d58e2e3898e4e74a82920ad82f253e96d10fbd34a086863204c84f64df43c30538e363958ed676982920ad96d259e82f20fb407f33c807d0adc5ae845418f33f81033b28fce2f68e0901fc07e85e817e165407f131a17a236817e2ba89f62b786ea1b4857e20689a2040807e5db97825a497065d68972283847a529407f29a8a6e040874e05f8ade2368aea26884c601f8a0e5a5968e5aa89725a1847a1c59475040c4c62ef83d229a8a6e2fda15685aa19a181874901fc17e2b788da2ba89a285e850e1318076004814e27d807e52995d6018968e5aa862e3ff407f13189f629a8a6e25c97665e7807e1d3972611e871651e407f1318bbe0f489fe27e8bf68558b86331a199018cba627d94a675f95d63d48df674a975e5e7862e859401327d80125b682b6018807e85e94ea252857a15f86ee1ba86d25d1964e5d397565ce968a5cd8ba6622407f00496da0ad80620f0975606381025d1807e16486ea5a291265ae407f00496da0ad83c25d5974a5ce8d925cc84ae2958a6a36a807e59381025d18aea2b78bca5d389a2153897252b8406542459300496da0ad80620f097565d2973a3648a5629a8daa01f964e04097460238aea2b7842e10a857e12e974e268863a25c97361a4958d0f0c9fe27d8a6a2958bd21bb8591063c0125b689fe27d8a6a295818e0f097562f4859336b8d510f0c1025d180625ae8a125a28a0e343818e5d289f629a8a565ce8daa164418f01882b65cc807e59396ba284968a040974601d974a2e480125b689f629a8a561bb86d25d5973a36a973628384ae3648df652e9d7e0ff818e546407f5d281025d18b9200496da018808e0ad857a911975619086ea1b483c25ce968a5cd821a283807e265464300496da018808e0ad857a911975604097465d289f629a8a56289968a5ce8daa28385931ae8d9256743c300496da018808e0ad857a9119756040974627d86ea5a28a0e0939249040c0125b6806227d894274b40635ce962e0ad80125b68a6e29586425a28326)) (q (ReplayFast.packedGroup 6 0x27f89fa29a8a6e1b68bc25b7874e33787165134073003801231d83da1be870a19c8fca00580e614f85465b9401727f89fa7e0400f05f801600384de01c818d005c01601f800d039c4ce179944101fc6d201f40a7205903901fc51a137807d01cccea165406301c806e5a040170059692003806214684de05f8cea10f4063137814e146806201fc17e33a86a5018c9f629a8a561bb976e5e280625de807e2838daa5df84ae36494ba0ff9519018c06e27da27274b896e24880620668e2e3f78e1a029963612a82fa04140a724889f6252977e12b8ef9018c22a2509635003c016146814e1a089f629b80a607580621f986d21bb97865a497065db978a16b8c620ad806e2f9847a3b284e67658dfe3939636599a12a840977600396c222c823e0e083aa0bc828a283977a74b894a737817a51040630298016146814e01897865dc970616b82b674a8ee65db889e11e8645018c1d6029851a05384de1a089f61b8818e0ff84160fe80625a597a25c297a601b834e0ad8eca3b48dfe38c826e067963a25b829289c9795018c0a607583fa1a0889e01896ae5ca85a2403406302981d60fe889e1b8851a05384de27d85ae0ad8ed274a8e323b980e610296865cb972201b834e01883c2067440b14680a607583fa22785ae05382b674a8ee60398eca37f818e10583fe137868211e826e164a10208680b240396a684684f50fec6e2146814e13789f65c497c25f1978e11e857e13997b258f806225297ad075c0a6005851a137817e1a0840a0fe81d5102c51a05397865c196de0ad846a86243fb146814e1a083fa5bd96e25b585ae0ad8be63b28dfe84a87b65ba43fb14680720fe8e92040840a0fa43fb146814e74a82b65ca85a213840a7005851a053868216180a65a696925ab96961b482b61819681029c01616180a6146814e1a083fa16986421b697de5e9863a5be4643146814e5f0978e5b9863b0ad860776f8101169c6e21b497c50fec01616180a60f584de27f89fa27d83fa16986d25ec8bf612f8bbe018a19a2e197ae89c8c9674345a7343870a146881603b43fb01b80a6146814e1a0857e1b483fa5e896f612b81023a48ea674a8fa67798b3e13a43fb2e382b63b28e9a3f783fa16996e115fcb8e5f0978e0ada44e16940a7146814e13786825e197720ad8eca3a68fde5db81025b786ee5e2857e5df8bde2e380a515fc6ee5e283d62fd84be2ef8062866977a15f9d0d169cbde0294587005858622796965db889e5e8834e01b888a22787e6146814e137817e1a089f616b82b63b28ed23a68e328d59da6067822a18f896e83885a61b8a27258e97a65e584ba0238291169d6ea162965a1809351161c51a05385862fd85a65ab96a616b82b674a8ee60399695169c34e01b87e6146814e13786822bb880a4038f2e3ca8f361f7867216785ae16a8e9a74a8e3259e84ea8d5a15e2cd822a0fe964a12e96f5161caee1f984de1a085861f78672403859e16b85aa11880d259e45871f9851a05396ae16b82b674a8ee6005969214684de2bb87da19c8586210846211580d21199d925954587005969219c84de2bb87da146817e40ea40e0ff8456117969618080ca595962212a9d91005c4de2bb865a00587e61f7443f16580ed102c46a5c243ef27f89fa7dc43cb3208c6610f43c3161971d05ec41a32a83d21378a6629a8c0605e857e866417b053851a0ad9d2a3b985ae5ec88aa039401b12096ed005c51a0538016006817a5b896965e3970a1bb85a25e9905a75d84e105ec016146814e1a0807205e825e5a5401b005851a053868200696965b8806e097817b3b1a2b213a401b00596960f88016196851a053806e097801a3c18ece0ad85a65e8401b097806e196851a05384de0f2817e1a0905a19b8f4e2d38b4613a8eca00680b205e83c20ff840a5e3a4465e943c3137870e02c8aee11486021f8417b0f58aee2ba89fa280817a015841603b4017196851a05384de0f2817e1a08aee2ba89fa28080160f08e9204083ee01b825e169905a19b8f4e2d38b461c387161c484ea3b2801a02c80ea0f58bfa0d98462117817a181805610296e9169c3ca3c28f063b3a3d213a84e23158b4a16785a238180b210f97125b5972615f80ed10fc9fe27e83d62fe845a2e1840e1c18bc25bc43ef1a0851a05380160f08e9204089fe27e969a5a083d21bb83ee3c18ece8f484ea13896aa31585a22f2968610ecbfa2e143ef5ac8cfe1a0851a05383c23a481025a08ee629a8a56762866684b96861c3969e0d98d26181965611984be0ff85aa7648daa1db94c90f0dd2a39984ea1389fa62d185a2199866e1c3825e59583665a14017005851a05386825ab97c209783c25bd81023a49d2a39984ea2d1866d0f0c51a05389fe27e83d21bb97de4168f0e3c18fa63b3a3d213a84e25f58c562cd8b3e1688bca2e1972a2fd97ce029c4ae3648c11005c51a05384de1a089f616b82b63b29d2a3a68ee622a8016029969a04096821bb96b201886ca5a84103) (ReplayFast.packedGroup 5 0xf68c7605180161a096965e6806e5e4807e5e385621ef86ee83080e65db97a659a970a097872212082f63bfa3ad01fc01601b97925a5800e00489f61f985460d3888a01fa0c240e966a22d822224c944501fc3da31d81465e689fe27e83fe1068b862fe970a12085b2337933501bc00e00483da31d8146005979a5a589fe27e8a0217e87ba5e385460d3806e0ff841a1058b862fe970a120933616d966a05b8056030963a08a91c609196c501bc7ba17e8c760f689fe27ea0c24d4966a1f285b61c0970a2f48439005c00e0048c760f68a6a29b80160f8807e1438546153a0c205180ea17e850a1ee87ca00c81425a697ba59b97b25dc83ca01b84ae0f3825e5c4874e16d80be0bd8716444a28d03ac0162bb80ea1bb86e21f5414727f89fa2fa8bbe2e140eb29a8a6e0038012005807e143854615380ea10c875211e8a5622a8da605197c65ea88ba363871e56d414783087be33a8a6a2958da629b84321d483c65f296765aa97da5e0871e176814602f806e363825e456a28d03ae0c20f883da27f89fa29a8a6e295817a1ef80e61d280ea5c1971a5c98da636387122f2965e16f8cde54c417b1c0971219c8fc901fc016003801201f810315880ed039ca6a29b80e501fc016003801231d83da27f89fa01f8bfa2e1840e2f49e8a81a407f005800e0048c760f689fe27e807e2e1840e1068bbe040944101fc01600380120f6868227e8a022fa810201f97125a1819e227834e01b8f363cc8e323bc9da6597816e830841601580c2195822a58a407f2fa8bda00580ee040800e00483da1a089fa280856a0ff841613f84f201580b201f80c205e818e5a696a65aa96222278b8a08a805e1958eee3f78dfe3868c12111877a03e418f2958a6e0c9834e58f91425b2822a09191b105eca5629b832629a933649b85b245287ca1d3933e1c596920be963501fc1d60a2818e0d38f2e3cd933637f8e3216c844601f870e1f281790a2d66e04197b1075d65604196a505ed33e4cd871616d9665040c47a12b972101fd7aa5a79daa59c4017003801231d83da05f807e143817a1c2859a00583ee2f68bfa13385e61be800e004868219c87ca07581025b996825b596ea0d3871e4cf41d73a48e9e3aa8f3206781d65ea818e5a741d716ca129067d7125a1818f227834e202417b205807d041c22281e407f003801231d83da29a8a6e83080721ef870601f80e73f287ba1d2407f00580e613385e614f90f601f965a16d96d501fd6d6))) (q (q (ReplayFast.packedGroup 3 0x5e380720d388a601b800e00483da830817e205859a0528016018850e039807e006868220280ea3cb401b11a801901fc68201f96d60fa8e9e3cc88a620240e72fe83ee1c2407f11989b2063407301f87e60d380e605e806e003801205f819e1668071067c3da052870a0fb8bfa063d6d6126972105ec54601b8062005868259a9da638b80eb3a6a0e25b840e7005806e018854600380120f680ea11a86820fa8e963ba80e659a40eb151817e5969da638b8dfe03a96ee051c4820bd40eb1f9814a2be40e708885b6192407f01f8016205978d01fc06e005886e5b8406f0038012) (ReplayFast.packedGroup 1 0x20989ad01cc38209183b501bc5c6192406322a9341003c00e8a7401b3169dd5005c7be1d2400f00380165a5400f005800e00480728308816)) (ReplayFast.packedGroup 0 0xe716386c203b407f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14524141822477),(4,55399466),(5,8668437649643158),(6,6561154026616150029),(20,105667),(24,6766951976423452),(27,5480285985354817551),(28,25819955855),(30,2291005908501770043401),(31,1755833239002790256169),(36,3699591022661129),(41,13219554164780),(42,22859012653),(53,7614279934628007),(54,4439156316495236758),(57,16243074091068),(59,88108),(60,8386822140885039),(61,3419216096809497),(64,25412061740),(65,3697732239498765),(66,19662099986958),(67,3500750621911618697),(68,8177644760814215),(69,8670225161075864),(70,12460950106757),(72,13217537481768),(78,13766483845257),(79,2995145783654937),(81,20217631886863),(89,29583022731),(90,31737091242),(92,8424211453392015),(93,27702433451),(101,4758337853920645636),(113,27425579149),(115,16868142848172),(122,941559976954068737546),(125,572496128179279692062239),(131,14179607584911),(132,211743),(133,12253555608085),(152,22279223282185),(155,20218437193225),(156,8315423142519433),(161,4973807084423358980),(165,3843905110712587398),(166,14521590422153),(169,10068167992557082),(172,28501422229),(173,10492577332614666),(175,4293278740089167396),(176,29580932247),(182,8670227166728839),(183,15902437633689),(184,3501489495608205956),(185,6697561039388314),(186,25815760536),(191,13219682656398),(192,9857678894709273),(193,9859949053882897),(194,16309915047562),(197,2165429059816541711),(199,21515020424),(202,6732193904795269),(203,8283473961378970),(207,13078217174155),(209,13353362459780),(212,19524392069132),(213,9999031630833676),(216,10068165572442649),(217,32125832847),(219,19657937923086),(220,19662099985430),(221,19662099985422),(222,19664387989023),(223,10066995192540174),(225,10281332988987913),(226,4401786243832358924),(227,28642218644),(228,4257461050132154388),(231,1015996634262360830998),(252,20075359784997),(253,10280715587439108),(260,3418938800881181),(263,12392635386500),(264,3537483796118315149),(265,15691170269828),(266,15692244011652),(267,15692245060228),(272,10351220965264902),(274,2291601092023177007764),(275,1125715986284631447641220),(276,12530342776454),(277,15829952975015),(278,15828877659782),(279,15829951401606),(280,15829952974470),(291,20217631100425),(313,2001149307240846345),(314,20492642702858),(315,45120029),(321,1792763537576270826628),(322,16103756617354),(332,8316453928329261),(349,31855302285),(371,3392699689545523247),(373,14041632284717),(377,31182112809),(394,13217237851665),(403,10524531889821712),(408,21035421296146),(415,16654588274322),(421,6626901549670421),(425,16240656586796),(431,16793230977077),(433,7572182309449),(445,32927468181),(458,10911423485731878),(459,4402208448917826077),(460,23380213666324),(463,85655),(464,49901219),(465,25543126158),(482,98976),(484,8322178365977),(487,8738255421866553),(488,6767926818665001),(500,49903779),(508,5119330611738457105),(523,16868134967467),(532,3212337508568026660),(533,25091881586725),(536,4257177913516120612),(538,11429486858281),(548,13078754263588),(559,25953921696),(563,20493046666767),(568,11406618723912196),(570,11406619798702596),(571,61180557),(573,1108698586738673324548),(577,15695473642116),(581,8142461598002838),(582,16310719302276),(583,15833181032070),(590,30924181129),(599,16386972555946),(601,16383070510219),(602,31853726349),(606,10281332988987908),(608,16314755527821),(618,22967089928777),(620,32122162831),(621,7049264363806857),(622,1356409523169436475604502),(624,50675345),(636,11970670340647444),(645,8706995717757093),(646,11970670339852308),(649,28367202957),(650,16797136956052),(651,50686624),(652,16796599294612),(653,16796599290004),(654,8072368135432852),(656,3876957330356753),(657,1938788913527321),(658,2678969353654309),(659,17063668122142),(662,65392839),(669,16797136160921),(674,17143690265762),(675,28506649177),(682,49152826414),(689,10703685445507112),(690,8662033154981390),(691,1108699751950153960966),(692,1018473647945519507741355025),(693,23130348169),(694,7786519121491432474),(701,15594727956),(705,99985),(706,4401787484004968998),(712,47270115401),(713,7984500730393),(715,47270115416),(724,7011619336587609122),(731,8742591878238376),(732,31724750988),(742,4494221854635295906),(757,11839114910345),(763,16042699105430),(764,1749582217047980564),(770,65392344),(771,8777777055892642),(774,4185192351450550822),(775,24755145314344),(776,213845),(777,1749582213826227220),(783,33484294825),(787,33484804777),(796,14782874519350286),(798,27291900075),(808,9998689913027089),(812,10387031881980974),(813,1750639671412792332),(814,4257390680292219404),(822,15694128832162),(824,54361263),(833,32939009701),(834,33081648818),(838,3100080156195353),(841,16449638322343),(851,33350330548),(853,8739762410117645),(854,3418939736209942),(863,62489271),(864,32103242798),(866,8600951756747309),(871,17144231342281),(872,65399016),(876,16796194523781),(887,13081173905033),(892,7009925527627107332),(894,7588219999861902358),(895,203559),(896,16317171194027),(899,4087236379032089),(900,16173550358150),(902,203529),(903,207625),(904,2994940296313369),(906,201485),(910,600638190020214928398),(912,1750181518664540686),(913,4263158239476249),(915,203541),(916,204565),(919,8670227180654759),(920,215833),(921,199475),(923,213789),(925,221981),(926,181023),(930,600638189952170999322),(931,3091958432413905595406),(933,201509),(934,203557),(938,199463),(940,20287171644462),(944,10524531889821736),(950,98997),(951,217903),(952,106177),(964,213813),(965,7261129466519695),(966,211767),(967,215863),(974,204607),(975,208751),(978,373667590336722055216666),(981,201541),(982,11442425605167148),(983,3392699276957342220),(986,729819441663666314783),(987,213837),(988,19657938711054),(989,211791),(990,6726064285694489),(992,217935),(993,16791486146613),(995,11839786261130),(996,215893),(997,1144938179460811417273498),(999,7083676930625537058),(1000,199535),(1001,208745),(1002,201581),(1005,13010166950546),(1006,44988414040),(1008,6624298947344396),(1009,16317976496685),(1010,16448427742887),(1014,1389399799974607377),(1015,203625),(1016,60904099),(1017,22279762250253),(1019,13689750181400079),(1022,208749),(1024,188269),(1025,12814753951930405),(1026,19523452548121),(1028,8173788531552782),(1030,1659510224232135193),(1031,14112771098769),(1032,13081173905575),(1034,2092772301066222106),(1035,17137235477657),(1036,14647842317),(1037,8599858836490885),(1039,19661164658202),(1042,33480354509),(1044,11978432912009),(1045,51715725),(1048,3876957338484241),(1050,2960444330364965),(1056,13766481484425),(1057,33468270233),(1059,32121888397),(1060,25550742687),(1063,11704364767277),(1065,11704359481389),(1067,1381111266239533025348100),(1068,4257178474545162252),(1070,187175),(1071,13423693340815),(1073,11978433962127),(1076,17069861017664),(1084,4403828994703911461),(1086,5639138527158799),(1087,62484127),(1088,33476931241),(1089,4267729238553),(1090,8315216172442157),(1093,8315212929196077),(1095,8315212929196589),(1096,2180107440857894114828),(1098,7261129063866511),(1123,50686623),(1125,33471413913),(1138,10386267629963785),(1156,17139791915673),(1157,17139789556377),(1170,28491950096),(1175,6597182617747481127),(1176,942587290595264055817),(1192,6768480748651679),(1199,3970568230682040964),(1211,4474338760936452153),(1217,26883437141),(1218,50672273),(1238,17143954774676),(1241,6415535634976902),(1275,2254617815286635663509),(1276,4257672156356309045),(1298,9857472864203286),(1303,17065828178984),(1328,65392856),(1329,1959072183070367490191),(1331,17140196672674),(1333,2887238926039522824),(1334,6803526063559817),(1335,27425587853),(1336,17140191685282),(1337,16309646347919),(1338,31320001161),(1339,6058736368154),(1340,8742729321386152),(1341,119527),(1343,3100011436192793),(1347,3392346048108444177),(1348,8316799010820748),(1358,1903479536090854473231),(1364,106167),(1378,3392699266219923981),(1528,3417908008730141),(1530,5639276526051854),(1535,28395928588814),(1538,24272759984654),(1566,6626366317419021),(1571,2165429058339360262),(1587,4366182001140118674),(1616,3588920376148969138697),(1662,8315766739854381),(1664,14592727389828),(1668,6909078241572869),(1671,33484820633),(1726,127695),(1740,4403828036941666852),(1754,8601227446249517),(1816,2182737021973579805),(1823,33350340276),(1835,10280714513697284),(1836,16654588274325),(1837,48065177),(1840,8706509853774489),(1841,82079),(1842,19662508932637),(1843,3465180459479367737),(1844,25543124622),(1849,2180902050222632630281),(1850,1792762621681473227908),(1852,26488166565),(1854,2291077966096344842253),(1855,10527631930857516),(1856,5588619149530911263),(1860,13665638520768556),(1861,203589),(1862,166669),(1863,31326308996),(1864,5378642594998538279),(1866,199467),(1868,27432946341),(1871,22962928651278),(1872,156459),(1874,2001325297820770319),(1875,10383794401466408),(1877,923491852253352173572),(1879,156453),(1880,15828877659791),(1882,187185),(1883,12846700447684648),(1884,15696548432516),(1886,15693453019797),(1888,10383794401464336),(1893,1913118077396995599),(1894,22962927866382),(1895,185137),(1896,567654272999716988409896),(1900,12389946041485),(1901,151333),(1902,3681070253720017546),(1904,28395928587278),(1906,12389946037892),(1907,20493313791503),(1908,4476100595728869524),(1910,16036111404687),(1911,17131724417160),(1912,14041897835146),(1914,98999),(1915,15903245291158),(1916,14038137640071),(1918,33484826837),(1919,65383093),(1921,9893138809500692),(1922,1659615777616837140),(1923,65399000),(1924,729819441732654226975),(1926,17143691576482),(1927,64087730),(1928,8350535299437700),(1929,126145),(1930,127681),(1931,11422951961),(1932,183),(1933,48054431),(1935,33484826777),(1936,65400009),(1937,65376951),(1939,16662251275426),(1940,126111),(1942,4494221511301360290),(1943,16797136956100),(1944,127678),(1945,4294045636832810511),(1946,7190004537305741),(1947,8777913827689634),(1948,3418732771947030),(1949,11839114382980),(1950,8660794312764430),(1951,19662099986969),(1952,12389946035844),(1953,2162420405463482451098),(1955,9856648229432337),(1956,17005177570466),(1958,3699789372880132742),(1959,65398935),(1960,175),(1961,11263473901919785),(1962,1984368699292531217),(1963,3248858404953020971),(1964,8777705244419234),(1967,126127),(1968,9997661133616145),(1969,93855),(1970,33481125529),(1971,89759),(1972,42024601),(1974,13655941005725712),(1975,19662106279450),(1976,10351428197436934),(1979,27425327757),(1980,65398953),(1982,15695473642125),(1984,4186388964260782212),(1986,5154901806030795798),(1987,5922058382938758),(1989,2995145789423133),(1990,127726),(1991,2106339609069093991057),(1994,33484788377),(1996,33193800340),(1998,9999035523676692),(1999,11839114910340),(2000,1995857161652729356420),(2001,16860475116173),(2006,13215639568414),(2009,4367592538999445154),(2010,10068163423644689),(2013,15967526408868),(2014,15692245060237),(2015,19661164658193),(2017,2282486089367275781786),(2019,50690223),(2020,64584879),(2021,98991),(2022,23380216818196),(2026,16103756617357),(2027,25953398447),(2029,16447085301386),(2030,50690231),(2031,11841933744778),(2034,17143962371234),(2036,31856872077),(2037,19737279241742),(2038,16860476164740),(2040,4401504215877573157),(2041,12942121703469),(2043,8740318624148032),(2044,4401504215877311013),(2045,61984943),(2046,4473986771714353718),(2048,22967089928718),(2049,14038137640073),(2050,185097),(2051,496791068624948602080260),(2052,8313688345028621),(2056,122055),(2057,7259957204163206),(2058,4476100113207472788),(2059,17075377134260),(2063,31736307343),(2064,8319482164486287),(2065,14041762306692),(2066,27417975433),(2070,3212555566740691498),(2071,6274107029609003),(2072,3068228997557279244),(2073,16860476166309),(2074,16448427479207),(2075,127721),(2077,8316593789500461),(2078,3697732239499279),(2080,6625946055496231),(2081,16248988602512),(2082,16447354001037),(2083,4401293109648187437),(2084,23128252557),(2085,33199056530),(2086,31326309001),(2089,13081173905039),(2090,8315765919869461),(2091,6274095890325525),(2092,16860746704530),(2094,25028546304044),(2096,32123213455),(2097,501162027321578617839626),(2098,3908838338076685),(2099,27432143497),(2100,8178469798251177),(2101,10316525698324524),(2109,92324440),(2110,25166254494254),(2112,10351839440555526),(2114,941938772593326706727),(2115,20218434833935),(2116,12674015933009960),(2118,8209522932124804),(2121,10351222039006729),(2124,10351839440555529),(2125,3826102565609973824),(2126,1025597568283200200196),(2128,31853987976),(2130,5478632319866641933),(2131,16035036089990),(2132,12530342776457),(2133,15828877659785),(2134,12814753958238252),(2135,12530342776463),(2136,16448428265639),(2137,10492439491008010),(2139,16036109831814),(2140,16448426692230),(2142,31317904009),(2144,16036111405223),(2147,16034767653517),(2148,15897598187146),(2149,5922471102452356),(2151,2273353283281789478050),(2152,49366682),(2153,14179607584389),(2154,14041896524423),(2155,33471426201),(2156,4422057950488651924),(2158,3537448471198988335),(2159,16225324520997),(2160,16240628226597),(2161,15146523655851),(2162,33464601736),(2163,25951558304),(2164,4258307123239483448),(2166,33337213025),(2167,22962928652814),(2168,4475607460997318804),(2169,50675353),(2170,64087733),(2171,17074032578728),(2172,3500891359399975558),(2174,4403828446706324010),(2175,12461489343624),(2179,25280464532),(2180,17075377105061),(2181,7048441742037636),(2182,99004),(2184,50690208),(2185,122049),(2187,7189454645172868),(2188,14594458298414),(2189,16310720350852),(2190,17075360851621),(2191,62487735),(2192,2179927578348851841556),(2193,8315765930383413),(2194,10068163423646225),(2196,33350342324),(2198,1903479537740120342031),(2199,16317296232584),(2200,6132957785692806),(2201,16310720350869),(2203,126189),(2205,6132957785691273),(2207,6415535634980488),(2208,3898511325723962502),(2210,33350314147),(2212,23532752014),(2213,122039),(2214,93871),(2215,122067),(2216,151309),(2217,7189385120389764),(2218,16241330047116),(2219,6133578140294794),(2221,9997661137811994),(2224,8672153738767010),(2225,15829951401615),(2227,9997661808900634),(2230,12392635386517),(2231,188199),(2235,30652595362),(2236,8601441397204130),(2237,19661164658205),(2238,8774124707282998),(2239,47270113357),(2240,30652587682),(2243,8174410238603925),(2244,28367743155),(2246,15692245060245),(2247,16035842443925),(2248,127663),(2249,8662033154989599),(2250,17144231348952),(2252,65360537),(2253,11407241090701833),(2254,41759377),(2255,10915477798539807),(2256,32943220404),(2259,4830535838628321796),(2260,2473829706062095981060),(2262,2787442124183145030158),(2263,2995146723179033),(2264,3392345773231579661),(2267,16035841395332),(2269,45176479),(2270,8178604277584548),(2271,50682528),(2273,14179604701327),(2274,16386830994574),(2276,7259957204163209),(2277,16386702279842),(2278,16111013561506),(2279,49370271),(2280,3746602165178009931815),(2285,923853091921182337554),(2286,13766481745545),(2287,8738941796909102),(2288,33336417326),(2289,65111744),(2290,2996029417668235790),(2291,25547330702),(2294,16034633436815),(2295,65395902),(2296,8246431608559242),(2297,1024948944796731330063),(2298,33484298981),(2299,4367839246761165986),(2302,3068225480511735821),(2303,127647),(2305,49890970),(2308,33484820681),(2309,7611458537466001),(2310,2180107296821870860808),(2311,5766898775895334441),(2312,14038137638532),(2314,5766898775356103197),(2324,27418237485),(2325,16730702321836)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25186,get4 s25186 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25186 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe84a2f007a4210e8c3a21e4cb4e4f643a30e8930e78a8af90e8c3622c786660e89e3278a8a9e2ce9f960b18ace35643a30d88b1e19994360e88eda56643a31e48b350d8c96e28b83624f6a1e650d83322cd8ee2277960e57e8a8e78c9e268899f9656f8d5e32a95560b389ba20c9f090d8c96e28b83a24f683624c34b3778a96190d8cee2277960e57e9cc60d894350e8c3a225b8a2e2a9c9de57e43a3273896e28b960e25b8a2e4c38aa650d83a2492884678a9e32789a22658695be29e8caa0c1874639681d25ff4aa70da8b350d8c2c62a99e268898d5e32a9f9655589ba0d84bab60282892e9c22a6a24b971daa4292ddc85e0eb4a2f28b8b4e37a93b92d3de2a37893dd28bca2e2d38b752e3cc8e8fb4b772dd83f9112c8160ffa1fe13383121124b7737aa3fe5094b4f28b8b4e8c883f92d3c3fa78c9e627c6882232a8cd237a833256b953e5789ede0799fd52d2c62e3a24b47271805128bca2e78ca1e678aa2267e58caa3348b3a2b387020e9924a4188b4337896112b3cde22b395c12cecde250e4a4732584fa1654a2f78c8aba28b8a460eca3fe0fe4a4728b8a464638a2e2cdc9e20eb4b33796867a2e14a4729183a22c8c8460d09e528899f9629e8cd21d1a38682586061f888128dd4a4778aa2263358afa378959e57093de50e8a465564afb37893112bbe3768e74a2f7318a2d2b7c1860d44a2f28b8ade2bb83fb37a83f92bbde622088dea4ee86e65094acf20c955928bca2e1e28ade2a78dea4ee95ae5098ace55e4adf37a92f92b3c33253f4abb5808aba5759e2a3789605199c34221d9e521998dd52aecdea5804a9305da1c529bc46a6e34a6737a92dd10cc09a8db43c310c83c249e47971d9877e1e592cd19ad9ea70c86a2704452719a9be632e85266d04a532948a6614e853e6494a678239c49294db5e6c9854662e4a172858a1215090f1285c68a1a49b31284d8a66c2854e6cb44df13799f9283e05e81644df1c8868e1374a0b429863a1a286922064a030949a3927ec01e00c81c927bc0ba2f8a00d26fc24a23149af6ff85c665a48f701a88f5268dd9e194452326889ae148853a69749af68b851668a49a368e9a6a1449a8d265c252231453314c80ed261c98626598e6152990d265c55e1519c2d261dc22641854e71d495330a8b851aac02a01382ae883469739e81091a1c6961a199e91a5c6961a1c6861aa868e705468767b8686679453314c8952261851a44849872549bfa15198d9254c54a153851e634425b7f4825a88d494b010802607244df1c684de201c80666d494316d9b6d202d09e03b425b02382591c8c80a1c8403700d801e0ae490f7049b2a1509c5d1c8c7226c3490b02a890e2429a9d24cccf6279a1ed243c0aa69e490b1449a4514ad10a14a4903023a17a7f68da123fc51a67999f61a499e9239c54e6f048bf22f99da6fa86a26f548bf22f99e21a39bdd22fc6ba1a499d522dc692227dbd2637854e702488b222851a14d99f1222d85a147986521be23619c48632979e5d19cd11e445452b19c852a156a3f914ad8a214a98c5202e1c2202481b62e851a6c1480b6bd851e6d048071c6851e67147df150a0aa89093f11f6c54263f868a64347d72fb8c511ecc7b21f599ea1a69c111f5c6b21a299e51ecdb0e82b99b51ebc04200981b91e9de4204e470b1c298ed008c022680474b0589de1022c08a0aa44df13785121d2476f2189b0d1d4c54e6d0474f2ef9d791d2c7221ac99d21cdc52a67c472386f9bc51c6d9de674854266c470b64a854262c47038df80ee7e5884a14387026b5870a0f48bca1c68c6e8bb804a142471b1c2884a1c09ad61439a6e1c6988614b9abe789a2262038a151c6c84a22f9fd11c2c84a68f870a69b85126a4470b2129a3e1c09ad67e58576621853e6a447032129f966a480aa1438542153854a68f98866af8162203850a2d69f791bbc4f203b46eb35aa41111dc4763069a5111dc4766ad846e690447711d848a68d46e70b18a9e35646df378920d19ec67a34246cb4d38dea4d0411f0e9811e7c784ca2ef84d51b0e38653146734429b1e6f3852663c434b1428c7a0d28af119bc66e19c9afe14d98b119cc55a14a98d519bd92a6d88526700466b32e85361569af5199ca6a7e1463b18e8666707868a6c946671ad86926c24643638869263d463b70c9b0e1a79c11184caba35a8d9d181c87642445ff17f80c226f824208245db2e78076238420b05b820916fc3da1f2a19d169cde254a4593147822616a88ce7508649163cd4228a45876b28dba6b4457f0f583da18444f77cf801e80944e30079e81126cde24b84447378956d10fcde248d443b2a194ed10cc28209d92f9105c022772440f3789301102d5ee0fecde257c43ef37895b50fad582378957d0f3c8d20148b0642f8cd227143cb37893bd0f0c27e4ee42f737893990a4cbba2ed9e5d0a2cb022c841d737a95a1067c0be2f885b62b3418f37a932d05ecdea586414b37995c503ac58a7f980ed) (ReplayFast.packedGroup 6 0x20a83323a29ea218d955d05ec11a37a811601f95a257192661d59ea2557882618d8876709411b37a859a04595c68ce943e7328e867a88f8255789da585811a2789609046c1e687789e657f407f37a859a01f82a2045811a46a91a650f9cb61fd83322c595c67328e7e0848e6e3d0835e05f9ea25579ea652f817a54788160ff86fa05c858a1f2a2ed05ecb1646991aa0a88ab63288192499960a1128b1a28c8dce1638d32793407f045807e05e411b37a859a045807e58691aa4698ab60a888768ce92667a88b328bb955e0468caa3348d425858a327aa9609166cdea166472b90184d630e8951166de320459316571876a2ce943e73282123d0882a1fd88ae1ca8b9618b951e52f81162ce943e4c587f6732882a39f8e6e0cc811646991aa2c591060d795a205f83fe205859a3278c92234de9289b472b0459ea2557465b0ef9cc5184dcc60918af90cbc8d22358b450c7cd6a1ca8d2a2a242a70cb8b85075c822798411778c82a68ff807e0c7811504fcd6a7c689aa184411737a865a0cc81161fda3327c69e620758cd63348822247896204f8e8a38e81da54b496348f92222d29209196c1161fd8dea50d90ce8cc9f1a798882219641172588a1a37a8a2a453811528ac3327328e7e39b8a2a045cab235a9f1a783811626a4a2b419900a44d4a1b2588dea2ac90ca43394cd26ac72a2e649631fd89aa1d9431f8ff88860a983b601f89620c78dea468919e40b49631fd896277f89ab4928dea56f930e0b39cca1da8fda3a08aba3989e8e2a949631d98dea34f90ca4338d6a1caa2c11d9cdea50d431f2b08d3e0a89212485831e7cc87651d1cc7e2578ae24fb8a291cacab234da3290bbcd3e1d142a78ff82a678c9dfe0bb872a37a83327c68cd68cc9e622088cd21fd81d6258947e54b8f4a56e49638cc9f1a3348caa7328e860848f823d089e22589ea652c94aa26a89e652749633358caa360954e26a89e6552491f075956a51a952625895911cac2ee8cc9dfe79888227c68b061fd8dea196ccd62ac94164fa90ca4ff81d67a984363d08f1a1ca865a3039eb10bbdf1a3328cd22c18d6a2ac89f67838d2a34d9e4e00e804e0bb8a7e790891d1d1de9e1d142a78ff807e2868dea1fd943656683327c69e623358cd2208955658391060a9930e084a3323d094b61dfa41d286e3fe01f9e328c88dea50d91a246795be5559cca1fd82123d09f1a7a98cbe33294b61fcde5a7bc47eb8e19cd11d1cd3e1d147678268da91d1d2120a89216777a09a368473327d904a2c68f951b3dcf240d435323c8a350b8c8aa71a40171ee8015075c76651f877e55a413f18f8636516413725f81c501fde3201f81361d18dea04f82e204d888601f9ece8f0863607587ea0a08a063538b0e57187562098d2222b8f4639b8f1230882fe21d83521b38732286a0a66ee81860628436292413f78c807e04d813e1d1ca4e0cc81d67c5843a571413f8ce813d01fc13e72d807d0b8c1362d0407f37a82e22058136571807e50f9cca0848f422c38a061fd9e0a7a8826a5579ea652f83fe05ca1e1112ca5e29ea4150b8c0ee37a813601f8b0e571943e0cc9cca39f8e6e8b387f258289e249941732d58c3a8de411b46991aa557862e18d94be499839a04682e101fc7f604f81362218a067b488760d09ea20b98172205844a37aa3c2571807e52f41737a888760d0a40604f82d61d1a33a04d88862818dea8f1a3c203b8dd22cca3765718a6a35d8d7a334a39e2b3882605c84f61b48b8e19b4b4337a926504fc1362d09e322ce813637a813e5714b4337a93152cec8867318afa09183bd04fc13e50f4b3765c9e666f24b3321d8dd5187c8821874afb794887629e87452b3c8760d087e12a3c0868ee81bd299cb92067413721a813521fc97e2638af121adf1a35a8cee68742af0ab9aad1e5c3b67d04783421a1ae40b43cf14a86a50abc8aa6a3413704d82ae78c8a060ac9e6220888860da83b28d79f1a3358d6a79093061e082827c599a21e587ea0f392991e0d2de4b184124b343cf35a9e424c19e62208a35e0cc9ef2343902a29942af04d9e620ab887e22183b221a8a060ac827a66888aa66642af04da3fe28182b222183b20ab928a4a182821d599a10abc27a66887821da940104dc1360ab8d0e0da8a067c6a32232f8cca0f39e5a1aa87e63838dea41942af0da8a068c8a1ea0f382ad258c62e78442af0ab9fc90f3c8d60f3486b37a92911c1c87e79842af0f7802a01383d20ab870504ddf1a334805235a888679483b23328cbe04d8da22589e5904dcd6a7909f1a33480523328cbe3749e327948c323118d262cc803a00a83d2428813621a496337a90c91d9c7661d5946905ccb1e05c47930d887920fe96191e4cde60d884090bfc8760bf43a32588c7d0d8c79278a8a8e0e8a1e62ce83612a3de2a0e8836278c9ea28898ace32a8cd21c083a64928a422d043630e8a1e60d88aba50d83322a3924a3b6959a2009ec239a821278c95be8bda2312a3d30a)) (q (ReplayFast.packedGroup 6 0x60348df1438b7203985422b5983d20ecb72037898e25f898a25b80e631f80de02d84f1000d0063fa8ff23aa8e9a0fc897a6e880021a6c5ba84044f325b8b7226284f203b80e633d89ce2778b4604685c620d883a2f990060e18fea0fc8eaa8439981046c05206c81620f680c242082060828c3a04644f360f98362159005037c0b60398b7205880de610808609381bd0a3c8ee2d19c9e6eb83f216d8e963ba8bc619140df02d8b7203782520939805037c0b60398b72058892a14381be0168096021809e603983e5fd983642b8c5a2e88e923a78ea63a58fa23948ffa3e98eea4018ac660c80de60587ca609869a097828e237a11260e872613c980524ac0ee88b8086249d80e150983d171c5ba1719961238cbde36588aa768483b6629c9a8439db60fc48376e899620fc85c63a58eea19188aa6e3472723b8b4660d97ee0fc85c63a58eea19188aa60a43873168e923e88cad037cbe616e8cad02dc0e62dc80de25f898e02d97628718dd509fcba2835838502dc0de2dc898e25f898a25b80b609f80ee1c9864a20d9b526d3819665748371508bce7288196726427f2dc898e25f898a25b850e31e9ca66d69c9e24b8a4902dc0de2dc898e25f898a25b8b4a03b864a1c980b66d5995e3168226171827e6b88be63ac826d09fd95e17189e220d40b703b8b72262896e01985422f39c9a02d82262eb883a6ea826e84e8eae3ae86823d58e1e23a80fa28182f209f82b2685483b2dc80ee1508c1a171822620dc0ee03991ce17aa07622e889a475472703b864a0398b72058823a1c996e66d58c2a3169ae230b8aaa26984f51c9c0ee19280e62dc816201985425ee97be5ed9c9a2eb8c2a6ea826e2aa8eae2698f56238892624a84f609b8eb63ce85ba07480ee17d8c2e81d895a2269d9a3df883a20d82ce1c98df930acc620d08af12d2c0de2dc898e25f898a25b80e61438c7a72a9b5a72783863a58eea30a9bae2d28bd72f5998d30ad7c230aa1c67244c7b14380e631e8c7f5b99b566d38c5a2e78c8a3fe8ef62b1a1c66d24c7b14380e601990ae3a98e963fe8eea2b190065eea1c6723419724b8195318c5ee8ab40df33d80de2dc4a0323b806e280464b72a85426d640df037864a2808c1530bcbe61678eb284c4c232f98cb284c4a0330880ee1508a012aac0ee30b9caa09b85ba3af8f3e2aa4c2f1509b5a2aecc5a2ae464b02e88ee039850e01b9b12711806642b8e923aaa10e84099721779c3613c9a8d01bc50e3188c2e01b998e6d685b6192806675790ad01bc26e3ab8eaa3a58ee60e1806e6574c6372a9b5609b806676d90ad30bcc2e6d68c5a2f9826e16e8eb130bc50e039806642b8e923a58eaa3ba826e30a9c9213c9acd30ac89a16c8645225c8966b842870be8285037c0de30a8a0328081c530ac0de30580ee1508c230718c1b0949ac9305d4de6a34bcf65c854266248976de85426ea40df14380de2fb88962e6db7a6b89baa6eb99620e19d5e01b489714388ee03981620f68bce17a88962fa464b0898649225cc162e68bd63038bb622e9c2270d88964388cd9305d98265c998e65f83f27578ac52f3cbce6c49b5a65785c64cd4bcf1438bcd303dc4236e9c492f3cbf611688ee2e68bce0078c0781180e52fbc50e039a3da6de9ae26ea9bae0e18e963ba8ac66e79a5613cc5f608e81620e09db9037c0de1328c3a3118c4a30a850e23b80e60588b4a2fa84f22e54beb6c49b4e6d69b36657822601a806e02d8eee38680fa0be99c268e809609481bd2e5c50e2e68b962f3c21a094994e2f39a8d2f5c2262f34b9b0199c9a71b9c3a6608ba222a8b992e5cb9614080e52f3c3f23a58eea2eb806601b9d562f1c8aa71e4b9703981622e588ba20f9df21184b9b0899d552e5c3da2d3c9ea8f1a3992d2c0e617b9e327764aa70308aa52d1c0ca1308b45098cf5a09842b724f9d31001c2b60019cad065c06a2e48196802a1112d1c086093a1192cec23a8104abb09ba2de1f4406f089806d176c07615389721769d1a0684aa709081312a2cbc67be4a6b56c954210d949528cd37247581e24ed4a2b28a953a07681e64914a2b47b942207893f9201c73647781e6473473707681de4de471b4e192721de936d144c8061c685121cd4a1b14f9a391d4c0867c046cf14f8751107e0661b3841d26ecb5e91549ab1a298e1258c07e0618192490495325c9c95247e36262048db708853e6cd48d7101817122bcaa226e488307681de3604867608821e65c482f2369cc120acc6202e8be617488273ac84411fdc6fa0569fbe13247d32f9925d11cc47249843a31a383a11d2c56e1d245db25c85d91bec2322f5457315c882d1b8c6e288e459b0d893b9163ccca32f8cd20148b85162c8664a845071f48505112c16e536442316da3e50e8c48665041eb15e8421055c15607a435f2c58ca105fd7ea43e8226535417b3a3a1dd01fcde601f411b2208cd901fde3201f411733085020e8407f1fd8dea045817a046807e56895c6499943e) (ReplayFast.packedGroup 6 0x2d8cf62ef80427109c463169c220b688c622e84e63148bda2fd9b7a1c6853244a9972178884621687374c68736473471b25b8c5a863898a143856670e9bca2e785d23228fea3fe9d2a8e89dce12199724209821139c46613184be6089b7a02e885a21785c608387190b6c04270880b633d9c427118c5a1e68bbe0f4846613184be6089b7a02e87d10a1c83e01080b633d82b670e84e67109c220a198ea25c93464f387767ee93a10a1c83e231804270880b633d82b670e84e62ef9c460f4809a10c9eee86382520b681be1a09bca1439822056806a65c9dce3b28e4e30386f61b899ee0a19c1520fc4e60109c221e6c2e221e879a209cdea4f844e702d8cf62ef80427109c46316846631284c612f9c2274c98226de9c3a2f98b9e13988c61f598ea25c93ce363863e71247d70948141139c04202d8cf631284be6de84c6608846671187d671041430269eee07181be6f2850e05084e51f5dd3270e87d663a89724f393b237b93c91f5deee20a9bc91f4c2e28f1a2ee0ab85c601c871b178997118fc06a23283c61b89c161c5a1263ab8f563e788ea33e8a06351461f21e949621e8de252645db33d8bbe0f245c72f98825010df1a02d8cf62ef804227889de27385c622e861e3148bf6176461f12f85db7e5885e08384aa4e08de24e145c701089e229c85c60b8863e21e45c701089e229c89ce01480b633d8bbe0f484be8bb82e20ab863601c83b6187a3c1165d2263789221010c04233d40ff01780fd04ad92216e98bd031c0c604a830e23142db2538aa60cb813204e88c603380c60c689ea8e289c62ba82da79b87d5010c0b601084c62ef9f1a25383cb53c8dcd010e22601040631409e6d003c00e594404301889e60109f1a02d8bbe3148bf60b88a4a21e41a36459c9e60d9c9a660854e11f9d49010cc4a02d84be018821a0109d3206883ca22e88c631183a60918d7e216871a12ac5c66eb85b666343cb3118042018821a02d84be74c83ca068c1a260a43cb22a82e1068d9062619c7a8749b8e017826e8a881a10b8c3ca4f040630b8893e018401b2ae97e660f98422a398366058c5a2e787d240080190b8c0b674c80630108532165806222e88c60b884aa17a883e86042e32afa3da0b844ab4718aaa12a8b490b8cabe44a85f62698aba29297e660f984260d981625c85ba51540631768c4202d9d32165804214c82e274c8abe8f680622d042e30b897e660f982a60d88aa25c92410b8cbc622a82e28748b4a17a920618b921d176c59602d8042176853129cd1e64758dee47845db2ef83d229c80522d3892224f85da2afa3da2d0822a620912a8bb45db17688aa47545db6419c761769c6d2f1d20249084aa8744b4f2ef9d323148bf62d080622d284aa22a92012d2db8e874847e481406308a98be641847e0184a732ef89a62749d323148bf62d08aba47184aa29c4b435f9983e605982a60d847a22a8972522459731185952b1d7e660f897260d459788685952aec22a648991e2ae98bd2afc89a5f982225fb459701080b614c8c4a12f8bbe0f4859529cd90660aa1d208a91d9165cb4e27aa3c68bb8dce29ca38a01c85f60ab80f24dc453316585312a3e41a5f9489b089822a612469b08a98410b8c89a0b8404333d8042093804202d84c62538a8d038c13204e8ac20b6404333d804202d9eee02d825208e82d2038869a29286164cd469b27980b62ef8bf6116df1a31440e30b484be18588c60ab9371010c0b6026a2a601081c606f850e05686160b491ce33d8a4a4cd8c4a4dd845a186864608980e23bb998e6588dfe1a64a4b2928aab6058a6f11e9829292c47e272c4aa6e3487b3798dea52f461b606984260585a21918eee3b98dfe74a9d21116c8aa60a9c7a6e3882a6f8444f09b85ba753404302d809a18681c606f8032010804a05684b21198bf685b845a21e844d26bc226601497b3798b4124ad252237cde2493484f72699822339bf112cc4b260e84aa71c44b312c84ae60a461b02d809a8a981be00c815a0b488de4cd8cf6186a16e213806212548df02d84be33d483b606983e23397ed125d82a65d9c761649be10b4c9ae16b85aa66340df6fd983a728859266140b702d80de6c484960b49b7a11b9c21125c496037892a2dc42d312580ca20e8b7202180de5d880b611980e605883da04a81322af89ca01480560b49dee8a0a15617b85ea6a39cd27eb83b520ec4960378b7224a8b7220e84970379b1202d98221279c21037c0b62dc80de12588de6b8895b11e9b35237c49229b44972d18cf5037c0b6037980e12a9b35037c0b6125849260a40b702d80de60888de1438b722b580e524ac24a6a348df2dc80b603798220219c427118c5a6c480e6058824e06f88572e8896e2628c8a2159c3920ec086301464b2b19b9d037c0b62dc80de25b898a20e9caa6d6864a6109c9e2e880ee0fc8a4a3a989223fe8fa682e811a663828e7298c123659c79046cb720398cf6273811920ecb7202d80e620e850e2378ad6))) (q (q (ReplayFast.packedGroup 6 0x9184aa055405b33b8142027805a2ef803e06d853218788ba231821e44a89d20f2421f22684aa21691f906dc09e016803e026a18e159861e22e88c606d815a06f89ce7e38f1506dc5aa185945d050c09e016803e010807e60a8cee61085ba2f9814214c8a8e842871e1c598321f29825050e18e1438566186409f02798220168cee05041577e3945d050dc4200f804201f89e2276814263a82da52a8de252b41437118be6086a18e10c87d608e9eee87399726f286168968155027d822016803e33b809d038c6de482409f70880ba7109c46316806670d861e231809e14c98ea03889ce44a997217885c5038dc420b69206087997244a89d2176409f05089de0a140972dc89e2280406f7108ba271189e208e81ca65c850e472a10d019cc5a17785c5016cb7200f805a265861d016c05a60f803e0198b72039816218788ba33b806e06f809e06e405b00f8b7218788c6094806618788c622e804201f80960168cee01bcb72039816201b81c68f889de87b405b016980e2498ba272b8e963ba864616785b60ca97ed025c0661878b72039816206f81ba0258cee027c50e25b88c622e80e62dc88ee25f898e2738c7a44a9b5a2f59c9d025cb72039816206e850e06f806633b980e13c984101bcb7202781b601b40670398b726089c2218788ba2319c426c48ba201982522e8816206f81ba25b850e09f8b3e11c80631c58061019c06602599ee1ac83f63a483a2018c7ca705403f00f8062038825669540e30189b7a2729815018c48600f806211e82566ab40cf09588c5018c2566a3403f11b803e018981602397126de9baa6e384ae6e980ce31080e23668489033c46e00f80626059b8e6de84ae0339ba5122cdba6ec40cf2ef808e5c4894e04e813253c9a56033830d018c03e2729b7900fc46e0ea8a6e1218b7600f848211e9c720238bc653a403f14c84860ea848a5d8808e2efa17a3108132038803e0184b7729b846e12183aa2dd848211e9c7202384322f1cc4204e81322b0803e5384b7712297620238c4235a80e129bc46e1218a6e120847a71c808e2ef894e04e813253c80ce5e3830e6ab4a6f121848a5d8808e2ef894e04e813253c80ce256c30e6a34487121847e29b44876088486708446f11b9b7a6b884926e3446f11b895a6c4446f11b846a70840ff02e80fd2d3d8be64184865f94b4b25c90d12d0cde25774a936db9be212198191e9da1e1e94a5b550807e4e04a3378ca06927fde3211544a78f7861d0c5cd960c544a334b858d127c49e6d4980e12d9b35127c4a612784a260e44a771c84a660a445311584522d5801e10949c764898be17498d11c6de4629689c627a4707114845600ca191035e29e88f8dda29780d51b2d082274a3911a1cde245540db0269eee07181be6f2850e0568c5e7659971010cb4e78a80423358b421b287060369c3e2d380423328cbe0ea8cd20148d6a7088da268788ea0c79e5a1bd8d061c686864ce47071b280da2d380423328cbe0ea8cd2014a3321fc89ae1c1a3327089ef20c78d060ac86864e292761da938d1b2c0da2d380422d09c3e8ff9e3226ba3328589b7a82086c926bc3b26a3486721998e9122dc3e1229c211cfccd20148cbe7a49e2516fcb7209384d1125c0de36584950c3c31a0c38a7d0eac3d20f680e5036c04233580da0ea8b4e01085be1cf88eb0f48b063328cd232f8da253089ae0c78a5614c8736798473f0f48b063348d6a30c9e1a8bb89fe1cf86361cd473f0f48b063329e1a32f853226ba1ea10c47372788b1e2a4463734a9df916fc3aa2c18042036821a2d380e62dca08a7989e32143901e34985be094823a2ae45bf334817679887ce0f68cca32f8c3278685be7a18d2a2c740db0108cd62d39e2a0ea8b4e0108cca276805232f8c4627989e203683d21fc9e6274c87361199ef20c78bd28d08b1e2a48532094823a09382ae21ea1ba037892e4eb40db35a80e62dc8176094824e79884d21cf96ca87180da2ac8b1d0eac3aa78a8b4d0eac3aa0108cd61cd8b4a18d862e47143ab2d383aa166c8ba231a3322dd43ab0ea83d22d3804232f8cd233280521fc85991cdd37237a9381166e3320ef9ef20ab8d0e0c793be49e938e2c985990eacb4e311804203983aa17c84cd0eac0422d38d6a8cc8cd28ff88ea0ea994e1cd8a3218d8dea47849430f4898a10189412d3e21a0b842932c682912d2d3724d086324754b4333b80410b8c2e2209cde62094aeb13588ba231838289d4abb6b19a5681e994d2aad5b255f9e2e57b4aa7725998281e9ba129cd9160889981292ca2a65349af0f49e5a7d145bf33480523328cbe7a485be8bb497b3659cf924ac97a24a498b78c8fc9250ccd20148cbe1639e9227f8e5d23ade5208345ab16a996a168996116ac5aa250487b5fb85aa606483f5ee851e00447d31338bfa8de479b26b994d1d4c752136471b12d848a6089b7a139c08e86542db25c82b670e42872f98719010df1a01040b70128b0606f40430a189e227789ce) (ReplayFast.packedGroup 6 0x3b98dfe74a848e20e40937bb809a07181be143815a036406700f88c6094806501aca96356406700083a20268c4a06f815a33b89ea8088965016c1c67bba04a143814500fc042000846600f85322dc805a08689e60198d863118cf62789d3201a82560909a8e0678092728998a2999c99024c54e2ae406b086807e050806a0248246830850e1958eee3f79d1638680f203f9ce60419c962f88b8a30441078cd9ac503cd83a60d8be22e48c11019c05a086803e2dc804201f8002119806613189e20958242833810e0678aba01f8986153819206b9ca1019c00201984d5024c06a01f80922a9865601d8eee3ba8e1a38a80f203f892e728a35266140f360e81065fb40932a3854e0649ca26629c9a16d809101ad91a64797e601a9915019c05a278803e0008c3a01685320ea8cee2c1806609180f28f085f68bb415715381a672a8eaa16e9ed904ac12a7608155019c00200f805a2798b7274c8cee019821a010807e11981a212a86523bb8dfe05590d22b1897206241a70558a8e153818b09b9ca9055d7e609b9921019c04201f9c4263a8b4a70e405b00f8b7214c83aa0108002119805a33d8c7601985fe0559ef23438bd206289ce0149e6e36b9f2a2ac83be6a3819e069822265341a701f924e46e924a09e8af5062cb7211981567bc8bd233d853217f8c76010807e0eaa0ce069819e0729e6e411818a45a41cb790a085069c04201f9c4263a9c3a25c916a79b9a8e7ca83bd055ccf614c85fe32a804201f815627789ce069892a0678222661997636595f65748baa57a419f646991e6128fc22e2819d069dc427089c3e65c8b8a36580be494988e07895e9055cb72010807e833810e0558a720698222062998665d81af36595dd069d91a6128fc2299415749092528748d967288952646410f7109c2270f98ea25e9c39019c4f2016c03e2dc83aa0008c3a31184c60168cee01989ce014892a8bb8dce2089e92291a3c2043812a16e8699043c10e711406700f80023118c4a2dc84c633b846674c89ea26980660068929019dc426089c4602e8c5a3088066043c5e2055405b000803e2dc84c63128c4630e83aa010846603b8cee01689ce014892a37381867a498ea5f99922315812a01bc0ba171405b25889ea63a991e5f99922269812a3168c2100fc04201f8002119803e08689e6043850e06c806e1599d320698b3a093827e05080de016a07a5fb41a7000803e043806e1598c4633b811b08e809709f843101bc03e00085be00f810e00081ae069850e093846633b806e025983e0e1980d01bdb1201b9821043c03e043824e13c410f043803e046812f2789eed046c10e026803e04689e2072411b0008c4605683c9043c03e00085be00f80e62c181620ea8002278894a046810e03b84660a18096305411b335a08900fc04201f83aa000846604684ae026812e143856600f814680f815a030a04a0a682070148056081898e25f833a2bc414709f821e1918eee3b98dfe74a81463fb998a661a1662f8800a11041476fd814665a403f026804201f83f6036815a41581be25b8226098859e16c85a200f426302e86463bb8eea37f8faa123844282e9ca1089dc426f29c3e70e8b8a3178261036c09a0fd827e0169c4265c9bca70f80da2e28fee3179d11016c05a03740db71080da2f89c3d04bc11a12b809a33d83aa00081c606e9f3e2778032012816209f84f204b82263318cce11c87f224044f3135800112bc4ce00043f3010807e3358afa292411b0ea800230e8c46046809a0fc856611e815a06fa3c633b848b373895e7a4447b000809a0fc856631183c911cccd68f04433185a3c10fdd82260f981a16886463bb8ee63ba8dfe74a8faa20ea166056800a06f844225ba0b90fccc461fd81ba05883cb09fa2928f0411b0008c4a010807e11980e605883a2021a00606e850e33b811a0af998a710842272a42bf0008c468f183aa14380e63128c3a119811a3739e9231584fa8f084aa21582bd0e8c4ca000438733b88ee610983616e8be60e183f10cac0e60588c4630e83aa07181ba00b892a8bb89ce0ca85f613d432b0c58aee0ed43171e69a8d0a1c92660842278cca3c1038d21a01f91cd000c22633d80e20008d6a1e9824e23a8b71089ccee089427f16a85cd089df1a038421f7109b7a70f9c2265c9bca2e28315027d76225640030009e2a038403f16a9a6a0279bed000c03e0008caa010807e5258cd2523821e48089e627894861b19489087c03e010807e00080e2334948e5258caa290a3fe4f941b769a80726fb41576a3997201c9c35050dc426089c3e70e806b2e2892e01a89ed038c03e886861d027e03e3c5405b753848d000ccf633b9f1a00f805a60580026de81426de9baa00f9b8e36e9bb21b886f66e299ce1a382fa03886f667386e26e2825e089822a65898be05690560269ba206f8b9e25b89de8ed8a062db40036eb9baa6de8b722259ae223b80ee2e6800225b8bed016ccee7c6805a0278cee050c03e18788c6)) (q (ReplayFast.packedGroup 6 0x307892e213407b11c807a86e40b702d982101ec0de125807a21e40b765c9c2270e9c3e36588f501dc07601740b3000805e2fe8cd627f408333b805d01dc00200f8afa33483b60fc405f0008cf601785322dc84be2ef8075017c00233d8bf60f588ee2d1805e05880822c189e6278823a7bba06e02c846630ea2ee8a585ea4d989fa14380b62e58be902dcb46608980e1c9984102cc08233d800201780762ed82521614083017800233d8b46024808202c85ee78ca27d02cc00233d808201780922d1832a30e83d60cb8dce1409e91020c05e0008cf62d1a3da81b892a0c583b67b39ec686040778f6832e0f5a2ee8a585ea860405f0008cf62fd80e612f8bbe01789e61164063608887a608864e20e405f33d800203984be0268bbe017805227380b5017c3d6122a29628ba16d00fde320d9401b02380ca13982de04c400b0079e75000c002119804201f801a6ea9b7a0028d86017803e6e984d6133807614c98be112854e658806285240776e98b8a13384d622e88c66e39b7a1198081017c00a361801a6ea9b7a010807e000846601785322dc98be153803e6e980628528656658822a6059a5617f80721929bad018cb8a018405f017808600f801a6ea9712010807e0ea8002119824e12b809202ca03e05680c2081a049017c4f200fc00a3118001002c01a6ea9b7a010807e000846600f807614c8b7262f854e0029ba62e2805e6e3844a365996285280633bb8eea3f78faa3078c12248806282e405f006800201d84d6002dbaa6de98be1538b725c39716010807e11984c66059b8e08a86563bb8eea3868e2a0028972018893e6e8400b017819a00283360548b1636d80fa2b682fa39d8359020c24a0249b6e02c851e0568aea167860e2389bad01dc03e0069baa010807e000846601d808233d824e133809222e80b280f860e8e440b36de9b6e147996209f8ec223340830069b7a000846613180e66b88896112996223b8cee20d828d01dc002135801a605803e00084ca2318252000809a0069baa6de804201f84660249b6e1478592658815a06f896e23b8cee6e89bae2e7a15a16b9d6d00fc01a6de9baa010807e000803e01d85322dc98be1319ba633d9b8e17f8d96658822249489e62788062577407700f801a6ea9b7a010807e00080826e9824e12b80766e39b6e365851e03b83fe69595820efa30e67386ba1a39bb21b89b89020c03e021801a6ea9b7a010807e00084661318c3a3129ae22258ba203b80b208681b275589060209ba102cc01a000803e131889603b80e605880866ea81be33b82bd00fc00200f84d501ddeee278809100fc01a6059baa6de804201f800200f8b7262f822a312806243489e224a406325b897274c9ba100fc00230e801a60583aa132809a00f815a33b823a02481be012c9ce014848900fc01a6ea9b7a0008466658847a164812e6db401b00f801a2318256000a1ca006803e0338002135803e0128b7200088c6006804201f8466091821a2788cee0ad806204a84aa06881561948eea38a80765fb844e663407701d84228d3897272a40632ef83c6710982270898ea65c9c3a71182da2e788ca2f9a10e3168eae18f8f563e79c4a3448fe5006c03e000859a006804a14c800233d80ba00680b2273804a14c8cf62dc803e0ea8042000846603688c622e85fa018819e02f818603b84061cf40bf1658cca2178dca16d893a0eb966e0c3406314c84667109c2270f99722f88d962e280be3048fd63aa80627b840db00684f102ec5fe13540b3006803e00084d622e88c621183ae049a085019cabe219401b00f804a22e88c614c806644a89ce0128532019816e00f8b7200088c622e838217d820202c912a26990c60748c4a20884c60109d3203c801a02e85ba33b804201f8002119812a72a9c9e25c80d9006ccee00640bb487922648891ea2c48a9a02e40f33128b7274c84c60f18466710982263a9c3a0b6805e2328b9e33b9c462f98c5a036818206180ee32295123fa8eaa37c8b528498cfa197870e19f9c15036d25a49591f22a68b0202ec6962cb4067000803e0128b7222e8bbe13183aa0198abe21685961cf84a9019c3aa2dc8bbe1318466710982265c80ba1cf9c461788c5a171405b31184cd012c03e01289be012800201984ce01685662b5405b00f8002012804201f806633d84ce22e846601680da14381aa051860e2ba40db263808603b86fa7ef821e057883e4af4067021803e010807e000846613180e623188ba058844a80181ba1438cee23b806612a884619183ae3bb83123a69a1242b995e1089b59019dc426c49c463168855012c002135806627883a2012809305885667ef404b00083a2026806625b804201f8466012850e0fd88ee143804201f80021198cee024844e72a9c9e6ff8b9e1688c5e1919d6a32240937109c3a6f29c462e78c5e174a13242e8c89012c0020ea9fbe0128cee30e8489019c04201f800211980661349eee024821a279823a74c827e05086520378eee) (ReplayFast.packedGroup 6 0x1e880e78c95b601f95f64c08a9e7a88412551408f01f95f64c092520ef9e3256d82ca0239cc650b408f01f83320d78e6a39b82123ec9f6a0a295ea27495d101ecde2203850e01f917601e808e50a858a046942a1439f5a2bea37608d8ace1b490a5023c07e1f9833278c9ea256c9542020e2f639f8e6e8ad89e2576407b01f92fe0ef924e7d6807e0cc835e39a8e720848e6279f8f72892882222095e6274a23e573830656c40772ab835101ccb1a28e406f39180063838e227fe88321d79529019c04278b9269018c9122a88b2a0b38d622b48c71017c86e42940431d9942500fd41a01f932500cdcce4bb401b0bc87a21dc95b5003d8022e9987d001c2c60cc8b0e09e9e06512400301b80320008006010805e003801a09086ca00f80e9006dd6285789b28a78242006400f758a15e03488c608f9f0e01e8bfe300896a02384e6246a216031831a027800e245405f01b803200186028a6805e7e4404301b803200189b20348062019a14e010849e033404301b803200189b20348066853a15e018800225a80f20359ec620880421879eca01c89ae06d8082620a0ca6b3406700c806e1808062001806e00c89b2129800233c8041018c06e00c800626c806635fa15d001c06e00c800201d800612e807a00f80ea04989ce8124007025807601b8032034800203e80be03f803e03aa2628098cd227489ce43f8a8a1188b562da8dd6329806214384660b8807e68e9a6a6a39ace6b08bae00140ff03e807603f803102fc0fa01d803201b800203f803e08e80e900fd4e6327803e02f40ff7eea27d03ec0022f2809601d806e00c80d2043a3c633a80fa03f410f000806e00c80760349fba1188bfe89b40fb2daa29611840f315a94e501ec8ba11288c601880e901dc03201b83d600085ee182860201d807a12e80ea22e8086056a3de264a3c60708c9e336407b00c806e180806601e8002850806e0f580022f280b38f1a2ed01ec06e00c860a180a3dd019c06e019803101dc06e00c85ee01d81fe01486020f580023368bca897407708c84ba03a406718088b900cc0667a8806e00c9e3285440330199ea201b80fa00ca21a8f0807a78c800231b832e12e817203f4033019806e12e84c200c80b203a8d6a01d40b3000806e03e832e03983d631b9e6e373406702580fa03c9ea200080b2019857625a8cf201e849e51740b300c9ea203e809603c806e24a859602c807903cdea200c806e000810e15d80fa01e81228f08d7e33c8992136858203ca1aa38441237a8800204380fa00c806e3118992136858203ca1aa2da8c6a1c68461043c03201980fa025a22624a40ff0f588d103ccbca1608ca501ddf2a01d40b733a9f19025c0fa7c6403300080b600c896a03e9ea215d807a03f824e094849e048403303e80b601b803203c809603a9e321c140978a5845100cc0fa0cb80b601b83d6000a29a03c80328bb85ea03a8426007845e2788b6a32940332d58bca11780ea00c809503cc0fa01b8002327832e0f5810d02dc0f2093814200080fe13689e22f28e0200080fa05080f203f84da27889e609484660868bca83480b60ab807a1948ee63e88ca6315812a6b3994e6b18196601412b727a0fa72540f305080ee01b800203c84ba7f98c6e2788ca67a89e3205c40f300080fa05080ee119821a2788cf227984da74c8bca38080b601e80f204a812e36588aa2688b923078c1224b8bde610412b04a9915050c0023248c9e03e8b0601b83d68e5412f71e99068329be104adc9e8329bf1048e22204840db0369095049c2328e4411b4bf877a56c410757d807e4f8406f01b80fb33a800103cdbf61469919036c07e45d406f889806e00080da2f280bd036c06e00080da05b80be3278095036c0da000806e0f68c6e0cb84ce2eca39502fc0be7c6a3c502fcc6e0f6a395025dea20c2406f7c6a22600080f22f283d2041846602581262c1811a09089e2043812a03e80ee32980be1468c566db9bfe01b981904ad92262f98d220a97e5046c11a04940fb03e9b79049c09600080f22f283d2049a3c624aa2ee04a80ee0b88072543412b2f283d2043412702685820569e21041c00203c8bca8f183d2041810f324a395041c0f2000861e25a8bca03b8426023810d02fc0be271851a041410f1218a922d3851a6de41076db85ba6ff40f303c84ce03fccf200040fb6f29c4620a982103ce22603640e72f0a3e9037d87a62040db11b80cf7c6861d02fdb7a6f285d2711406308d8061001c5ae1918eee3b98e9a74a800502ecd0288440b328ca225020c91e6a3407b0b48b3501dcc4e1d440630348382898405f2ffa2c5010c4b270f9c2212d9821000e21a00083d601780b2334805201d89e62788042262817601889421018a568bb87ca871a2f22878735018c08201d80b22dc824e1364043020807627889e6086805e334805232f80b211980022fe804201f83d6039853212e809a74c908e02d80de125807a1fc9ef27f6850e01886563bb8ee63f79d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b8f8679a804f2828a0d011c0827fc9b2500ac05e0368046016905e2a791320f4804e00a83de42282aa015827642d83b2664999e1a28d19016c046036805e04780da01190b601180da03c917e8be82ce0f483d601690de1798c4245880da01180f245f908a6be9f1a8c89e620cc916e32a911a208839d047c05642240f3378805d036cdea017c0da011c04644d8de278a913d011c19e05180f202b83d2013802a01183d60f784ce01781ba04782aa3118131017c3d20f584ce02b80ee2df83da00a8b660f78a0e017868a1c586923118d4a6ba419f05180ae03b884a067884a4398de279890ed051c84a0f483d61d0914e051805a1a1414702b80ee0f683d20f590da0f981464438cd615f419f0f483d60f783e61d69b3a2149add03cc0f2066c0ae03b87fe00040f302b80f241e41974da807e548418b55f807e4e54187135a31e13240530148b7a2e08b628f1858e88940536be8051060c8a600040977bc9f1a02584a105dc9362518a7d05bd5da01f93c9057c3da7d9415b15b9fa9055c15614e85566a7415768b854a691415361d988214e986d051c6226c59aee1729ad9037d87a81880dd050db9a70c846a11f84826d1982e53a9c8504cc3d28a28f8504bcb1a29d412b55a940a20c9525046c4ce37784d9044c8b279840630778061043de92374406b20c8069030c9c22c840af204a219023da321a39a3501bc362023828201b8a862c08d2220089f20008f9a2048e7604680ed023c0563b6807a01b8de278aa22632a8cd2290959501dccaa8d6406f78a806e0d880760cc843a3b6806e78a843d01dc05601d406f0438eda015807a78c9f9678a806e0e987021118832169406f78a9f9678c80563b6807a0d8a21a1f9806e126407b3789e2a503407737891f5015cde203080ae01fa3fe0159e327a8834221d82e6876808e8bb9e5235d807604c821a2cc8cd21fa867e18180ce2b3856201e90d20bf820a32a81d28f08ab657a8e421b18632574861e23c8c36044407b2ad829213385e618740772cc8cd202ba3fe030a1da02388768bb813208680560a8807a350807627a40c301582d602b813208688760bf9e327a89e522cc8a5e35d8cd21fa812a1b0867e2b3820a030832504acde202ba3fe2cc8cd221d807e001a39e8dd9e327a883420b9813208682fe08280c287f861e0fe8a868f080022c095ea04b8dbe04a41338ff80ae015a33a24a411b0a0811904bc1e218c8cb504ac34e2bd40af879805702b865a02b80562c841272978d7677441233179cfe13a411b1fe8add043c3620a08d222bd40ff2ac80d6302873102bc07e27080fe7b1810e2a7a3fe2be8b3207481fa32a80ae04683023968f7680089e2434411b01f83ed043c9c201fa3fe10340ff270805601fa3fe03ecde256040af01f8de257a4057463865a03ea3fe46380fe1e48b060018876181a39e7948afa73184fe023867629e81f208d823e8bb80560a5841a23e80ad03fc9e22818b1e19940fb00180f103de1628608cf503cc4ee00040331e7803103ac0061aa40430d88041035cd6618d40d300186fd033c00620740c72668a8902fc00628940a72d68745020dfe2206403b56c807e4ea402f50a807e4cb400700b803a001807e02987e6425909a40ba3fe7a89f1a78c92824cb938233493aa18980824f440a72059361025cd3a30f40831da9e1100ecdea001402f001801b01f8825001c80e001808200695f645d917a40b401b001802e1e0801900bc0060068ac28cc8d6a78f82ee79086f200e802e1e58b0640b914642da322446908a025841100bc02a00b902d00ecd6a790a3322b082d646583220c9902e0e6803a00a8131025ca8684d408f0f783da2b340072039e32025801a029808e50a95b24bf94961dc87e64ef800677f95ed029c01a02992e649e9dfe4be8a868ff928e7a884124b240a70068d6a0258afe77f9e42029939e4d080f64eb40a78ff8afe35a87e602f8dd220880a656b8e2250440a702987720b29e7102fd3e65248f7a37440a703d95c9015dcea01581ee0ef833d025c80e025409f22c8909025c01a35a8c467bc8d2e34e8fe21638dcd023e3fe0064083361880e01c8d86203801b00680a501cc07e0b8401b006880e0b8401b143880e01f8b16006807257d808250ba33a49482fe06181d27a88b325518caa334862a57a822e32d8e3e28f9dc1020c07e203801a72d807256d83321f99ea2551a2f639f8e6e8ad835e57789e24944073378880e020801a8ce9cb601f924e06195b245e834221da4060bf850e7a8a2ee375a37655082e632a8cd22b3862a57984f61b686d61b49eaa576807232695ee19b8526345871e6304083378880e0069cb601f95b250a808e006880e01f9ea2550833272d95b21f98081023c07e50a8332493835e39a821240f9ea2550407b0a88071006c80e01f807a46093020239e32025942e21d83420ba82e6203850e0d0887601f9cc67948afa2cca37635d823e08d8cbe2b3872a1b4861e00690a5025c07e) (ReplayFast.packedGroup 6 0xfb806a022a3be01580420cc843a1f988320b38de28bd8c2657c826a0218b420e397e257440870848fae3a18f82021408b01a8056010833210e80061f983ee0b38de20db95f239f8e860849ebe39b8f823eb8d767ce900a09a930280a95de021e2fe28f9d3d019c0ae0158042079a3be1bb81d221ca3cd010cde250b401700581ee2f481a204080ae8cc8c460be8d0e02d806a00180664408ab20ac808601a807e01e802e49a8b26010406700581ee2f481a204080ae8cc8c460be80b6001802a01a823e0ac8066021c3c20219995019c06a01f807a019931d021d9aa66b984e2e2814e40c8122669896e75c40178cc8c460be806a00184da005808a023a0b235c8085005cc461ba8015021c0ae13684ce032846602d800600a806a022808e82c87be1ed9f761ce86a6414821e09180861d481be27482ae01a83022488176059824e2818b1d0c0d6c61ac967d0abd93a2248a29093d06a66986b26ac4017311a3320099f020ab84ce13680b636b8cf60938a622fe80150abc4ce13680b635c8d6e33da37a17c8271005c0b61a982ae005a3790bec0ae8cc83b102dc00600a80ce02d82310bddc5a6f485d26e042f36dc85ba70340b71ed80b508bd8a61a498b9062c20e05f413f02b861d02dc0b604f800680b8d0289b415b28a807a37a802d04fc00600a80ce064820208e8dcd04ac20237340fb37a807e47840ef4ed807a4ca40c301e93bd027d432579807b37a807a2219e3200e407b0068dea01f807a4f6888601a87e68c89e2e29692826bea3324f4934e18b8f6901ec006798802a2ac809d01ac00601a818a03b807a00180c103bde2a01a8006568836a01a800602b9e328899e267e5939655a8caa3348d5e04a95260cc82ce56481e60df8e7e22b8e6e561835e2799231027c7b601bc23e08b406b027800637a806e01a957a2a18de2560805601e806e37a80068c89e325488412558406b01b8dea00180fa027805601e806e37a800678c95620b3802a8c8813e548806a55c409f0018dea4e3806f0019e2a0bd9e2a0bc807a001a22632a8cd201b843e2908de2565406f789a226332884a7a8806e78a9dea33a8a5e278930a02b8006027828e03b80ba28d815a138846206142f3001805678a82f501ec07a001940a37a940501ec00601e94090bbcaaa4bf42eb2279c5614d98f50b9dff68f042870a1a39d008c50e008404714380450b7c50e26e4187143818503bc50e107405301480ed0b6c8d603b424709180ed02bc0ae03b42d7143a091002c50e00242d3143898904dc50e04d42cb143a2d90b1c50e8c642bf1438f8d045c11603b42af8aa80ed0aac50e252425b14382590a9c50e1d342a31439fbd0a6c50e0d2429714387ad09cc27203b429314394dd073c50e073428f1439cf10a2c50e7de4287143a37509fc50e88d427b143a265087c21e03b426f143a0c1098c50e7ed425f1439e69092c50e75e41ef10080ed06ec50e10b41a315e80ed064cc9203b41731438ca5033cc9e03b40bf14380cd008cf8e02f80222c68165055d8761529891051e17207b40f306e9af26c186926bd40db0559aca68e85426a3409f03680ae03b809e02b80ee036813214a40db1ee80f277a80da04cc25223040db1ef87ba00180ae03b81320368146156854205c870a6388712639414702b80ee0018132067825e0648146643853e70b41471c48145064c1a264a414700180ae03b8886198956a559938a39981923c898f237884921ea41331db8a121a3813262d9b621c4814504cc13205ccc86559415f02ba2267e58cbe14240f302b80ee4c2800603c815d056c25623040f31ee800600a930a02b80ee77a9e6288982327e58cbe05c815a142841603c8391057c52a79a8511014c05205742470149e9903fc05203f424301482a504fc05204f423f014831d08ec0528bc42370148b8d08cc0528bb422f0149eb108ac0528c042270148505088c0528e6421f014a1f1086c0520d14217014902d082c05279642070149e19080c0527a441ff0148b8507ec7ba1ed84dd07cc7ba23041ef85b8cf5056c15a15da08a24c41e302b8809071c75a1e395b506dc0ae329408f06d821602341b766799a21a29991017cac236a404f22f805e0724047429804601386ba1ad9cb207181b666d41df07799121a798f9077c68a1ad9901017c6ba1a8805d072c8fe0e241c772c867e67699e200986b688d99b1070ddfa78f82b106ec1ba6fa868a6f741bb1ad869e6f541b7146985106cc67206b851e14d864106bc8e6632410f014802a2129e62894810d06ac1aa19c41a706981ae71786a272241af06986ba1a39c6506ac1aa1a49c5664c851a70241ab70698fe1469bd9069da2267f869268241a314f9c4d067ca12706853e63f41474e2819255941331c49b161538709036c7be036411f1449b6a1ae872103ce01242c40db036874a03c811e15689aa639411f706868a70b40f314f87d9036c7de1ec408318e8a1624386ce644869e62a405f7ab9c11016c0ae)) (q (ReplayFast.packedGroup 6 0x3028241025c7ba04680fe2308252001811a21a87c6230811e2eda342025411f0948cf691483ae09b813626382c20e5411b01a80061ef8082353a25204389f604681122889f960a6411b020800635387c61ee88c209489f6025c87e914408302587be01a808202587be01a8f8605882be1ee8131025c00604080ae1ef87ba01a88c204680960a982ca33d826e047812a0b4a30d04acfb673483ad047c0ae4c282561058262061411b094809103fc10203f811a02b87be01a8da20a98095046c0ae001811e36840ff21a810202b87c61ef800600a806a3e180820ac80fe1d2410304680be040411b78c80be04640b3001802a02c411b04a80361bb87ba04680ae1bb87ba1879022179412b1ee9e61048ccee37340f381b94c1032c0ca03c854614b9a5d03cd58a6a340cb3d79875031c0c66b29a9e1519891031c0c61578155031da8e1539881014c052069405f043806a02587be01740c3030802d029d84e66b903266940a306a81b219c80a21a4854e0ba4053032851e22f4037001802a00d8bb604a40377a8814e001819e53d9e3202d80ae00a9e1e04b80360318c3a312823a01481fe3738a5e02940c701aa3c218780c68608b0a29a84360fb404b1ee800600a823a034804a7478a7500ddea202b806a0538006067a3c204b94f678c826a02d802a00d84627fb81421ee887603c812208e80e618e41230019fee01a8bba30e861e0319b9a7229c8210d90320484143001802a01a823230e861e0318141067c00609987b68258dd1066c12e102414f02b800600a806a053819a1af812e37482322978bba28d8409066c06a05380ae0668d1e01a800600a82e21af9e320a082326838c3a031419b01a814e02b82e21af9e3204b9ea21cb95b605da3c220c942d053cbb6001802a04ae25233b8129047c09a2ef81b9039c2f216b85a26ef402301a800604780220f3405301487be787400f0ec9a8a6ae987e699800e6948c5e05380e5063c07e01e933237b802d05cc04257d40e7168a0c5025c1a6025854e032c0e619a405f043806a19c805e032411304487b1025c0960e2416b3798a4d057d5de01f93cd04bc07e01e82e28ff818d044c112891876e284854e1a390b1044c53e150990e1a2819d039c0e61ae868e70740e767d869267940cb0ba86ba22299d1028c67206a864214788b606b409702599021a39911025c6ba1a898f9017c10e01a805e028888a147809664c40a3043805e01a889e61580971ae8671017c06a146854e1a09c0a02599de0b18b5e0a99c0619ca1fa1a49bda72c82660a980a20a38fb60ae805e04b8d564c280bd025c6ba6f9408b8e1a0b1019c05a48a904203283b647b88de49480967c6a3226bea162022820e019993d016d23a47580ca200924e0ed8de2494811209d80e6016411349380ca47b91d60758bf1039ded248ea3226bea3327c69e624868a2a0839202349a3c9038cdd63748c6608040d32b8816a04a40c7031877e1e1875652040c7071949a1d89471022d23a4808436038406728a807e201405b01691ba78a91c237891bd016c07e46b404f009a4520f34013016809201380127f480065b285165af405b02f96b65b2853a5af404f02480aa5b3404701388be07280461469c1e1a39c31011c04e0229911009ceda019805a02b80c60b7a02e0658046009a21a22c8eda00a8bca08c40c70098eda0658112066408b013838a1a39901011de32011406731b805a02b80c6034806a15c87be05c8bca2ec80e618e8d8a0198d5602298a9034cc6e02b8fc602b8c6e07388ba02b805a000815e29486ae06587ca03440c731b80c606d415f05788da15485466c3415f639990614e98a9031cbc22f2a21a4c2800601a87be3e18416057402700981f20098c6e02b81722f2805a0544027231802601681e1009c00602b827e00985d609689da2308842869402702b800609f80260b788460d09e36633405b02b805a0a488c5016c0067f480b601aa4524c2825e01687be15c8f85016c00602da4524c282aa0b79fd201a80c60169e3219f40c702d82de91480064c2825e7f4806a2f089e6031a1b22b9820a1f888b2023420b02d87b60a488c107bcc6e3f1419707b820a06594064e3805655f419708281ee4e3821208281ee55fa3226be9f1a798819655d8caa20881e67f58109084c20a07b83e9082c06a886403378c8031049cd7672c8125065c1965499e2a16941ef01f8dea4e541df21d823106fc8a200041932df81bd01bcab201b412735a8125045c19204540eb03a8029074c20a36841bf0828679054c1be054854628641bf0549a8e1549a2d05dd3c201595f5043c0be0018bd2043405f35c805d048d5b24e794120d58e723e49f9a56b4023008a451032d24e01591d5022c1de08b406714f81dd010c08a78c804202b939e01995a9022c0ae01095520fb404302b870e378808a4f08056019804257a83320b3a0f63eb82120dca2f62088ce28ef408b02b8de22a595d21c393c201989d257a406702b8066) (ReplayFast.packedGroup 6 0x889da013c06a013402300b9ea201681e600c9e3210d837a3a08f1e8cf8042008800665ba15e6dd406f78c803e273804e01889de003404b00b8049017c02e006404b017804901acde65854067244817900ac02e00a405f378804500bc86a00b9dfe03a9f1a3328d6a00b8cbe0648206074401703e9e32005402b3788029005c016019403b0058039016c0168f040570059175014c0160ee404f00595e5012c01650b40470059429010c01657d403f00595b100dc01600a816e37b90d1002c01600282e100ac01601c801600a817650b402b005804200f9ea255181e601192524f089e62788036003802a2c08a963eea1dd010c016011925201089d60034043005804a50b9ea255193c20108035012c01605d40470059ea2551817650b93c200d804627480167a8954605d942e07680364f0803e290804a277802a39080861708109012c0167a895464f0817650b8036011c00e010ca961049e3256d403f00593d601f95e900dc016041402b005815d003c0427a8801654d802a003803e78c95a620c8de25748016003803e00a93ae45880361b992f1010cdea00ac01600a95cd00dc21600b4033005861d003c016003402f03c803200b819500ccac22ac8a8235a819678ca3fe8c89afa000803200582ed00cc01600c95e254fa3265094033005880249e8d222c9402f1fb800100ac07e4f1400700181bd008c006060401f001a1a1005c00688640134049949003d5ce01593ad002c0260ed801e91482d6004800a2678982326816608c82a21f38015002c006007800a0a580260ed802221c8226026800d008c006914800a01fa2622738a2a653995602a85560249939007c00600983b603180260ed8022007a26d008c006032401f35d8d7a00183b6008801e031823607b40270018285008c0060f483da037401f00183b605440170ed8006148400f00183b603640030008007008800e2f2800600a823202d810e09e9fd2020806a1ed8045003c00e00580360959cc5005c05202b801600b80c2007886a7988822038401f01480ae005802e01e80c20cc8006008800e53a8cf632a82e678c8cd200e809e0b38832079837e0e78e8657389de3e0a002434401701480ae005886a007401701480ae005801f0638041005c05202b83b2001800e01aa3226be801e27889de04e820e26d815a04b80164d683c264d401f01480ae79883b2001802200381a2020802a01aa0ce1ed812e01b83c20ac80a6665400f01480ae007807e0038dea030400f8ff800d007c00e7988876003805202b9e622089afa8c88d6a21a801e00980e200b402701480ae00881a2003886a35aa3226be9e622089f1a32a801e0ec802600c820e05f91ed00cc05202b800e6be886a8c89e622089f1a32a8d6a007802650889e6278803e1b1941d009cb0202b806a1f9833240692ca4bd81e67f58375007d3be4c8937203b927a0798a9e2b2400f003861200d400f003805202b9e320b9812e33d8cd27fd8022068801e27989e200990d1007c06a0ed818a016400f008800600384be8db801e051a29a853400f008800600380ba048400f01480ae003804e0128031013c0222ef800600a823201480ae020812e7fb87b608a823a013a3c1003c02201480ae0f8806a1f9800e0b8819a7188089003c05202b805e06380222ef81a202080060238db210a8466003804b00180220238db22ef802a08c87b6012408f0088bbe01480ae020800600a80b21ed823a37380d20ad8861017c0222ef805202b887602c405302f8022043808201a8006014824a2d7805e0289e3272c405f0088052001828e07a82521e24053008810e020806a017805277a8006008828a2d7a3121f0867e21f82a9022c0ae0b8807e05c404f03982f500dc0820019e522cc8ace21d9ea2023402705c8de200b803a02795ce358883207d402300980f6013802200d808a02d80ae03540f7022802600880b602b806a1af9e6200d80d71879ff678c80f6179408f8258cd21fa404f0018d6a07040270138022009803602d808209c84da02b800671f861e7fd9e3211585e5013c04e022c022009803600880b67fd8cf678c87d1013c022009803601380067b180b602b80820bf9ff62cc8ace3348089013c022009803604f80b602b80060ed847671f9ff627f4027001802202b9e6221a802a01a87b621d83b2023806e0ac4023008802602080be4c2804d008c02621a8082001802a035802280b8d4e0f3a02a0a78b1a02f930a002821a02080062129e2678c81261f84023009808202f930a00880fe02f40d702f8b5e03540270098102001825e76c89e20a5402702f81020448992009411302f8102020806a001872207e8512230868e67e9e26094829682540330018031040c0be02083ce00980ff32680d5038c07e01a91064bf40d7001802a2128231025cafa0d98b31020c08202b8101020c0be0208026001802a1ee8c9a0384083020810e025811a21a800600a806a1ef87ba1f181120ac89f60358a222ac8d36))) (q (ReplayFast.packedGroup 3 0x6ed9b962238776010400f00b800a00c9ea20169e3210d8039002c02e006800678c9ea2015804a00982da077400700b9ea20169e3200e88320b3800601780422768d62008804d001c02e006802e78c803a7a8805a0059f7e39f8f6e07680060b380023718dc20da8042002820e01380620038c4a004805201b80362559e7a20b8975002c02e0159e327a8800600282da0458221008c02e7a8805a07989e60038aa201989e200d400700b80327a8805a78c803a20c802200581da7df80063a18d5e3b78076373403b052803d001df7e3a08f1e8cf9d020018041008de3200b803a) (ReplayFast.packedGroup 1 0xa802e001800205a8045000c0260d0801e21d82320339e32025800e00b800a00c8002370803a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  intro h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u125 := (R u127 (R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109) 127)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25186 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 54 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z921,(zp true [14,25,26] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u62 Z1538 62),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z165,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z165,Z165⟩,⟨(R u93 Z1077 93),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1779,(zp false [5,24,57] [] 0 0 (by decide)),Z1779,Z1779⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z347,(zp true [7,19,31] [] 0 0 (by decide)),Z347,Z347⟩,⟨Z1191,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1191,Z1191⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [11,31,59] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1356 u92 92),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [7,31] [16] 1 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z959,(zp true [19,21,31] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u93 Z1600 93),(zp false [3,29,54] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u120 Z2671 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z194,(zp true [25,59] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1108,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1108,Z1108⟩,⟨(R u104 Z1876 104),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u104 Z386 104),(zp true [7,31,37] [] 0 0 (by decide)),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1222,(zp false [3,30] [40] 1 0 (by decide)),Z1222,Z1222⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1407 u92 92),(zp false [20,30] [40] 1 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z996,(zp true [19,26,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u127 Z1618 127),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2734,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z249,(zp true [31,59] [32] 0 1 (by decide)),Z249,Z249⟩,⟨Z1140,(zp true [25,31,59] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1979,(zp false [6,29,33] [] 0 0 (by decide)),Z1979,Z1979⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z478,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z478,Z478⟩,⟨Z1307,(zp false [9,17] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨Z2242,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 14 2 (by decide))⟩,⟨⟨Z758,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z758,Z758⟩,⟨Z1425,(zp false [24,53] [40] 1 0 (by decide)),Z1425,Z1425⟩,⟨bk113.1.1.1.1.1,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1025,(zp true [21,22,31] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp false [5,18,57] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z296,(zp true [7,11,59] [] 0 0 (by decide)),Z296,Z296⟩,⟨Z1157,(zp true [26,41,59] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2038,(zp false [9,17,29] [] 0 0 (by decide)),Z2038,Z2038⟩,(R u64 (R u62 (zu 61 0 [63,53,29] (by decide)) 62) 64)⟩,⟨⟨Z512,(zp true [11,21,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1325,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1325,Z1325⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u93 Z1498 93),(zp false [29,54] [40] 1 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 47 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 9 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z925,(zp true [14,26,31] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u93 Z1547 93),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2650 u56 56),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z177,(zp true [22,26] [32] 0 0 (by decide)),Z177,Z177⟩,⟨Z1096,(zp true [21,38,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u62 (zu 57 0 [56,61,41] (by decide)) 62)⟩,⟨⟨Z351,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z351,Z351⟩,⟨(R Z1196 u88 88),(zp true [38,41,59] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,(zp false [9,29,33] [] 0 0 (by decide)),Z2177,Z2177⟩,(m.conC 11 (by decide))⟩,⟨⟨Z602,(zp true [11,41,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1361,(zp false [18,29] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk45.2.1.2.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z983,(zp true [19,22,31] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1604,(zp false [5,9,17] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨Z2678,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1112,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1112,Z1112⟩,⟨Z1887,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u104 Z394 104),(zp true [7,31,59] [] 0 0 (by decide)),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1226 u56 56),(zp false [5,29] [40] 1 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2225 43),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1411 u92 92),(zp false [20,54] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2505 49),(zp false [17,29,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1000,(zp true [19,31,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1630,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1630,Z1630⟩,⟨(R u120 Z2764 120),(zp false [29,30,54] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z267,(zp true [37,59] [32] 0 1 (by decide)),Z267,Z267⟩,⟨(R Z1144 u88 88),(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1985 104),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z485,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z485,Z485⟩,⟨Z1311,(zp false [9,24] [40] 1 0 (by decide)),Z1311,Z1311⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z775 u111 111),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1429,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1429,Z1429⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1038 u88 88),(zp true [21,25,37] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,20,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R u127 (R u120 (zu 54 1 [55,62,38] (by decide)) 120) 127)⟩,⟨⟨Z300,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z300,Z300⟩,⟨Z1161,(zp true [31,35,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,25,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1338,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1338,Z1338⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 20 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R u93 Z1514 93) u125 125),(zp false [51,57] [40] 1 0 (by decide)),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 48 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 57 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z931,(zp true [14,31,38] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1572,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1572,Z1572⟩,⟨(R Z2654 u56 56),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z186,(zp true [22,35] [32] 0 1 (by decide)),Z186,Z186⟩,⟨Z1100,(zp true [22,25,31] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1837,(zp false [5,29,54] [] 0 0 (by decide)),Z1837,Z1837⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩,⟨⟨Z356,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z356,Z356⟩,⟨Z1202,(zp false [3,9] [40] 1 0 (by decide)),Z1202,Z1202⟩,⟨Z2200,(zp false [9,53,57] [] 0 0 (by decide)),Z2200,Z2200⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1371,(zp false [18,51] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z988,(zp true [19,25,38] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u93 Z1609 93),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk49.2.2.1.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [31,35] [16] 1 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1126,(zp true [25,26,31] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,41,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1275 u29 29),(zp false [6,20] [40] 1 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z696,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z696,Z696⟩,⟨Z1417,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1417,Z1417⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,19] [16] 1 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1004,(zp true [19,35,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u64 Z1638 64),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u120 Z2776 120),(zp false [29,51,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z273,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z273,Z273⟩,⟨Z1149,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1149,Z1149⟩,⟨Z1994,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1994,Z1994⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z501,(zp true [11,19,35] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1317,(zp false [9,33] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z811,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨Z1433,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1433,Z1433⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨Z148,(zp true [19,31] [32] 0 1 (by decide)),Z148,Z148⟩,⟨(R Z1063 u29 29),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1754,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z1754,Z1754⟩,(R u127 (zu 54 1 [62,38,22] (by decide)) 127)⟩,⟨⟨Z310,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z310,Z310⟩,⟨Z1167,(zp true [31,38,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u120 (R u104 Z2091 104) 120),(zp false [9,20,57] [] 0 0 (by decide)),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,25,59] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1342,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1342,Z1342⟩,⟨bk109.1.2.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 22 4 (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z883,Z883⟩,⟨(R (R u93 Z1518 93) u125 125),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z936,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1589,(zp false [3,29,30] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u120 Z2665 120),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z190,(zp true [25,31] [16] 1 0 (by decide)),Z190,Z190⟩,⟨Z1104,(zp true [22,26,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1862 u40 40),(zp false [5,53,57] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z380,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z380,Z380⟩,⟨Z1207,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1207,Z1207⟩,⟨Z2204,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(zb 5 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1385,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1385,Z1385⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z992,(zp true [19,26,31] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u127 (R u93 Z1613 93) 127),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u127 (R u93 Z1613 93) 127),(R u127 (R u93 Z1613 93) 127)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [31,38] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1130,(zp true [25,31,35] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1962,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z1962,Z1962⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z466,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z466,Z466⟩,⟨(R u93 Z1281 93),(zp false [6,30] [40] 1 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1421,(zp false [24,29] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,20,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [14,26] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1008,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1008,Z1008⟩,⟨Z1654,(zp false [5,17,30] [] 0 0 (by decide)),Z1654,Z1654⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z289,(zp true [7,11,19] [] 0 0 (by decide)),Z289,Z289⟩,⟨Z1153,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1153,Z1153⟩,⟨(R Z2020 u40 40),(zp false [9,17,20] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z508 u78 78),(zp true [11,21,25] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1321,(zp false [9,57] [40] 1 0 (by decide)),Z1321,Z1321⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1439,(zp false [29,51] [40] 1 0 (by decide)),Z1439,Z1439⟩,⟨bk113.1.2.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [19,59] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R u93 Z1070 93),(zp true [21,31,38] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1771,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z1771,Z1771⟩,(R u120 (R u104 (zu 55 1 [53,51,39] (by decide)) 104) 120)⟩,⟨⟨Z331,(zp true [7,14,37] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1187,(zp true [31,41,59] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 0 0 (by decide))⟩,⟨⟨Z565,(zp true [11,31,35] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1352,(zp false [17,53] [40] 1 0 (by decide)),Z1352,Z1352⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(zp false [17,20,24] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,(zb 23 3 (by decide))⟩,⟨⟨Z906,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z906,Z906⟩,⟨Z1533,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1533,Z1533⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 53 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 54 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z922,(zp true [14,25,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u62 Z1539 62),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨Z2626,(zp false [20,51,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z166,(zp true [21,59] [16] 1 0 (by decide)),Z166,Z166⟩,⟨(R u93 Z1082 93),(zp true [21,37,41] [] 0 0 (by decide)),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1780,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1780,Z1780⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z348,(zp true [7,19,37] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1192,(zp true [37,41,59] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2155,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1357 u92 92),(zp false [18,24] [40] 1 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.2.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z960,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z960,Z960⟩,⟨(R u93 Z1601 93),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u120 Z2672 120),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [26,31] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1109,(zp true [22,31,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1878,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1878,Z1878⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R u104 Z388 104),(zp true [7,31,38] [] 0 0 (by decide)),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1223 u56 56),(zp false [3,53] [40] 1 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1408 u92 92),(zp false [20,33] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z997,(zp true [19,31,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1625,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z1625,Z1625⟩,⟨(R u62 Z2754 62),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z261,(zp true [35,37] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1141,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1141,Z1141⟩,⟨(R u104 Z1981 104),(zp false [6,29,51] [] 0 0 (by decide)),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z480,(zp true [11,14,25] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1308,(zp false [9,18] [40] 1 0 (by decide)),Z1308,Z1308⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1426,(zp false [24,54] [40] 1 0 (by decide)),Z1426,Z1426⟩,⟨(R u113 Z2521 113),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1031,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1031,Z1031⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨(R Z297 u78 78),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1158,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1158,Z1158⟩,⟨(R Z2048 u111 111),(zp false [9,17,53] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u64 (R u62 (zu 61 0 [63,45,29] (by decide)) 62) 64)⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,22,25] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1326,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1326,Z1326⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u93 Z1500 93),(zp false [29,57] [40] 1 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 48 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 57 0 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z926,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z926,Z926⟩,⟨(R u93 Z1550 93),(zp false [3,18,29] [] 0 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2651 u56 56),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z179,(zp true [22,26] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1097,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1097,Z1097⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,29,33] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨Z352,(zp true [7,21,59] [] 0 0 (by decide)),Z352,Z352⟩,⟨(R Z1197 u88 88),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,(zp false [9,29,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(zb 3 0 (by decide))⟩,⟨⟨Z606,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z606,Z606⟩,⟨Z1362,(zp false [18,29] [46] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,25] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(zp true [19,22,37] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u127 Z1605 127),(zp false [5,9,20] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2681,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [26,59] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1113,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1113,Z1113⟩,⟨bk45.1.1.2.2.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u104 Z397 104),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1227 u56 56),(zp false [6,9] [40] 1 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 9 5 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,(zp false [20,57] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk113.1.1.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1001,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨(R u64 Z1632 64),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2770,(zp false [29,33,51] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z268,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z268,Z268⟩,⟨(R Z1145 u88 88),(zp true [25,38,59] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z495,(zp true [11,19,25] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1313,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1313,Z1313⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1430,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1430,Z1430⟩,⟨bk49.1.2.1.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [19,25] [32] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [21,25,41] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,20,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R u127 (R u120 (zu 54 1 [55,62,22] (by decide)) 120) 127)⟩,⟨⟨Z307,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z307,Z307⟩,⟨Z1164,(zp true [31,37,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u104 Z2082 104),(zp false [9,20,24] [] 0 0 (by decide)),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,25,35] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1339,(zp false [17,18] [40] 1 0 (by decide)),Z1339,Z1339⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [53,54] [40] 1 0 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 57 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z932,(zp true [14,31,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1577,(zp false [3,24,29] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u120 Z2659 120),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z187,(zp true [22,37] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1101,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1101,Z1101⟩,⟨Z1841,(zp false [5,29,57] [] 0 0 (by decide)),Z1841,Z1841⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z359,(zp true [7,22,59] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1203,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1203,Z1203⟩,⟨Z2201,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1378,(zp false [18,53] [40] 1 0 (by decide)),Z1378,Z1378⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z989,(zp true [19,25,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u93 Z1610 93),(zp false [5,9,53] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.2.2.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1127,(zp true [25,26,37] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,18,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1276 u29 29),(zp false [6,24] [40] 1 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1418,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1418,Z1418⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [14,19] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1005,(zp true [19,37,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u64 Z1640 64),(zp false [5,17,24] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2785 u126 126),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z276,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z276,Z276⟩,⟨Z1150,(zp true [26,31,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1996,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z505,(zp true [11,19,37] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1318,(zp false [9,51] [40] 1 0 (by decide)),Z1318,Z1318⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z820,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨Z1434,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1434,Z1434⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z149,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),Z149,Z149⟩,⟨Z1065,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1065,Z1065⟩,⟨Z1755,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1755,Z1755⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z320,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z320,Z320⟩,⟨Z1173,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1173,Z1173⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1343,(zp false [17,29] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk109.1.2.2.1.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z894,(zp true [14,19,31] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1519,(zp false [3,5,29] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z941,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z941,Z941⟩,⟨(R (R Z1594 u29 29) u63 63),(zp false [3,29,33] [] 0 0 (by decide)),(R (R Z1594 u29 29) u63 63),(R (R Z1594 u29 29) u63 63)⟩,⟨(R u120 Z2666 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z191,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z191,Z191⟩,⟨Z1105,(zp true [22,31,35] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1867,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z1867,Z1867⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z381,(zp true [7,25,59] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1209,(zp false [3,24] [40] 1 0 (by decide)),Z1209,Z1209⟩,⟨Z2205,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z2205,Z2205⟩,(zb 5 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1397,(zp false [20,24] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z993,(zp true [19,26,37] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u127 (R u93 Z1614 93) 127),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u127 (R u93 Z1614 93) 127),(R u127 (R u93 Z1614 93) 127)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1131,(zp true [25,31,38] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨(R Z1964 u40 40),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨Z471,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨(R u93 Z1286 93),(zp false [6,53] [40] 1 0 (by decide)),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1422,(zp false [24,30] [40] 1 0 (by decide)),Z1422,Z1422⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,31] [16] 1 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1009,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1009,Z1009⟩,⟨(R (R Z1672 u88 88) u92 92),(zp false [5,17,53] [] 0 0 (by decide)),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z292,(zp true [7,11,21] [] 0 0 (by decide)),Z292,Z292⟩,⟨Z1154,(zp true [26,31,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R Z2021 u40 40),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u64 (R u62 (zu 61 0 [60,63,53] (by decide)) 62) 64)⟩,⟨⟨Z509,(zp true [11,21,26] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1322,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1322,Z1322⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u93 Z1493 93),(zp false [29,53] [40] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,30,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [21,31] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1071,(zp true [21,31,41] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1774,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z1774,Z1774⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z334,(zp true [7,14,59] [] 0 0 (by decide)),Z334,Z334⟩,⟨Z1188,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.conC 0 (by decide))⟩,⟨⟨Z573,(zp true [11,31,38] [] 0 0 (by decide)),Z573,Z573⟩,⟨Z1353,(zp false [17,54] [40] 1 0 (by decide)),Z1353,Z1353⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨Z907,(zp true [14,21,59] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u62 Z1535 62),(zp false [3,9,29] [] 0 0 (by decide)),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨bk113.2.1.2.1.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z923,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z923,Z923⟩,⟨(R Z1540 u29 29),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨Z2628,(zp false [20,53,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z167,(zp true [21,59] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1091,(zp true [21,37,59] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1781,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z1781,Z1781⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u125 125)⟩,⟨⟨Z349,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z349,Z349⟩,⟨Z1193,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z2172,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2172,Z2172⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z591 u16 16),(zp true [11,37,41] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1359 u92 92),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [7,59] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z967,(zp true [19,21,59] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u127 (R u93 Z1602 93) 127),(zp false [5,6,29] [] 0 0 (by decide)),(R u127 (R u93 Z1602 93) 127),(R u127 (R u93 Z1602 93) 127)⟩,⟨(R u120 Z2673 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zp true [26,31] [32] 0 1 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1110,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1110,Z1110⟩,⟨Z1879,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1879,Z1879⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z390,(zp true [7,31,41] [] 0 0 (by decide)),Z390,Z390⟩,⟨(R Z1224 u56 56),(zp false [3,54] [40] 1 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1409 u92 92),(zp false [20,51] [40] 1 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z998,(zp true [19,31,37] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1627,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1627,Z1627⟩,⟨(R Z2757 u56 56),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z262,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z262,Z262⟩,⟨(R Z1142 u88 88),(zp true [25,37,41] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1982 104),(zp false [6,29,53] [] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z483,(zp true [11,14,26] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1309,(zp false [9,20] [40] 1 0 (by decide)),Z1309,Z1309⟩,⟨bk43.2.1.2.1.2.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1427,(zp false [24,57] [40] 1 0 (by decide)),Z1427,Z1427⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [21,22,59] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,20,24] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(R u127 (R u120 (zu 54 1 [55,50,62] (by decide)) 120) 127)⟩,⟨⟨(R Z298 u78 78),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1159,(zp true [31,35,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u104 Z2076 104),(zp false [9,17,57] [] 0 0 (by decide)),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,22,31] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1327,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1327,Z1327⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u93 Z1503 93),(zp false [30,53] [40] 1 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 48 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 57 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(zp true [14,31,35] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1556,(zp false [3,20,29] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨Z2652,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z181,(zp true [22,31] [16] 1 0 (by decide)),Z181,Z181⟩,⟨Z1098,(zp true [21,41,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u62 (zu 57 0 [59,61,25] (by decide)) 62)⟩,⟨⟨Z353,(zp true [7,22,31] [] 0 0 (by decide)),Z353,Z353⟩,⟨(R Z1198 u88 88),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,(zp false [9,29,57] [] 0 0 (by decide)),Z2180,Z2180⟩,(zb 3 2 (by decide))⟩,⟨⟨Z609,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1364,(zp false [18,30] [40] 1 0 (by decide)),Z1364,Z1364⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [11,26] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z985,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z985,Z985⟩,⟨(R u127 Z1607 127),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [26,59] [32] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1114,(zp true [22,41,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z400 u88 88),(zp true [7,37,59] [] 0 0 (by decide)),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1254,(zp false [6,17] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z1415,Z1415⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1002,(zp true [19,31,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u64 Z1634 64),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2772 120),(zp false [29,33,53] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z270,(zp true [38,59] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R Z1147 u88 88),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1988,Z1988⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z499,(zp true [11,19,26] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1315,(zp false [9,29] [40] 1 0 (by decide)),Z1315,Z1315⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z808,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1431,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1431,Z1431⟩,⟨bk49.1.2.2.2.1,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [19,26] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1731,(zp false [5,20,53] [] 0 0 (by decide)),Z1731,Z1731⟩,(R u127 (zu 54 1 [52,62,22] (by decide)) 127)⟩,⟨⟨Z308,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z308,Z308⟩,⟨Z1165,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1165,Z1165⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,25,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1340,(zp false [17,20] [40] 1 0 (by decide)),Z1340,Z1340⟩,⟨(R u45 Z2312 45),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 22 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u93 Z1516 93) u125 125),(zp false [53,57] [40] 1 0 (by decide)),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨Z2575,(zp false [20,24,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z933,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z933,Z933⟩,⟨Z1578,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1578,Z1578⟩,⟨(R u120 Z2661 120),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z188,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z188,Z188⟩,⟨Z1102,(zp true [22,25,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1852,(zp false [5,30,53] [] 0 0 (by decide)),Z1852,Z1852⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z365,(zp true [7,25,31] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1204,(zp false [3,18] [40] 1 0 (by decide)),Z1204,Z1204⟩,⟨Z2202,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(zb 5 1 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1381,(zp false [18,54] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z990,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z990,Z990⟩,⟨(R u127 (R u93 Z1611 93) 127),(zp false [5,9,57] [] 0 0 (by decide)),(R u127 (R u93 Z1611 93) 127),(R u127 (R u93 Z1611 93) 127)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1128,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1128,Z1128⟩,⟨Z1939,(zp false [6,20,29] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z459,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1278,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1278,Z1278⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 13 0 (by decide))⟩,⟨⟨Z724,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1419,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z1419,Z1419⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1006,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1006,Z1006⟩,⟨(R u64 Z1643 64),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2787,(zp false [29,53,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z283,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z283,Z283⟩,⟨Z1151,(zp true [26,31,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z2017 u40 40),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R Z506 u78 78),(zp true [11,19,41] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1319,(zp false [9,53] [40] 1 0 (by decide)),Z1319,Z1319⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1435,(zp false [29,30] [40] 1 0 (by decide)),Z1435,Z1435⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z151,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z151,Z151⟩,⟨(R Z1067 u29 29),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1756,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z1756,Z1756⟩,(R u120 (R u104 (zu 55 1 [54,53,39] (by decide)) 104) 120)⟩,⟨⟨Z321,(zp true [7,14,22] [] 0 0 (by decide)),Z321,Z321⟩,⟨Z1185,(zp true [31,38,59] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R (R u104 Z2097 104) u112 112),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,26,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1350,(zp false [17,30] [40] 1 0 (by decide)),Z1350,Z1350⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨Z904,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z904,Z904⟩,⟨Z1531,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1531,Z1531⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 7 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z957,(zp true [14,41,59] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R (R Z1596 u29 29) u63 63),(zp false [3,29,51] [] 0 0 (by decide)),(R (R Z1596 u29 29) u63 63),(R (R Z1596 u29 29) u63 63)⟩,⟨(R u120 Z2667 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z192,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z192,Z192⟩,⟨Z1106,(zp true [22,31,38] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u104 Z1870 104),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u104 Z383 104),(zp true [7,26,31] [] 0 0 (by decide)),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1215,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1215,Z1215⟩,⟨Z2206,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(zb 6 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1400,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1400,Z1400⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 30 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z994,(zp true [19,26,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u127 Z1616 127),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z244,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z244,Z244⟩,⟨Z1138,(zp true [25,31,41] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨(R Z1967 u40 40),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨Z472,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨(R u93 Z1287 93),(zp false [6,54] [40] 1 0 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1423,(zp false [24,33] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1018,(zp true [19,41,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp false [5,17,57] [] 0 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨(R Z294 u78 78),(zp true [7,11,31] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1155,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1155,Z1155⟩,⟨Z2022,(zp false [9,17,24] [] 0 0 (by decide)),Z2022,Z2022⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩,⟨⟨(R Z510 u78 78),(zp true [11,21,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1323,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1323,Z1323⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨(R Z828 u112 112),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u93 Z1494 93),(zp false [29,53] [40] 1 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,30,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [21,31] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1072,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z1072,Z1072⟩,⟨Z1777,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1777,Z1777⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z335,(zp true [7,19,22] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1189,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zb 0 2 (by decide))⟩,⟨⟨Z579,(zp true [11,31,41] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R Z1354 u92 92),(zp false [17,57] [40] 1 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.2.2.1.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z908,(zp true [14,22,31] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1536,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1536,Z1536⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 54 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z924,(zp true [14,25,59] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u93 Z1546 93),(zp false [3,17,29] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2649 u56 56),(zp false [20,54,57] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z173,(zp true [22,26] [16] 1 0 (by decide)),Z173,Z173⟩,⟨Z1095,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1095,Z1095⟩,⟨Z1782,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z1782,Z1782⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z350,(zp true [7,19,59] [] 0 0 (by decide)),Z350,Z350⟩,⟨Z1194,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1194,Z1194⟩,⟨Z2175,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,(m.conC 10 (by decide))⟩,⟨⟨Z596,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z596,Z596⟩,⟨Z1360,(zp false [18,29] [40] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 24 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z979,(zp true [19,22,26] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1603,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1603,Z1603⟩,⟨Z2674,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2674,Z2674⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1111,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1111,Z1111⟩,⟨(R u104 Z1882 104),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R u104 Z392 104),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1225 u56 56),(zp false [5,20] [40] 1 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 9 2 (by decide))⟩,⟨⟨Z688,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z688,Z688⟩,⟨(R Z1410 u92 92),(zp false [20,53] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk49.1.2.1.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z999,(zp true [19,31,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u64 Z1629 64),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2763 120),(zp false [29,30,53] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z263,(zp true [35,59] [32] 0 1 (by decide)),Z263,Z263⟩,⟨(R Z1143 u88 88),(zp true [25,37,59] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1984 104),(zp false [6,29,54] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z484,(zp true [11,14,31] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1310,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1310,Z1310⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R Z774 u111 111),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1428,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1428,Z1428⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [21,25,31] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨(R Z299 u78 78),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1160,Z1160⟩,⟨(R u120 (R u104 Z2078 104) 120),(zp false [9,18,29] [] 0 0 (by decide)),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,25,26] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1333,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1333,Z1333⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 20 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u93 Z1506 93),(zp false [51,54] [40] 1 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk113.2.1.1.1.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 48 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 57 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z930,(zp true [14,31,37] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R Z2653 u56 56),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z184,(zp true [22,31] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1099,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1099,Z1099⟩,⟨Z1833,(zp false [5,29,53] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z354,(zp true [7,22,37] [] 0 0 (by decide)),Z354,Z354⟩,⟨(R Z1199 u88 88),(zp false [20] [40,46] 1 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2193,(zp false [9,30,57] [] 0 0 (by decide)),Z2193,Z2193⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1365,(zp false [18,33] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [11,31] [16] 1 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z986,(zp true [19,22,59] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u127 Z1608 127),(zp false [5,9,24] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1115,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1115,Z1115⟩,⟨bk109.1.1.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1270,(zp false [6,18] [40] 1 0 (by decide)),Z1270,Z1270⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1416,Z1416⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1003,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1003,Z1003⟩,⟨Z1636,(zp false [5,17,20] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u120 Z2773 120),(zp false [29,33,54] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z272,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z272,Z272⟩,⟨Z1148,(zp true [25,41,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1989,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z500,(zp true [11,19,31] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1316,(zp false [9,30] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 17 3 (by decide))⟩,⟨⟨Z809,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨Z1432,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1432,Z1432⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [19,31] [16] 1 0 (by decide)),Z141,Z141⟩,⟨Z1042,(zp true [21,25,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1742,(zp false [5,20,57] [] 0 0 (by decide)),Z1742,Z1742⟩,(R u127 (zu 54 1 [50,62,22] (by decide)) 127)⟩,⟨⟨Z309,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z309,Z309⟩,⟨Z1166,(zp true [31,37,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u120 (R u104 Z2087 104) 120),(zp false [9,20,53] [] 0 0 (by decide)),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1341,(zp false [17,24] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R u93 Z1517 93) u125 125),(zp false [54,57] [40] 1 0 (by decide)),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 51 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 8 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z934,(zp true [14,31,59] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1580,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z1580,Z1580⟩,⟨Z2663,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z189,(zp true [22,59] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1103,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1103,Z1103⟩,⟨Z1853,(zp false [5,51,57] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zp true [7,25,37] [] 0 0 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1206,(zp false [3,20] [40] 1 0 (by decide)),Z1206,Z1206⟩,⟨Z2203,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z2203,Z2203⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1382,(zp false [18,57] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨(R (R Z2457 u16 16) u40 40),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z991,(zp true [19,25,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u93 Z1612 93),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.2.2.1.1.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [31,38] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1129,(zp true [25,26,59] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1943,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1943,Z1943⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z463,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z463,Z463⟩,⟨(R Z1279 u29 29),(zp false [6,29] [40] 1 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1420,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1420,Z1420⟩,⟨bk113.1.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [14,26] [16] 1 0 (by decide)),Z87,Z87⟩,⟨Z1007,(zp true [19,37,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R Z1646 u16 16),(zp false [5,17,29] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z285,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z285,Z285⟩,⟨Z1152,(zp true [26,31,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z2018 u40 40),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z507 u78 78),(zp true [11,19,59] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1320,(zp false [9,54] [40] 1 0 (by decide)),Z1320,Z1320⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1437,(zp false [29,33] [40] 1 0 (by decide)),Z1437,Z1437⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [19,59] [16] 1 0 (by decide)),Z158,Z158⟩,⟨(R Z1068 u29 29),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1768,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z1768,Z1768⟩,(R u120 (R u104 (zu 55 1 [54,51,39] (by decide)) 104) 120)⟩,⟨⟨Z328,(zp true [7,14,31] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1186,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z2102,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2102,Z2102⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z559,(zp true [11,26,59] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1351,(zp false [17,51] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z905,(zp true [14,21,31] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u62 Z1532 62),(zp false [3,6,29] [] 0 0 (by decide)),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨bk113.2.1.2.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 6 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z958,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z958,Z958⟩,⟨(R u93 Z1599 93),(zp false [3,29,53] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2669,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z193,(zp true [25,59] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1107,(zp true [22,31,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u104 Z1875 104),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z384,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z384,Z384⟩,⟨Z1218,(zp false [3,29] [40] 1 0 (by decide)),Z1218,Z1218⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 7 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1403,(zp false [20,29] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z995,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z995,Z995⟩,⟨(R u127 Z1617 127),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R Z2731 u125 125),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z247,(zp true [31,59] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1139,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),Z1139,Z1139⟩,⟨(R u104 Z1973 104),(zp false [6,29,30] [] 0 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨Z475,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1304,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1304,Z1304⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 14 1 (by decide))⟩,⟨⟨Z750,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1424,(zp false [24,51] [40] 1 0 (by decide)),Z1424,Z1424⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1019,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [5,18,29] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u127 (R u120 (zu 54 1 [55,52,62] (by decide)) 120) 127)⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1156,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1156,Z1156⟩,⟨(R u104 Z2032 104),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1324,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),Z1324,Z1324⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u93 Z1497 93),(zp false [29,53] [46] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,54,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z164,Z164⟩,⟨(R u93 Z1076 93),(zp true [21,31,59] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1778,(zp false [5,24,53] [] 0 0 (by decide)),Z1778,Z1778⟩,bk49.2.2.2.1.1⟩,⟨⟨Z336,(zp true [7,19,25] [] 0 0 (by decide)),Z336,Z336⟩,⟨Z1190,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1190,Z1190⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,24,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1355 u92 92),(zp false [18,20] [40] 1 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [17,20,30] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 24 1 (by decide))⟩,⟨⟨Z920,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z920,Z920⟩,⟨(R u62 Z1537 62),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 54 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
