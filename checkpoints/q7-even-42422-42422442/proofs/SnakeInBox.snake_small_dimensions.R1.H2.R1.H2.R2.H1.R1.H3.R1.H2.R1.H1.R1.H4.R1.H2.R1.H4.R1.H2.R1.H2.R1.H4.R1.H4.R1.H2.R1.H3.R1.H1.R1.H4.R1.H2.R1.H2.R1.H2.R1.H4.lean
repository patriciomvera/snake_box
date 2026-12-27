import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s30539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 12550774955) (lf 8855256905078282829868) (lf 12550774955) (lf 12550774955)) (node (lf 5302198343) (lf 747685508200841224) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 855781796473192498) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489029) (lf 819744752982736926) (lf 5167489029) (lf 5167489029)) (node (lf 3288703017) (lf 954863184882860086) (lf 3288703017) (lf 3288703017)) (node (lf 1062970472298815690) (lf 1153029265873731592) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994217999302828) (lf 8560145024297365651492) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12416458901) (lf 1008911876090257472) (lf 12416458901) (lf 12416458901)) (node (lf 100617327796375) (lf 9371873840927309676616) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 936845484885409804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1153022671488221232) (lf 16443662515) (lf 16443662515))) (node (node (lf 774711505958748292) (lf 7379562407478526738462) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575611) (lf 950356289404665892) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 1153051256509267982) (lf 14832804045) (lf 14832804045)) (node (lf 9445881518900173848766) (lf 8781695128555888640080) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 8855301941074556616748) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877828) (lf 6789140484234552836104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 1062957274937262148) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435940877) (lf 107213659013160) (lf 5435940877) (lf 5435940877)) (node (lf 132504104607917) (lf 900822188377571386) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125265038) (lf 792711602964119564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 6789194543922755797030) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579283) (lf 1008918479804039244) (lf 10671579283) (lf 10671579283)) (node (lf 12953526455) (lf 9371900865823608832078) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 1071961172301299724) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 8781713125362212110384) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503515783) (lf 1008893186271871006) (lf 15503515783) (lf 15503515783)) (node (lf 17114325175) (lf 1004403883784994864) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 8560081965106489327636) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765))) (node (node (node (lf 882795696851320965) (lf 3244397) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 130304007577765) (lf 8855392013067104190508) (lf 130304007577765) (lf 130304007577765)) (node (lf 936859236700815496) (lf 6494019600652427411464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742763) (lf 6789149506826970382372) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 3825623061) (lf 9372026955618059157562) (lf 3825623061) (lf 3825623061)) (node (lf 62128917192781) (lf 127554087092236) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 8781695105466144456742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 102816351084699) (lf 950356287525617672) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 792721504877281294) (lf 761931) (lf 761931)) (node (lf 140753999036600) (lf 8707718987882426777656) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 31338833158153) (lf 8264961092519480180776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231119024) (lf 950373883738456132) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892547) (lf 747687708834709540) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 12819194023) (lf 7379562420672666271798) (lf 12819194023) (lf 12819194023)) (node (lf 59928820162629) (lf 6789203534629336137736) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 7010555471708161441828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237139) (lf 918841538850160698) (lf 1237139) (lf 1237139)) (node (lf 958485) (lf 8265069192104676802624) (lf 958485) (lf 958485)) (node (lf 132506252353737) (lf 140748628738060) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 7674728333653995716650) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1843361) (lf 7822194193255813709854) (lf 1843361) (lf 1843361)) (node (lf 8389140525) (lf 17181696012) (lf 8389140525) (lf 8389140525)) (node (lf 2056403) (lf 6789194530728616263694) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 1153049060707205182) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160357) (lf 9371846801737359360040) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 1062924286097981448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1071947981517602854) (lf 7852564549) (lf 7852564549)) (lf 3178809)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 7527109346167288709164) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512007) (lf 828750301493657608) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 936849888300892216) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080497671) (lf 900827138461597726) (lf 2080497671) (lf 2080497671)) (node (lf 62126769446953) (lf 1080963974449463350) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465414) (lf 9002947931467330224136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 7674728330355460833316) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101165808402580) (lf 1144019866924613667) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653869361651925142) (lf 1080973870054113352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 1098975073886666764) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 8265006123018195828766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691372703) (lf 1044957720103157796) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 801728704534691860) (lf 778319) (lf 778319)) (node (lf 17249067201) (lf 1153051260938453072) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 8707601867903835865096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 1071971071261786192) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3288440841) (lf 878304193461829676) (lf 3288440841) (lf 3288440841)) (node (lf 7718002739) (lf 918836586887086138) (lf 7718002739) (lf 7718002739)) (node (lf 53331750412365) (lf 1071934784021839884) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1153018272770555942) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627467) (lf 1144026468625399884) (lf 12550627467) (lf 12550627467)) (node (lf 12953526441) (lf 1080977168588996686) (lf 12953526441) (lf 12953526441)) (node (lf 2023635) (lf 140750642249740) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 7010591508201761865778) (lf 17249001717) (lf 17249001717))) (node (node (lf 31338833174565) (lf 6715389554328785485864) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 1044951123838697520) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 9002812830075578630164) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440913))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 129753983303844) (lf 1008900882853265452) (lf 129753983303844) (lf 129753983303844)) (node (lf 1663051) (lf 8560054936911655288840) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8707610890496253411364) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220755) (lf 878307492667850806) (lf 1220755) (lf 1220755)) (node (lf 958515) (lf 7822320312737077985344) (lf 958515) (lf 958515)) (node (lf 6510223433) (lf 17181179916) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510795824) (lf 7231916403891613597738) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 105014166282391) (lf 139651063988348) (lf 105014166282391) (lf 105014166282391)) (node (lf 1126004372998078618) (lf 950373879711924232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 882793497424855054) (lf 614427) (lf 614427)) (node (lf 8389615675) (lf 9002947957855609290808) (lf 8389615675) (lf 8389615675))) (node (node (lf 57728186064937) (lf 837761897989619752) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027619828400288) (lf 140752455336016) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990851) (lf 828752502127525924) (lf 1990851) (lf 1990851)) (lf 3227943))) (node (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (node (lf 16040583339) (lf 8265006136212335362102) (lf 16040583339) (lf 16040583339)) (node (lf 59928551661581) (lf 7231952413996934955016) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623227781164) (lf 1153018272636338212) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10671546515) (lf 102265521143866) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796951) (lf 8265096213702441074752) (lf 31339772796951) (lf 31339772796951)) (node (lf 1080987069898670284) (lf 855777391849848844) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419314353) (lf 8707800044979138199594) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 352291) (lf 9371720695450234617886) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 140751649488910) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 1153019370671587342) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 1153055657777070142) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128105521160329) (lf 918826691282436136) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377215173) (lf 6124958618387998687240) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 936842191719497770) (lf 16443580645) (lf 16443580645)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855274919476792344620) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1044923083607834632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1098979474886524984) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 1080971123556745246) (lf 13892706443) (lf 13892706443)) (node (lf 11879686313) (lf 7600923351756606799930) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644899552838074382) (lf 1153049057083326472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 1153035864822644772) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 918844288233209928) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8855365009061525962828) (lf 1515577) (lf 1515577)) (node (lf 729171) (lf 140749434142732) (lf 729171) (lf 729171)) (node (lf 134706416615636) (lf 8560226095687728234544) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144904496058220550) (lf 900806795214782494) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200686117023) (lf 1004403883113906214) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 6789140490831622602772) (lf 1827023) (lf 1827023)) (node (lf 1157564758318907584) (lf 1153051262549065832) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 8855355984270085161004) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 6494001586253917896712) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 1071984265401319528) (lf 15638241449) (lf 15638241449))) (node (node (lf 1225023080049508360) (lf 918828887084204067) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 133603213598867) (lf 9371873833230728282170) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 140747420631052) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1153022670817132582) (lf 1974385) (lf 1974385))) (node (node (lf 120957017735316) (lf 113260637421646) (lf 120957017735316) (lf 120957017735316)) (node (lf 1531963) (lf 9372026969911710318676) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 1098992666072973324) (lf 1826967) (lf 1826967)) (node (lf 16577798329) (lf 9002866889763781591090) (lf 16577798329) (lf 16577798329))) (node (node (lf 26940786663433) (lf 7527046293573482151976) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 140752455073840) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 9002839851673342902292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 11879669903) (lf 7084387493895012302902) (lf 11879669903) (lf 11879669903)) (node (lf 15772262603) (lf 6789194527430081380360) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 6789167521225479897124) (lf 16846250155) (lf 16846250155))) (node (node (lf 1745045) (lf 1008913531129298998) (lf 1745045) (lf 1745045)) (node (lf 466981) (lf 9371846814931498893376) (lf 466981) (lf 466981)) (node (lf 123709085573325) (lf 828752495148040204) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363565) (lf 8781442906086034505770) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8191210140627843104910) (lf 756691607138664478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532539) (lf 140752454746120) (lf 532539) (lf 532539)) (node (lf 1810643) (lf 1071944681774759950) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 7674728344649111994430) (lf 17114816755) (lf 17114816755))) (node (node (lf 101716168335525) (lf 7600923341861002149928) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 639585914816921608) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1044925284241702948) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 16040583311) (lf 900819989354315830) (lf 16040583311) (lf 16040583311)) (node (lf 130305886871749) (lf 8781478916191355863048) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1153019372147982372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 8855446067257749012544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1062942977795899404) (lf 942163) (lf 942163)) (node (lf 8892402629997261095088) (lf 1153049059365027882) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1400995) (lf 9371765731446508404766) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 116010289201200) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 1153025967741452302) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985919) (lf 9002947964452679057476) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8560118009301034123400) (lf 1144006672785571880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747289221) (lf 7674485120582419595272) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 882802294725836848) (lf 15906676933) (lf 15906676933)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 7527136367765052981292) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 140748226887688) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 1062953976402378814) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892837519) (lf 774711505823563816) (lf 13892837519) (lf 13892837519)) (node (lf 16174686377) (lf 864793391358541882) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 87970459795468) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 1153051257985663012) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 109964250021960) (lf 1302683) (lf 1302683)) (node (lf 4362543145) (lf 8855446073854818779212) (lf 4362543145) (lf 4362543145)) (node (lf 680007) (lf 140749836845068) (lf 680007) (lf 680007)) (node (lf 2089207) (lf 1153035865627951152) (lf 2089207) (lf 2089207))) (node (node (lf 11342766215) (lf 918821193724297246) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 950357389318963242) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1153011674492731412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3219847) (lf 1153055660864077932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 7315234829) (lf 8855364991469339918380) (lf 7315234829) (lf 7315234829)) (node (lf 114912455598217) (lf 8560036922513145774088) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 1099009161700474990) (lf 15638012073) (lf 15638012073))) (node (node (lf 3422724115) (lf 1008913530458210348) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 8855446063959214129210) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7583965263) (lf 96767761055756) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 7674728331454972461094) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14765260948) (lf 116561319788628) (lf 14765260948) (lf 14765260948)) (node (lf 8254873643) (lf 1144046255204171888) (lf 8254873643) (lf 8254873643)) (node (lf 1108007568218308758) (lf 140753326931980) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248886969) (lf 1153035865762168882) (lf 17248886969) (lf 17248886969))) (node (node (lf 57727112241161) (lf 8855211866882985787432) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197695665) (lf 950373882933149752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 1153035863748902932) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (node (lf 16040468647) (lf 8264979114614571089974) (lf 16040468647) (lf 16040468647)) (node (lf 8634004080183119200394) (lf 8560081958509419560968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 8707628904894762926116) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563219) (lf 1144021519950659638) (lf 2080563219) (lf 2080563219)) (node (lf 7852204069) (lf 8855355995265201438784) (lf 7852204069) (lf 7852204069)) (node (lf 132506252353743) (lf 1062939679260966924) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 8707691958588081111082) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12953329823) (lf 7084324430306089467934) (lf 12953329823) (lf 12953329823)) (node (lf 1024059) (lf 122606955347980) (lf 1024059) (lf 1024059)) (node (lf 1827019) (lf 7010510423617259749390) (lf 1827019) (lf 1827019)) (node (lf 16846250171) (lf 8707800055974254477374) (lf 16846250171) (lf 16846250171))) (node (node (lf 101716705222821) (lf 9371810772940340330536) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412161093) (lf 792708304429219848) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 792724804620124198) (lf 7047258149) (lf 7047258149)) (lf 3211569))) (node (node (node (lf 11476885643) (lf 13087244323) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369614) (lf 8265069186607118663734) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306960629957) (lf 7674701293364533772296) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 8781478931584518651940) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10805764233) (lf 954868679756480547) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957911) (lf 9372026958916594040896) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 801737494051029004) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7674647272159237783600) (lf 1990771) (lf 1990771))) (node (node (lf 88255274378863047984037892) (lf 7822257243650597011486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 127558315409512) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 8707800029585975410702) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388927) (lf 1153051260133146692) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10994736881380184383522) (lf 7527091331768779194412) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412634141899923931268) (lf 6789068426640514777096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1071953479075741744) (lf 15369543845) (lf 15369543845)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 819749698503360556) (lf 11611234443) (lf 11611234443)) (node (lf 5302181895) (lf 765699906710355976) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 1098976176351641650) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 878301993499017246) (lf 5167751181) (lf 5167751181)) (node (lf 4362477613) (lf 8855446061760190873654) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472097464516) (lf 8560226073697495678984) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 8707718976887310499876) (lf 1957999) (lf 1957999))) (node (node (lf 12416360585) (lf 1008913531800387648) (lf 12416360585) (lf 12416360585)) (node (lf 135801968418983) (lf 954873080487510088) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 1044931877552914444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 7674701315354766327856) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284316102818) (lf 7527136360068471586846) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405471) (lf 1004399484933111844) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 1153052356020912142) (lf 1810645) (lf 1810645)) (node (lf 9408965512754617893054) (lf 9003056057440805912656) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 864785694777147436) (lf 7315234859) (lf 7315234859)) (node (lf 99135164195684672269221896) (lf 7010501413119470108680) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 140750643003460) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288457225) (lf 1144021519011135528) (lf 3288457225) (lf 3288457225)) (node (lf 1080969475564863656) (lf 9371846811632964010042) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092016033906830) (lf 855761998686830604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 7010555472807673069606) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579275) (lf 1080976073842098252) (lf 10671579275) (lf 10671579275)) (node (lf 12416639145) (lf 8855446074954330406990) (lf 12416639145) (lf 12416639145)) (node (lf 974871) (lf 140750239547404) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 1153051258790969392) (lf 17114783975) (lf 17114783975))) (node (node (lf 8486322021408760414342) (lf 1080950780309930014) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551833759) (lf 936845485086998576) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345375905) (lf 1153018271562596372) (lf 141302345375905) (lf 141302345375905)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 96768634470564) (lf 954857687324721196) (lf 96768634470564) (lf 96768634470564)) (node (lf 1044945627757707400) (lf 6789167505832317108232) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960491) (lf 7010510435711887654948) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 1144021519279570988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204083) (lf 1144016568390221882) (lf 7852204083) (lf 7852204083)) (node (lf 6510223437) (lf 129753110380556) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 1153049059096592422) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777367054) (lf 131954482577520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001260109995) (lf 1004399483054063624) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 801728704132038670) (lf 1007709) (lf 1007709)) (node (lf 140753864818872) (lf 7674728341350577111096) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 57728185999397) (lf 819747499480105000) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231119008) (lf 1004417079266902084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 765702107344224292) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 11342520455) (lf 3375485) (lf 11342520455) (lf 11342520455)) (node (lf 11476983951) (lf 7527136373262611120182) (lf 11476983951) (lf 11476983951)) (node (lf 44535388872717) (lf 7674647250169005228040) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630956) (lf 7674638258362913259556) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1302679) (lf 954870335869190202) (lf 1302679) (lf 1302679)) (node (lf 7852040213) (lf 8855365002464456196160) (lf 7852040213) (lf 7852040213)) (node (lf 8855446076609906966728) (lf 792726996127137804) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347121) (lf 8560172049193664806954) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15101075617) (lf 8264916051025648255006) (lf 15101075617) (lf 15101075617)) (node (lf 1024045) (lf 87970460360718) (lf 1024045) (lf 1024045)) (node (lf 1728667) (lf 7674638246268285353998) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 9003074061943710777406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104447385737) (lf 7600977385056530694184) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 140746615259144) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 792727003643379754) (lf 7852564517) (lf 7852564517)) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 7600896322462261133356) (lf 12550758539) (lf 12550758539)) (node (lf 15503843527) (lf 855771899257929736) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 1044936279357980728) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301854223) (lf 918841536971112478) (lf 5301854223) (lf 5301854223)) (node (lf 7583703081) (lf 1144014369366966326) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 1153035862943596552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 8560226089090658467876) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101165137297544) (lf 1144019869408149568) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076626847213796245654) (lf 9372026963314640552008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 140749299908620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 8560172052492199690288) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368103) (lf 8855301933377975222302) (lf 1368103) (lf 1368103)) (node (lf 140200686117047) (lf 140751649669156) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 828750302298963988) (lf 1040479) (lf 1040479)) (node (lf 17248952545) (lf 1153052360450097232) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 7600977387255553949740) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 8781388844198808289288) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 1098992669026058320) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435924489) (lf 864785697394393132) (lf 5435924489) (lf 5435924489)) (node (lf 102816619585683) (lf 9371864826031473524794) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434573) (lf 140747017928716) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 7674674288259443916838) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797013) (lf 954876383787122766) (lf 10805797013) (lf 10805797013)) (node (lf 12953526441) (lf 1144027563506499662) (lf 12953526441) (lf 12953526441)) (node (lf 1728663) (lf 1044949469739221004) (lf 1728663) (lf 1728663)) (node (lf 16577896633) (lf 9002839868166017318962) (lf 16577896633) (lf 16577896633))) (node (node (lf 22542605918217) (lf 6862963506918730334248) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592313) (lf 1044957720908464176) (lf 4362592313) (lf 4362592313)) (node (lf 1153045214564843680) (lf 1153019371074240532) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 129754184655012) (lf 9371954890327439704108) (lf 129754184655012) (lf 129754184655012)) (node (lf 5302231115) (lf 8707628889501600137224) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8781397866791225835556) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 3422855189) (lf 8265042170506912530496) (lf 3422855189) (lf 3422855189)) (node (lf 7583965257) (lf 747687700647411724) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 7674638261661448142890) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 105014166282383) (lf 6346436652957855711262) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998013082) (lf 1004417075240370184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 936836692953399310) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 1153035866164822072) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727649128457) (lf 9371783751342576058408) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 140753059438696) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 855774099891798052) (lf 1990819) (lf 1990819)) (lf 3326247))) (node (node (node (lf 13490266249) (lf 3359103) (lf 13490266249) (lf 13490266249)) (node (lf 16040419471) (lf 8855301946572114755638) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114947140) (lf 7674674271766769500168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 6789203550022498926628) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159251) (lf 107214866972730) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930791) (lf 8855392024062220468288) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898670280) (lf 882798990016725004) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 8781587021274110623786) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 417827) (lf 6863008537417445982238) (lf 417827) (lf 417827)) (node (lf 35738356244511) (lf 950352989795991572) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 7010591488410552565774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6789194545579406164104) (lf 8265069178910537269288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111478853765) (lf 6493893499862860808200) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 140748898172970) (lf 15638241477) (lf 15638241477)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 837764097012875308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1062937482117349384) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 140749837697080) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 89620801880094) (lf 10671480967) (lf 10671480967)) (node (lf 12953460909) (lf 7822284280641524072506) (lf 12953460909) (lf 12953460909)) (node (lf 114912858300559) (lf 1153051256106614792) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 8707908128071660404772) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595987) (lf 1008916280780783688) (lf 2080595987) (lf 2080595987)) (node (lf 4362543159) (lf 8265096220299510841420) (lf 4362543159) (lf 4362543159)) (node (lf 729159) (lf 936849882931986444) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 8707800048277673082928) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 9371846796239801221150) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325111) (lf 1044957720237375526) (lf 12819325111) (lf 12819325111)) (node (lf 2089183) (lf 7010501419716539875348) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 1153052362060709992) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 918828890305691692) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 6789149491433807593480) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 140753058922600) (lf 16175145161) (lf 16175145161))) (node (node (lf 1225023082331226124) (lf 918828892922937388) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 837769598262853778) (lf 8855392020763685584954) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 90170691190796) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 7674701309857208188966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120957017735316) (lf 113262784905294) (lf 120957017735316) (lf 120957017735316)) (node (lf 4228341811) (lf 1144030862041382996) (lf 4228341811) (lf 4228341811)) (node (lf 2023623) (lf 140751447654412) (lf 2023623) (lf 2023623)) (node (lf 17248985321) (lf 1153025970157371442) (lf 17248985321) (lf 17248985321))) (node (node (lf 57727649128487) (lf 7600833269868454576168) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691323553) (lf 1004407182454145074) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 1153022669609173012) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 16040468651) (lf 7379535399074901999670) (lf 16040468651) (lf 16040468651)) (node (lf 13758980235) (lf 7010555456314998652936) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 7010528450110397169700) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 1080963977066709046) (lf 14295408773) (lf 14295408773)) (node (lf 466965) (lf 7600977398250670227520) (lf 466965) (lf 466965)) (node (lf 132505178595533) (lf 855774093314916364) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 9002803834970951778346) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140627843072142) (lf 9371702681051725103134) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362559533) (lf 116009482878988) (lf 4362559533) (lf 4362559533)) (node (lf 1810635) (lf 140748226936846) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 8560172060188781084734) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104447402149) (lf 7822284270745919422504) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 87970057125896) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1062939682751217700) (lf 7315726437) (lf 7315726437)) (lf 3260715))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 855780697633505422) (lf 9371846809433940754486) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 121510062301381) (lf 9002839845076273135624) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 7674674287159932289060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805764245) (lf 918839888039215168) (lf 10805764245) (lf 10805764245)) (node (lf 93696104730989123407757334) (lf 1008911877969543232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 1071950177184858124) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 1153051258388316202) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1466531) (lf 7084387480700872769566) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 122607358967856) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 7674728318260832927758) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953199) (lf 1153035866970128452) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8560118009301034107016) (lf 6863008545114027376684) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840311429) (lf 1152999579059339272) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 936845490254381104) (lf 15906676901) (lf 15906676901)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 3020251173) (lf 7600923344060025405484) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 6125057697579801018376) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1071961175657136190) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 927828394254614662) (lf 878296496611885096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16174817457) (lf 9371810782835944980538) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297862) (lf 738668406630367244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 1153055656032239652) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269907) (lf 1144024267454660680) (lf 1269907) (lf 1269907)) (node (lf 1405158271937331240) (lf 1008918475039309900) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 679959) (lf 936853181466918924) (lf 679959) (lf 679959)) (node (lf 2023655) (lf 8707908134668730171440) (lf 2023655) (lf 2023655))) (node (node (lf 15503532199) (lf 8265069173412979130398) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 950360687853895722) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 6494019607249497178132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 927836089560449068) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 8707610875103090622472) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 140753461575790) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 1008908579434659898) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 101165807632396) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 8560226090190170095654) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 1004392885984198664) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 140753461166092) (lf 6510288981) (lf 6510288981)) (node (lf 140753999134952) (lf 1153049059901898802) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31339370061861) (lf 774711503206318120) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695649) (lf 1044957721445335096) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876131) (lf 1153049057888632852) (lf 1876131) (lf 1876131)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 12819243151) (lf 8855274924974350483510) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 8707655911099364409352) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 8781415881189735350308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080563207) (lf 864793393975787578) (lf 2080563207) (lf 2080563207)) (node (lf 7852204053) (lf 918839885421969472) (lf 7852204053) (lf 7852204053)) (node (lf 123709085556937) (lf 1071946878649925644) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 7674701312056231444522) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15100813471) (lf 7379472335485979164702) (lf 15100813471) (lf 15100813471)) (node (lf 8389091373) (lf 116010288283660) (lf 8389091373) (lf 8389091373)) (node (lf 2056415) (lf 7674593210272011567118) (lf 2056415) (lf 2056415)) (node (lf 1144052310303654074) (lf 8781587032269226901566) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 97318121808009) (lf 7527172394363048755240) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412128261) (lf 828737101985054728) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 936839992696242214) (lf 7852630117) (lf 7852630117)) (lf 3244337))) (node (node (node (lf 13624500363) (lf 878294296917508126) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731336846) (lf 8855364996966898057270) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898132676) (lf 8560145008904202862600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152620) (lf 9002839860469435924516) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12416458903) (lf 954870336271843392) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669491) (lf 1144019866925105216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 828759092217905164) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 7010591507102250238000) (lf 7852679219) (lf 7852679219))) (node (node (lf 95119098552453) (lf 8264979101420431556638) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672799) (lf 134155385176180) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 8781587005880947834894) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099734106334) (lf 1153052359644790852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10994736873683535806474) (lf 7600878308063751618604) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670170696942895236) (lf 7674512142180183867400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1098975076840013872) (lf 1892455) (lf 1892455)) (lf 3375433))))) (node (node (node (node (node (lf 548871) (lf 3408207) (lf 548871) (lf 548871)) (node (lf 15772000427) (lf 9371765739143089799212) (lf 15772000427) (lf 15772000427)) (node (lf 13893181639) (lf 792721504474628104) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 140749435043890) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270128132100) (lf 878304192522305566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703085) (lf 1008906380411404342) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472298815684) (lf 8707800026287440527368) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826572574799) (lf 9002866882067200196644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416458889) (lf 1080971125838446656) (lf 12416458889) (lf 12416458889)) (node (lf 7010591510958326464662) (lf 9371900862525073948744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 1062946276330831884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 8560145030894435418160) (lf 16846315699) (lf 16846315699))) (node (node (lf 8412490009117514285188) (lf 7600923336363444011038) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117051) (lf 1004403882979688484) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 1153055654555844622) (lf 1810637) (lf 1810637)) (node (lf 17249067249) (lf 1153049061915164752) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 9371810775139363586092) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754491495030974873608) (lf 7674584199774221926408) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257865) (lf 1044949473497514064) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435940873) (lf 878301994438541356) (lf 5435940873) (lf 5435940873)) (node (lf 3959873587) (lf 7822338323837052616762) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 936826793187459084) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 7674638259462424887334) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550660251) (lf 112161125793868) (lf 12550660251) (lf 12550660251)) (node (lf 12416639145) (lf 1008919574550937678) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038938879508502) (lf 936856480001851404) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 1153052358302613552) (lf 17114783927) (lf 17114783927))) (node (node (lf 1384489) (lf 9372026940224896368670) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 950373882396278832) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 6789203541226405904404) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693907620) (lf 9371900847131911159852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044949476249747592) (lf 7231889363602151653384) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 7674593222366639472676) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 417829) (lf 7527172407557188288576) (lf 417829) (lf 417829)) (node (lf 7583965261) (lf 130852622024716) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 1153051258119880742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572064459407374) (lf 1144046257687216240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855786745484361882) (lf 950360685572194312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 828750301896310798) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 1153029269094957112) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 7084387486198430908456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231053472) (lf 140751649931332) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925315) (lf 792723705108496420) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 13490004103) (lf 3391869) (lf 13490004103) (lf 13490004103)) (node (lf 16040419495) (lf 7600923349557583544374) (lf 16040419495) (lf 16040419495)) (node (lf 59928820162573) (lf 1153019370268934152) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 8560081973902582349860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237127) (lf 1008913531397734458) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 927847084676726848) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 801734195516096524) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 1153029268155433002) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 303139) (lf 8855211861385427648542) (lf 303139) (lf 303139)) (node (lf 1423205656265441324) (lf 122606285078542) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 2056395) (lf 9002803819577788989454) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 1153051259730493502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101716705222793) (lf 8265060171711282511912) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907840344261) (lf 720654014831771656) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 801734202898137130) (lf 6778560549) (lf 6778560549)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 7822257251347178405932) (lf 15772115115) (lf 15772115115)) (node (lf 13893165191) (lf 882793497022201864) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 1062950677867495480) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 927848736225869854) (lf 10671480971) (lf 10671480971)) (node (lf 7583834161) (lf 7379562422871689527354) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465358) (lf 8707908112678497615880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538450182222) (lf 8707800041680603316260) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101165808402568) (lf 1144019866924638272) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653869361651826838) (lf 1144024264971616328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 828760191729549324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 8707746005082144538672) (lf 16443662549) (lf 16443662549))) (node (node (lf 10846928731713944436742) (lf 864777998195752990) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575583) (lf 140752454975524) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 1098966279941685268) (lf 778271) (lf 778271)) (node (lf 17248952513) (lf 1153055658985029712) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 3288702989) (lf 7822338316140471222316) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147973) (lf 1153011673687425032) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 140751448309840) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436219405) (lf 878307491996762156) (lf 5436219405) (lf 5436219405)) (node (lf 133603213631667) (lf 7822347331036307374138) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 765693303332175884) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 8560118003799113007142) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832378005) (lf 1008919577168183374) (lf 14832378005) (lf 14832378005)) (node (lf 1581241) (lf 1008922873085821012) (lf 1581241) (lf 1581241)) (node (lf 1827015) (lf 1062963868517138444) (lf 1827015) (lf 1827015)) (node (lf 17249001705) (lf 1153022671622438962) (lf 17249001705) (lf 17249001705))) (node (node (lf 57727112241189) (lf 7084324435803647606824) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592305) (lf 1098994319367241776) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 7010591491709087449108) (lf 843877) (lf 843877)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 11879669927) (lf 1080958476891324460) (lf 11879669927) (lf 11879669927)) (node (lf 5302214667) (lf 1153014972222357512) (lf 5302214667) (lf 5302214667)) (node (lf 16846282987) (lf 1153012775078117412) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 918841538581725238) (lf 14295408787) (lf 14295408787)) (node (lf 7852154917) (lf 8855337980866691924032) (lf 7852154917) (lf 7852154917)) (node (lf 7584096337) (lf 765702099425329164) (lf 7584096337) (lf 7584096337)) (node (lf 13577312604388730732592) (lf 8560081977201117233194) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8191075032088930599054) (lf 6862945487022662680606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126002723126591642) (lf 1044957718224109576) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 1044923084010487822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833451) (lf 1153051259327840312) (lf 8523833451) (lf 8523833451))) (node (node (lf 57728185999369) (lf 7379562412976084877352) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 140753327775852) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 882795697656070180) (lf 1597603) (lf 1597603)) (lf 3162411))) (node (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819161231) (lf 864791192335286326) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114947084) (lf 8560117987306438590472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 7010564478907416199204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930775) (lf 954868682440998976) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080987069898653896) (lf 936842186350477324) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419117745) (lf 1153035865225297962) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1351843) (lf 7084369466302363254814) (lf 1351843) (lf 1351843)) (node (lf 69823350956091) (lf 122606553661476) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 7674701296663068655630) (lf 1810525) (lf 1810525)) (node (lf 141304358985975) (lf 8707800059272789360708) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8560118009301034123428) (lf 927833890537193512) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907571875973) (lf 6789041405042750504968) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 828759099197292592) (lf 15638241445) (lf 15638241445)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 3288703019) (lf 9371783753541599313964) (lf 3288703019) (lf 3288703019)) (node (lf 44535120453701) (lf 1071944681372106760) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 936853186835775550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 107212987924510) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686381) (lf 8265006138411358617658) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 1153052355618258952) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 8781695104366632828964) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080595979) (lf 1080973874818842696) (lf 2080595979) (lf 2080595979)) (node (lf 3825655849) (lf 954875279510765644) (lf 3825655849) (lf 3825655849)) (node (lf 974937) (lf 1062950674377408524) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 8781587024572645507120) (lf 8523800631) (lf 8523800631))) (node (node (lf 10847144912192639614982) (lf 7822338308443889827870) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 105015911309471) (lf 950356289807319082) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 7674584206371291693076) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 1153055660595642472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 9371864818334892130348) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 7010510420318724866056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145129) (lf 1071986464424575084) (lf 16175145129) (lf 16175145129))) (node (node (lf 1225023082331226120) (lf 918841537910636588) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1089973376620322978) (lf 954865383906115642) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192783) (lf 91270202834956) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8560145025396877279270) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14765260954) (lf 1144027568137027662) (lf 14765260954) (lf 14765260954)) (node (lf 4228341803) (lf 1080987064193646688) (lf 4228341803) (lf 4228341803)) (node (lf 1630359) (lf 1062977062656868364) (lf 1630359) (lf 1630359)) (node (lf 17248985273) (lf 8707800049377184710706) (lf 17248985273) (lf 17248985273))) (node (node (lf 31338833174537) (lf 7822194198753371848744) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744801) (lf 140752455090226) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925349) (lf 7674701299961603538964) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 12819243175) (lf 7527109351664846848054) (lf 12819243175) (lf 12819243175)) (node (lf 15772278987) (lf 7231916385199915925512) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 7674611236765148987428) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 958521) (lf 7822338327135587500096) (lf 958521) (lf 958521)) (node (lf 123709085573321) (lf 936838887815544844) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 1153018273038991402) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140077751713934) (lf 6715389548831227346974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140539) (lf 122606552645644) (lf 8389140539) (lf 8389140539)) (node (lf 2056413) (lf 8707601871202370748430) (lf 2056413) (lf 2056413)) (node (lf 17114816699) (lf 1153029269497610302) (lf 17114816699) (lf 17114816699))) (node (node (lf 97318121824393) (lf 8265006128515753967656) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 738665108095467528) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1098968479770247204) (lf 7852597349) (lf 7852597349)) (lf 3326251))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 8855355989767643299894) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323589) (lf 1153022668803866632) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 8560118002699601379364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659209) (lf 918841539252813888) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091763) (lf 9371954901322555981888) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 1098971775351734284) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 1153052357899960362) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351717) (lf 7379535385880762466334) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 122607895838776) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 1153029266276384782) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887615) (lf 8707908145663846449220) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 720657313366704136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1044931881311469616) (lf 16443547845) (lf 16443547845)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 6272631650169745866760) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040680) (lf 140750240350270) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1006739465) (lf 878301994170105896) (lf 1006739465) (lf 1006739465)) (node (lf 106114751766697) (lf 7600959380553625829434) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 747675606019325964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 8560054953404329705510) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 106115288719529) (lf 1144026463994871884) (lf 106115288719529) (lf 106115288719529)) (node (lf 778263) (lf 1044939574134423564) (lf 778263) (lf 778263)) (node (lf 2023607) (lf 8781695110963702595632) (lf 2023607) (lf 2023607))) (node (node (lf 12282290311) (lf 8265096195010743402526) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866527) (lf 1098994318964588586) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 1153014973027663892) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 9371873825534146887724) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 8781397851398063046664) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 6272640672762163413028) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 94568939749420) (lf 10403094675) (lf 10403094675)) (node (lf 466995) (lf 9371954898024021098554) (lf 466995) (lf 466995)) (node (lf 62127843418185) (lf 104464342564876) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 1153035864956862502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960965571011592206) (lf 1080987068958376032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911211163) (lf 1004393985495842824) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 140753863868428) (lf 5973385289) (lf 5973385289)) (node (lf 140753999134904) (lf 1153055656971763762) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 26940786647049) (lf 9371720700947792756776) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197630113) (lf 140752455139384) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925351) (lf 1153051256911921172) (lf 1925351) (lf 1925351)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583345) (lf 837769594571014198) (lf 16040583345) (lf 16040583345)) (node (lf 59928551710789) (lf 9002803816279254106120) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1153014974101405732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 878307492936286266) (lf 3691241495) (lf 3691241495)) (node (lf 303125) (lf 9371864829330008408128) (lf 303125) (lf 303125)) (node (lf 132505178579145) (lf 140748494503948) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 8707718980185845383210) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329823) (lf 7527046288075924013086) (lf 12953329823) (lf 12953329823)) (node (lf 532525) (lf 122607358050316) (lf 532525) (lf 532525)) (node (lf 1826971) (lf 7674611224670521081870) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 9002947961154144174142) (lf 8389566573) (lf 8389566573))) (node (node (lf 128104984289445) (lf 8265042157312772997160) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 855758700151930888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1044926383753330726) (lf 7315693637) (lf 7315693637)) (lf 3424567))) (node (node (node (lf 909820593553129611) (lf 774708756708950046) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176328683662) (lf 927841587118587958) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 990906280989769924) (lf 1153025967338799112) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218401956012) (lf 1153022670682914852) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12416376969) (lf 1008911876090232867) (lf 12416376969) (lf 12416376969)) (node (lf 101717107859607) (lf 9371864833728054919240) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 855780690384781324) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 7674674293757002055728) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 125905692598437) (lf 837756400431480862) (lf 125905692598437) (lf 125905692598437)) (node (lf 11732696719620923932726) (lf 1004393987374891044) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101305037) (lf 1153035863346249742) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 1153055658179723332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 90068884532266470469812234) (lf 7822239236948668891180) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172895966150788) (lf 1153002877594271752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 140749300826160) (lf 7449944167) (lf 7449944167)) (lf 3424585))))) (node (node (node (node (node (lf 548875) (lf 3457359) (lf 548875) (lf 548875)) (node (lf 102815948431499) (lf 7084387488397454164012) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503794375) (lf 801728703729385480) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 855785095008075832) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 9371954895824997842998) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 8781587002582412951560) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1153025969217847332) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87970997764232) (lf 107215269625920) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653869361651925158) (lf 1008916276016054344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206549) (lf 1071953475719790604) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 1153025970023153712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026913085091496068) (lf 7822284265248361283614) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575607) (lf 1004407181514620964) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 738678309751390228) (lf 794719) (lf 794719)) (node (lf 17249067233) (lf 8781713142954398154832) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 900814491796176940) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485877768) (lf 8560027915313891016712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257833) (lf 1062963872007028816) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436219407) (lf 837764099630121004) (lf 5436219407) (lf 5436219407)) (node (lf 7717969971) (lf 8265060181606887161914) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 1062927584632881164) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 8560081975002093977638) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 112163273277516) (lf 12550627475) (lf 12550627475)) (node (lf 1515703) (lf 9371954909019137376334) (lf 1515703) (lf 1515703)) (node (lf 1728711) (lf 1062957271447273484) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1153055656837546032) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786663461) (lf 1144001175227432990) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371810785588751548574) (lf 1004417077924724784) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1013431976714698912) (lf 7010564470111323176980) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 129754184655018) (lf 8855446056262632734764) (lf 129754184655018) (lf 129754184655018)) (node (lf 1044949476249731208) (lf 7674611221371986198536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243039678052057092) (lf 864791194952532022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 417813) (lf 7600959383852160712768) (lf 417813) (lf 417813)) (node (lf 62128917192777) (lf 134151156957196) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 6567833617236861780010) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88521357582479) (lf 1144046259834699888) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004372998078634) (lf 1004403881100640264) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 855771899660582926) (lf 1007691) (lf 1007691)) (node (lf 8523849851) (lf 8560226100085774745656) (lf 8523849851) (lf 8523849851))) (node (node (lf 31339370061833) (lf 7600896320263237877800) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933327044768) (lf 140752455237700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925283) (lf 801730904363253796) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 11342520453) (lf 3416479) (lf 11342520453) (lf 11342520453)) (node (lf 12819193999) (lf 7822284278442500816950) (lf 12819193999) (lf 12819193999)) (node (lf 51132458639373) (lf 7010591485112017682440) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824868412175078228012) (lf 8707655926492527198244) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1499287) (lf 1080971125435793466) (lf 1499287) (lf 1499287)) (node (lf 31339772796967) (lf 9371873836529263165504) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 828755793682972684) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 8560226092389193351210) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 319523) (lf 774706005648179230) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 950352989393338382) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1153018271159943182) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 1153052359242137662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128105521225897) (lf 8855355982071061905448) (lf 128105521225897) (lf 128105521225897)) (node (lf 112713432342661) (lf 6051171642093026263048) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 855777398426681386) (lf 15906709733) (lf 15906709733)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 8264979109117012951084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 936836692550746120) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 1071957877122252856) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 1008913529518686238) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124835161333661736) (lf 7527136375461634375738) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100949364644900102929432590) (lf 8781695088973470040072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 9002947946860493013028) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101165808386184) (lf 1144021520621748288) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653868811560468630) (lf 8265069198701746569292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 1098976173398310924) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 1153029268558086192) (lf 16443547861) (lf 16443547861))) (node (node (lf 10847144912192706764834) (lf 9371810767442782191646) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114341567) (lf 1004399485067329574) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 6567779561946705330196) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 8781713156148537688168) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 7315267629) (lf 8265060173910305767468) (lf 7315267629) (lf 7315267629)) (node (lf 110514274869385) (lf 6272640657369000624136) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 1062977066146562152) (lf 15638241481) (lf 15638241481))) (node (node (lf 5436219401) (lf 900827139401121836) (lf 5436219401) (lf 5436219401)) (node (lf 133602945163411) (lf 927843786141843514) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 792714901499052044) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 8781478932684030279718) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10738679956) (lf 1008919579315667022) (lf 10738679956) (lf 10738679956)) (node (lf 1515689) (lf 1080980467123880020) (lf 1515689) (lf 1515689)) (node (lf 2023647) (lf 1071971067906097164) (lf 2023647) (lf 2023647)) (node (lf 17249001657) (lf 8707718984583891894322) (lf 17249001657) (lf 17249001657))) (node (node (lf 31339370061863) (lf 7379472340983537303592) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362543153) (lf 140751649767472) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 7674674278363839266836) (lf 876647) (lf 876647)) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 12819243179) (lf 1144008871808827436) (lf 12819243179) (lf 12819243179)) (node (lf 13893214411) (lf 6567833598545164107784) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 6494019616045590200356) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220741) (lf 927848737836482614) (lf 1220741) (lf 1220741)) (node (lf 7852154901) (lf 900825486912454720) (lf 7852154901) (lf 7852154901)) (node (lf 114912858317001) (lf 792723697592205324) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 8707655929791062081578) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140627843104918) (lf 7084306415907579953182) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 140751649439752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 1062937482520002574) (lf 1827037) (lf 1827037)) (node (lf 8523833403) (lf 1153055657374416952) (lf 8523833403) (lf 8523833403))) (node (node (lf 97318121824421) (lf 7527136365566029725736) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 140753462091886) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 936838893184614436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195179))) (node (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 9371810780636921724982) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323595) (lf 8707691939896383438856) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 9002812838871671652388) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282224791) (lf 900825489529700416) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 9371900858127027437632) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 1044928579017981964) (lf 696403) (lf 696403)) (node (lf 9445818464107210014896) (lf 8707908131370195288106) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1368227) (lf 819742001921966110) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 122606956314666) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 8781505941087655018510) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 8781587035567761784900) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8560081976655523119240) (lf 1008898683830009896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 7010402333927667777544) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 855780696961564720) (lf 16443613413) (lf 16443613413)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 1098966279136378888) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1044939577892864062) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 1144021518340046878) (lf 13892706439) (lf 13892706439)) (node (lf 12953460905) (lf 8855301948771138011194) (lf 12953460905) (lf 12953460905)) (node (lf 114912858267791) (lf 1153055654153191432) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1153049058962374692) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3959676955) (lf 109962102538312) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558569) (lf 9371900864724097204300) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 1098979471933243404) (lf 729111) (lf 729111)) (node (lf 2023667) (lf 9002947953457562779696) (lf 2023667) (lf 2023667))) (node (node (lf 12282306727) (lf 8855355976573503766558) (lf 12282306727) (lf 12282306727)) (node (lf 140200551866551) (lf 1004399485335765034) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 9002749779680795328532) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 1153052362329145452) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 7822347323339725979692) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 7674593206973476683784) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 140753327358060) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225023082331209736) (lf 954870334929666092) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1089971177395601554) (lf 9371900854828492554298) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223439) (lf 93469226123276) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 1153025969352065062) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14765211796) (lf 116559172304980) (lf 14765211796) (lf 14765211796)) (node (lf 3959840811) (lf 1144037459111149664) (lf 3959840811) (lf 3959840811)) (node (lf 2023575) (lf 140753058463756) (lf 2023575) (lf 2023575)) (node (lf 16443580601) (lf 8781587025672157134898) (lf 16443580601) (lf 16443580601))) (node (node (lf 57728185999399) (lf 8264916056523206393896) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115288670369) (lf 1004407182856798264) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990885) (lf 1153025968144105492) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 11879637135) (lf 7822257256844736544822) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 7674638242969750470664) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662989) (lf 8560054952304818077732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1237015) (lf 107214598537270) (lf 1237015) (lf 1237015)) (node (lf 3825508373) (lf 8265060184905422045248) (lf 3825508373) (lf 3825508373)) (node (lf 132505178595529) (lf 1044925280483049484) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 1153019372550635562) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1319071) (lf 6862963501421172195358) (lf 1319071) (lf 1319071)) (node (lf 483373) (lf 116009885581324) (lf 483373) (lf 483373)) (node (lf 1810587) (lf 1153011674090078222) (lf 1810587) (lf 1810587)) (node (lf 16846315707) (lf 8560226103384309628990) (lf 16846315707) (lf 16846315707))) (node (node (lf 128105521160359) (lf 864783495753891880) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 747672307484426248) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 140748495519780) (lf 7047258181) (lf 7047258181)) (lf 3178801))) (node (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 918834387863830582) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306960662733) (lf 7231979435594699227144) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 8707691955289546227748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12416376981) (lf 927848738507571264) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 1080969472007602240) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 140748897206284) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 1153055656434892842) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3020234789) (lf 7527109338470707314718) (lf 3020234789) (lf 3020234789)) (node (lf 69823216705591) (lf 122609506451536) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 8560226076996030562318) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 1153049061109858372) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10994520700901422022666) (lf 7379517379178834346028) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7822338331541218279556) (lf 6493920521460625080328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1062946279820984368) (lf 16443547813) (lf 16443547813)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 8265006130714777223212) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 936856485370658884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288457229) (lf 1008913530189774888) (lf 3288457229) (lf 3288457229)) (node (lf 132503030833321) (lf 8855337977568157040698) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 765690004797243404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 1153014974235623462) (lf 16175194319) (lf 16175194319))) (node (node (lf 1532059) (lf 1008918477656555596) (lf 1532059) (lf 1532059)) (node (lf 12953526455) (lf 954876379022393422) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 1062953972912341004) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 1153049059767681072) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503646887) (lf 954849990743326750) (lf 15503646887) (lf 15503646887)) (node (lf 12819292319) (lf 140751649718314) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 7674638249566820237332) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 1153012773199069192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 6494001601647080685604) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 107213927448620) (lf 12013707411) (lf 12013707411)) (node (lf 3825623077) (lf 1080966173472718906) (lf 3825623077) (lf 3825623077)) (node (lf 5436448841) (lf 114359947362316) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 8707908129171172032550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 123158389555296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528610987) (lf 950352988990685192) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 747685508603494414) (lf 6510288969) (lf 6510288969)) (node (lf 135256306679992) (lf 7674701319752812838968) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 57727649128485) (lf 7084369471799921393704) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194036617376) (lf 936853181668393022) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990887) (lf 1153055654958497812) (lf 1990887) (lf 1990887)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 16040468623) (lf 9371783759039157452854) (lf 16040468623) (lf 16040468623)) (node (lf 42336231399437) (lf 1153018270757289992) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429645) (lf 6789194542823244169252) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3691175943) (lf 900827140340645946) (lf 3691175943) (lf 3691175943)) (node (lf 958501) (lf 7822347334334842257472) (lf 958501) (lf 958501)) (node (lf 132506252353741) (lf 936839987327189004) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 1153025969620500522) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1581217) (lf 7600833264370896437278) (lf 1581217) (lf 1581217)) (node (lf 1024065) (lf 17181597708) (lf 1024065) (lf 1024065)) (node (lf 1728715) (lf 1153014972625010702) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1153035866567475262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101716168319113) (lf 900812292772921384) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 936823494652559368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1062940782262845478) (lf 7315693605) (lf 7315693605)) (lf 3506487))) (node (node (node (lf 5167489035) (lf 878296495940796446) (lf 5167489035) (lf 5167489035)) (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 7674728314962298044424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1067481769849749676) (lf 7674701308757696561188) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10805747849) (lf 1008911880586788928) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322675) (lf 927851482723237960) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 882802288551657484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 8560118009296671146032) (lf 16846332147) (lf 16846332147))) (node (node (lf 125905424130181) (lf 9371783745845017919518) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691405495) (lf 950352990869733412) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 1153049057485979662) (lf 1843421) (lf 1843421)) (node (lf 9445881521099197104318) (lf 8707908152260916215888) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10994736881380117200906) (lf 8264961094718503436332) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 738678308946083848) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 828760198708920370) (lf 7047274535) (lf 7047274535)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p30539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc3208c87188e09ac7f6436582da0b241708c6317f600ec05f81870b6e080415c40b982da17dc0c3800f007602e45fd42a78402400a05cc16d05a60b1c6358c630e020c9c15b406f86ca318c03782bd18d501be1b28c630df601bc11f8ff518ae07846418c850d82174c0e88c370bfe06944598ff518ae07846418c850d82174c0e88c370bfe06941778c7920621e543e28267032201245f8406f80de078464181d1186e17fc1b28c63034a311c816902b054e1f3c3cc87c7032200143cd8c850ba602e23cdc1d1186e078464185ff034a1bec623902b0f9e1e643e38191000a000c00087d10f3620bc3e687950f420d94631902d054e05ec0be806f17be0b1c1648bfb191240cc63f8fcf08b60212819c7a10bae16c431e8643190e40cc042845b0cf140ce3688c8a8df70d9463186fb00760b1c5fd48b3831e20ce81987c48df701bc0f08c8303a230dc2ff836518c605b40c485d10be617e42fb8c8518fe32241e686fb017205fc62347c98fb6063c3cbc79b0f9105fe0b681890bf231fc2f98c851fea315c5ef847f08d222cc7f640b9a09219043ea85b10f3e20ca037cff518ae01bc81b8c4680df08447fa8c5702da412c037821103c20d946318ff518ae05fc01d8bdf17f608c41678c851912192c33d87350de901be10881d1186e0d9463181a502da09ac1348bf118f20124177818d0f8a1f1c3ca8799106a1e5c8278189004a00fc01d8bdf18fe2fec03783cd01720022827c1e11906074461b85ff034a3fd462b85d10be63214360861ca09b08447fa8c5702da0034825c18920872f7c2f9823119091f8e0b682c105862fec3f18c88a083116c2348fcf18fd40be0808c0e8fc700ec2fb818886cb3fd462b816d205e2fec01d9041031217b42f985f71906321464486c1208608bc0d2828f0fb21e643f1875d06c9412632081f8a08740bc5fd816d007641040c485b71f3a17dc6448ff518ae0b541d68c6b05ea31e2820d02f17f602fc01d81a502da41046239043209231ac0e881e1205a30dc64182e5205617fc7ce87cf0fa2172437c87010eae1e643cd8c890f8e20bc2ea81911fd600140218bf10b62008c3218129190e09c41a55049a05e2fec0b690491f3a1c047fb5049a082311c0d28ff518ae0b9481587cd0f2a1f841d7831aa08f19e4822c6470c9215aa815cff52056315a821d041205e2fec05f816d20060acc64482e5205a0b54635502da05a311a820d02f17f602fc7fa8c5702da08fc642820120060acc64482d50eba31ac18e82f518f20eb454c503f851e1f1442f87d6a07b0a3c3ed879b1072187281dc2d318d60b846448325206940e65ef8ff5045a315a81bc21717bd40d60b685f70e02062400782b6a05f0b4c8178c6aa0671e54818c8350c3940be1708c890e6a322a816c1a51fea315c0e881e1186e320c2ff818f0f8e1e643e7902b97be40a6038821703ed3fe60c785fb0c023fcc2e78c8708d219146424ff582da3fd47fc50278f8e409643087cea047047c1a4502182da062280fd0050f4140761e8803f0bf20fe280dc3d1007e17e41fd501982ce063a80bc7950f8a063a80ac16d0bda060a802c85f0f99121638e873e88ff12142a9847e9feb05b4120823b190a2f7c62390051fea31fc2fc8291030d404e1e883fd004616142298480a0231024222500f9f9604da806c6671087021442187a590361e92805c5830a1d40260fe87cd0f2a3fca3d1c7a3200f216c3fb4ff597be00bc1208c8508d217741e6823b188e4014038864102d208440b68291030e16dc2fb8c890eba199c41e88410f2a1e6c3e687f703fa0f84198833709fa318c7fa8bfaa00b01c43208169042205b40078025007e00ec63f8bfb079a177423480850f421e8c3ca879b0f9a1fdc0fe83e106620cdc27e8c631912400e38082b8a00301c411280849fff05b40c04ffd82da00fc2fc81848ca7216c3df407b8ca601ec1074ff99ff22fec1698c6b03b2060c2fb82e119113fee2fb87010572003c0c44ff9807606040c481d90bee31ac7fbc2d519113fd605f82b8916709fc30b88b3031217cc642826b0d821bc451848b1986e185c13f81b3136217fc45888b3001e00940bf8bdf1fda3fd4623826b190e1aec51886f10c9619fa7fac0711fe61e543e287cd031e07dc17282a506620acc6314ff38f4202127f8c79b105e16c27f7c6650f9a217c41e4fed97be027c5f846818af6169a33ec67d0b6a1a027f5c169009206427f4c7a71fcf21b43d84fe5984a0b745fd4fe382e6046c08f82b89fc3011c2ff81909fbf13cc29c4fdd8366069c6134fdb8b1e1e2c2d44fd9823205327dfc5911f7d3f5e21685389fab0d347e9c7590eae173a7e8c12102aa048c0114fcf87a214242fa83fc9f9b05b42fc81889f97046c08e80229f93207c7e3c86710193f16433881e9f87115c251476d8b2614e43b6856a8a3b148c28e87649f831644202844f099e12727dfc4050941301e227847a85cf302460082e7180d3ef63aa870505713eee6188c51036e31627dcc32702193ede3b283478f6e209c43a4345868e15a41a2412181d204840aa4fb5824a053a7d9c31306d20a941784fb18a663ebe03584429f5b055c7d34fab86de3e927d4c5870a7615bc2ce4fa78232053a7d2c0dd027d3e8e2e385b51f4300ec0c44f9f82d20cd40fc4f9d817e0ada7cdc16502f1) (ReplayFast.packedGroup 6 0x69417b8173037e320c30481a300b2016c00a8b49169640dc15b400798ae05cc0378c2502ca174417b8fef066205ac62382130bc640e40d181d71162320c01886f920661eec42f87cd10563fe400380731fda321a819c06f184a0594819403180de3094109817302ca3e7481d8bfb190e00c4137817917e21eec039885f0f9a07da81cc06f184a16fc3078609190e320c2ec903a8bc70cc402a903917e21c042f18c8882d7315c2e882f702e601bc6128b49169609941308c8718f2089c0b586bb1906322c0eb8364a07705cc0378c2502ca084c32181f90fa2216c3df817900623e745fd503985ee05cc00a82b68bc701bc61285e302ca084c03981f70fa2216c3df9032800f190c2fe80069f3f190c7cf4fef8ba20bdc2d6c1731fdd05ae2d683ad0f7a05ac14745d198ae01bc61281650ba2217c3dd9039206622c60378c250bc622c4644503980de30941148bde916301bc61285d9116116b60378c2502ca089c16f8c890b5a32142ef90338f3205e22d6c1730e0216b40378c2502ca2d245a585ef205605e47f285e50bb23e7463f8c8305f60f4401e85091fae0fea815c06f184a1e660168bde8ba330dc62b87990ba1198e31f86628f331f343e2806f184a05941728799031a16bc30080030092321c5f8903303f640aa819c06f184a084c815c26b188d17460b99009056e1c042e88c88a01301bc05f8fe49ff3059410981f68f9f1ac433c479980de30940b282e505ee30dc0d3818e82ff01c40378c2518f205940bf833503ed16b617c80c1056d05fe0bf8c370f9e1e643e387bb00de309401685ad18f11fce641879b8e72322a2d6c06f184a05942e88c890f363e6c2d685d9031e320c17590328f3701bc61281a9035a22c463545d180de0b7c612417f8fe61eec0378c25005a2d245a5816f1ff2320c304900918c617447cd81a5205631fc0bf8c850f36322416c82e318d62fec17b81a31f3a016402d90378e0614e23cdcc7f034a01bc61287010f361b7c62b81bb20671cdc635479b8bce0f3431d841307be13ec388417f879a01bc61287bb005a3e6c0d2883d0fe619040bf84690f361ac41ee8c89082617a431d50319fae18ea815c06f184a40ac816c2df191140ae2f5806f205630922e8c06f184a17442f185e5191231fc815c7010e221cdc2848c6b05ae2fea804cff9190601bc61282bf059a31ac7fdc73719113fe63dd806f184a00b42ec8f9b03863fd46354ff780b6068a7e7c03d1f9d3fd60b7806f184a3f9416282df18c6322417b87011f393fb61378bf0800f07ec00385b09073216c41c4fa38c8a19ea093c129024e008a7d0c3af051d22ce3e887971fd51e4e3c98008908b17cc33d47e38bfa1aec30e479f90b621023cac16d1f411bee23c84710ad5176e2b28480830f05b42f681868bab17cc1fec16d030d0d9630481a300b2016c39685388553015c29c418387a20ff20c0c05b0a7105fe3208169030105ae43087d8817305b40c1406f80de05ac05c8c8882d701bc0b6816b030e00ec7f6416b97be05fc108806f0be60d946238ff518ae17b46418c850d821bec2e8882f18fe05ac0c0c07108d21e520bfc06f1fea315c0b681830be63214459818080df05ac037833102da176c0bf8c6b0fc6318c0c48c8905b61e7a0c4c16d1ff505fe2ed816b00de0cc40b6817f0bee0624007803b20062fec1638c6282ff078464185db02d601bc0b68c890552318c7fb82e1188e05fc5fd42a983c2320c2ea81d1186e17fc2ed81a502d601bc0b682a9054a0b3c5fd803b031217cc2fc8c8518fe0f340bf8c470c82063c2d887c710c220b20bfcfa3007605ac037833102da083c826817e8f3f2fec01d80bf031216dc15c45db82d601bc0b685db188e1e7c631884518d63fde198833518f20bd47f7c2b505661c0405f8c891fdb0b845fd48458f3e318c0b5806f066205b416982d517f632243e4c0bf20051e7e2ed8c4702d60cdc03747958cca20f43ca87cd03f5176e0bd8211034a05ac0378ff518ae08fc6428bdf06b2176c63182c7057a0b241528bfb18d632240e881e1208230dc64185ff031e174c36087cb0cd21e7c42245db82d601bc1a881a506623fd462b816d0f9202fc5fd82e105a63224635870103a2078415a8c3719060b942ed47c982d601bc1a881a506623fd462b816d20060acc64482e505aa31ac0e881e1186e320c2edc5ff0d821f2414742a790be1f120b5c16d02ce05a40b58c37188e318c2ed81d118d63fb416982d517f6322405f82a69fdb059c61b85db03a231ac0b58c6302da40ec5fd803b031217dc7fb45db82d2311c0b6903906ca17cc11f818286cb02e40c08365191101be7fa8c5702da01bc2ed82112086060a459c23117bd176e037882f18fe3fd462b816d0bb617cc0c18187047e003c008802500762f7c6238bfb00e20b8416982c7191231ac6318701056e0b9417b902b186e1f343e787950f321f1c7fc81b311631cdc64145db80de20bc63f816d190a02e464486fb03020d9462385db030e00945ef807108d240222edc06f017232240c08365188e1bec64285db105e31fc7fa8c570bda320c3608bdf00e211a47f781fc905f05b401f85f9030d1e6e2ed83cd005e11a41f0870b0ccd06066428ff518ae05b47fe8183030231fc2f68c8317be11fc360846914623fb4458826f0de11bee6428ff518ae)) (q (ReplayFast.packedGroup 6 0x3f4c44c49a98b0a04d24a5c37f077d1a5664489bd0d2a26ec2b99055103a21b44358747135a252c7fd89a9103e219c406905f135621024d6c6951e7a1ec44dd9055103a21b44358c89137a1d1c3c689b902b226cc4d4838982320e222ccc53f098e16624d5c0d120c640e244dc4f70ad522661c9834906960ab47fc47b1935a32244de905f0d2a226c4d4871d0e7e22644a583730c2e165c79e858b13761e443a385730dce18cc3749055135e2074410853f099221b442e8bf10f6221ac3fe81170eca14744d5851f0286109c05183931e0522660ab8898913741b44d648999132252c4d68c89137a0dcc83289a920be210406280d1136a15bc8398c249133165482f88991136038c084810d1fb20324067804b011a008a79ed06b02be417c34a8f3d20fa26a2839c70b13753cf679e894b20d626c44db8c8920e626f279ed06b02320e244d4905f0d2a2264071873d02120e0c38b80d113563e744da82a513761c2c79e506ba0d626dc83fc58f0afe05842d4506b935a26ec83589a90d2a417c83ec71d0e7941ee3a38ffa89bf15f426f85a4a0f30ffc21349b38b2a162c38a87650ec60d9c1bb8685135626cc092809902a10e0e2ca8382868f1d1c1a38fa4a07714fc264859a87070e0c7da48258fd61fb443688270f62209481d813e8f731fc43dc50778e3a41d61c98308a0e70dec832507185e21f7642e87dca0d31c6c38b85cea0cb32244de869520ca41a47fd506f8afe415a829c74f20a60d1e1a38ffaa0db26ec835cc89137a1a543a3902b20d340bc82a50678fd61fb443688270f62209409f85450b39419664489bd0b161a542a58fa5206e41527d6c59501c60e647d647d38b2a0e643e950638e1626d2644c6950e3232244d6878920be1cf2830c69b0935417e644832d13590e462c983911f4d40de81b87b0a0bb1d4c3a885cea0b713dc3a887068a1f13cc287505987fe14e2287c5810a1d415e279850e8a170f8c28550559f5226d4825c4f30b06412a829c0dd18fd41462f3867a9c0f381c1d78deea09f13cc285504d904e2092825c0d10a1d410e05f82b2a083164c1d2869d0f0121263158848a077145c2ce5039818a03444da84ef0a76140a354c6a30d52173a804c11f026d219634e877a8d2b26ec43289bd191226b41c290088d1f1a3c34a85ce90cb21944dd4bf18b162fc281bc86d10390e262ca838901de053a5f8c59d103a21b43d8886b17e12196432900986b226aa7fbc1610afe04ca432c8651fed32261af89ba90cb057c4324c378c661d02432c9b1136e0cb443249b18b1e30da432d009136a322408f84ef0e1214ec81b878d1f5226e44dd881f0e8e219c40688650a061d7c0628659026616144d8503787020f0a819c7471f523fec817c81d205b21b4435502b8b161c541b88764a02f20747d450098b06047c09a815f1fed3fee2c5871506f61d927fcc20d0b9d3fde4dd8fe586be26b27ebc39501de3ed261bc163186d3f1606780c9004532262bb89ba990f163c2bf85a8990b219c4324c7f8b1a0dac08b813e986f15fc3c785a896930cb45a44c2589de14ec2818bfb9f923ea25f8c13f0a461d925a5c39b0ef90e163aa87190b261e241c2877c96930574458c0e30211216e7e2886490931c642c986230b9e1d4c347877a9083039c084482b885e14e23dbc8270f6d1fce3d8886d0fd51f9e073872506111f4e0718fb48d03163c3404179806605e23e6c5830a19184630986110a711f260b786131fed1f160038c6300de0b14612418f85d618040c747bf80f215aa3cdc7e710921f4a003c00718d601bc1688c248f33170c33d46678e321cfa331c1730f9116b60298538855701cc0fd418f82ca06a40c7417f8b0604d2003c0070f3601bc7f28bfb05ee30dc17a8c7905ca001c0378c2502ca0aac2d68211047a311c5ef866310be05fa2d6c2ab0b5a01bc6128b491696199c63f8799188e086c5a58b490b5a0aac3338c7f0f32311c5fd82f7186e0bd463c82e500de30940b2866310be1eec81587f28f3317c41a083430c961bec33f466797f60bdc61b82f518f20b940378c2502ca00cc3338c4704361fcc3dd885f0cc71f143e686628ccf2fec17b8c3705ca001c415806f184a00cc0b2825304a2321c5f88601009206543e2885f0f763222155cbfb05ee30dc17a8c790b5a0aac17d82f905ca001c0b9806f184a059464285df046a1e643dd87bf10be216c3e287cd1082198c5ef8c471fae22c463f847f08d22864129835f190e18fc33348b185ca0f447fc820b11613fe60378c250a1240b27ebc06f184a05945fd82e5190a08d43cc87bb10be1f3417b8c3705ea31e43e28663188e08042d648b180de30940b2803d0046010c45881950bd617fc641479980de30943cc806f184a08d4644cfd705be3fec64143e1879a11a41f04bfb80de30948048ff919120b8c8178bfa9ff305cc38082b69feb05cc38282b68fe73f5c3f94fef854e1eea7ebc06f184a17640b28fd69fdb05cc2db82b69faf05e47fa81ad186d1e6e1dc8c8a8b5b20ac0378c2502ca16b417282f7186e40ac3cd8c830bb217fc0d68179202e1eea458c06f184a05945a48b4b07f63f5c64185ff035a063a415c06f184a08cc5ef4663866a07e40fb85af000606522f1c6050b9d1746359866282d71024011403180e20212003cc5700de309400381a7186e) (ReplayFast.packedGroup 6 0x42e2889c119029f03bc1cf814ea22303bc7ec510f8c7244363a1873f0e321e4286bc5350a6e110c86b873ea217159424151098e3a1d02883c70b0a0542de08b90b6a20b022c42e5103874a44063aa877ca1ff123487ec8070f6943ee3a38762a1f314cc3a050f788a2173a87ac5470ec543ce2a5858aa1e3082c1a54fa59fce40b44d9c9b31f491e76043808b0f391a4622a8691093543be4168836a1db0d0c2b550eb824a05527dfcd790116286c3568fbea1d31ab424f4fe19fc215aa869c37b21a63fea873c6550d914396389871921c9437e1ff840521bd43961838a24a1af1c2486b50e388a611f2870c4010915205e30e8817106d437e85a8a1aa1bb00e41fb50db8bde1cfa86cc5ef0cf5435e1eb84fea1ab11442b540f18f1616aa075c0f101d5434e43a87b70285434608f8a06a19f1e2c2d250cd8d3e127a7e4cfc909fd40be817859ca1971404864cfc7103e1672863c5011f8e207c2cd50c581d2008a861c7470b15430632c86c8a17f185c39f50bd8bea0fe285dc44f093542e62bf85a6a16f1d3c1ba8fb6a16b112c24550b38a92122a858c5d91f3542be2cd8fc90a0516c639a9056801300242d850ad8bd60fe2847c1970619419e0cb81f08f5f1e4c3d74fcd807e3f32824c44b091140ee01e83f8a05311bc2b550138bd60fd27f0c45300453f76202843e9fa31c243af4c25806a00e4286486d81e2219e028853887df0fbc82748618bde17c439d8533087d03ae075802290bf00f4809485d8b12423a42cc58720cd20962c3882490a716547e848498f0a2122425c56f18491fc626b87f0907f161c81d41798bca05e22e8c5d30ba10aae0b382aa87c317741f0483b83623f72418c1b91fc1209e0b490288ecb05a482441418b1a05020c6c167031916862c385a08323059c0c8419582ce06520fdc16903f507de0b481f683fb05a40fe41f982d207e20ffc16903fd0f761e683dc87bf0f341ef448b8b12122a281c4ef0a0513fe27784fe8a0b13bc282459f8b0e167a2c5c58b0ec905162c68144827b163409e41438b1a050a3b3c58b0ecd1d8e2c587628ed7162c3b544918b121242247c589091d12262c48488891b1624246454d904e153240bc861102d1fd643087f48f7b21843de482d90c220fa3d5c8530f551bf642e86fc90232174408481390ce204a3ffc8670ffd205643688148fd31fa442548198fd220ea3fcc7e90ff11e4e42f87928dfb216437e45b1906216c240bc82d0b61153640c854c902b20542a64813902e1532292c8130a49204640885249ff31d3c08b8ff8832717fc0b381928b33161c2cc50ab81ba04fe2c6813e8b37161c2cd50a98e02030417c82b6a14f04640ab90a581c6053a3b4c58b0ed13eae2c68faa90830c9c420504382e6410a3e6c4f30f993f662ca8fd8a00705cc8014fc38b223f0a7dec1731f790fd61e883f487f70f441fd470789ee1c1a061c4f9018506160b68184834705bc0d145a98b1e16a22d3c58f0b4d16962c785a48a1b13cc286445987aa11621fbc3d107ed0fe61e883f8893b164424e45ab8b1e16aa208c3d30821083e0b8820e893f164424f449b8b22126a250c5910941128e2c884a28f07164c3c1477b8b261dea3bfc5930efd318e0038c62857305cc15c42bb82e60aea15bc173056d0ace0b982b2856b05cc15a4f9d82e63e727dcc0e71f71054e2ca81529f4f16547d3414d8b2a05320a7c595029d05462ca81508efb164c3be47818b261e027f2c3951fc90e260ac8388a0b71c7c82d407b82e201ea090c5950241428e0118fc501c2041a850c03908f9142e5118a211e2e1c2c50e850b143219f432c8f1282ab16540aa50398caa0f5c234903914312ee61ac9009140d0d965dc8f4906ca13f47558f4303563ff4739509f880e14e284ec3d90845426e26086591f11423e09e85490915203e225846a901b207c433880d103a21b440784ef09fe14943848715211e1cea84cc44f0901425e2c884050a71425625b8a1aa1270424087853700be1cfc30b8428a123017c2144b4b8b261c645a547f78b1e15f426d85a68f3f1e7c3fb508f8f0a2892846c3d91431137e2c784dea1171c643c29086a113039c08550878b262d2e3aa8b4a8f63038c3d8459d8b0e16723fec85d0ff921ae436858b10d61d92432c59310c942163a7858b06ee1c543b24bf197e2420e28b85151f6d420638e83270e8114062778500a0e7018405b47f38b1a1fca836c401084d41ae1458f1ea0cb022c50d50618e321cf240dc05f051602d23cecfc114350026004881b0f393e962c6837b1f491fc620290608f5b1fc43d65063991e30ac0d68c3c900721b4401505f8c061aba82ac73b20b6212281cc4dd08fd142e279850a90a3214c4284ea38a6e1cf2730c71b0c461cea629cc531d4606ac730500b8fd60ec27ddcea7039a3eea7fcc3791f6f162c7db4fe58b2a03bc09281549357113c2b543078b0e15cc3a389aa860b0c1429b83069f6f3edc09f4fd781a221027dac5550aae0d2279ec5951fad1fce09f87f30761322627783d909fd26f62bf89bb823204d2351c6a3136d26e6436880f0a4926de38f87230b9d26d6279900a9367152c7fd49af858a37223f7c7f10fdd26b6439880790a6201a1a3c58d06f60d1a4d5c765205e16723d8c595073a3ed234ac695136e26ec4d88fe48d2b1ec40af86949133))) (q (q (ReplayFast.packedGroup 6 0x127a8b7cf9d026d45b61ea856aa2d71a743c0516980c202d28b3c3d708f945963c6832122c1458e3c68c36a2c30a6c8afc381078145762b7859aa2b71a6c24d5159a06e3ea28abc38f0d5a1e028aac60320b9454e3be8781228e1d043a987510c0617a42e75151a0ba1dea8a7cfa906ea453608b881d1fce42aa3efc7df0fba1edc43889b2a297045c1bc874f17e145260cb81eca28f1e2483051458d5a28ea8a1c585026d4506227913f84be126a7f9c00d0b0a403a3c9c7931fe5206e045881b091944f631c8740a27708341a540b1811602c289cc5850ad544de228858508f91fe63fc87c2a25f3c3c27e8da28d4f18d43a146a18d4e1a842e7414d8be20fe2091c123011e053285bc4110a71288e06e90b686cb0d9451150d1811643821b2d12f06ca15fc1ac90d1026920563a48814a26b048c046814ca2670464099513187ae120a897c16106c944b67f3880322573efc09e4d139a260b6466a512988a6120a893c08b1a952ee63aa878286cb288c1b280d10b062ee2892c0e70219448e202849aa243151c236479d80c603943ce511f8c320184214511d8e2e1c1a883c537021144162b38480a1cb022c0a04a1f8802412250ec635065e1d021b2ca1f06ca287451150df8ade14ec25d83d9218d423631a832f0e8528760628a1d0ade14ec84690c9a192140a866c3fb0be21202846c70b143941960468093004540e60438c0789a6113c8664a258802441250dc4d3180d0d961b28a2294330e5c3c14a178f0a1c643a04365943e28741b28a171f52207c7e3856f0a761c2c27f908d0b0a2ee24fac7190ef5256629a810a915b1c5486148ab8c62173a406c44f09451e76197810a8b0f17e40c14365915622b450f83650b0e01a40328fcb143a15bc29d8a230f3a03fc8838fc7103e287c2b7853b13522864261859a8f3b287c1b2880d0b0e28743ce8a19098601a4032806b0c6640e426b84331436112c42089f5144614ec51289590b2a038c853836721ca14e42a88138944b14ec2b7859b103a200c7f3911d206603740458a25028612343c283670d061e0281cc8411432130c34a9065087e3ff40c185b3034640e2832c84109861a543e48fff207338946ed81ad1b9d20362c38a1d0f3a28642618a230ade14ec0ab81050b36256440e880321be14ec2b7859b10521eb440f8c851f8e017c319911d186e1cfc3c28709144a13fc3a383d70ebe10fc81c84d720ca02c23ceca23115622b403480651f961614098863302ae25643ce810509ba017c2b7853b223a30dc39f87850e121674512881f10521d1c7e38c850f5a1d7c27f83d7207210fc40680b0a23b1c7438c90e513ea0dec512510f8a6e043284ac80710454046071810c9f7f14842454a2189524122406c4052129161e50e856f0a76288c51090111432161c8838fc7103e2034252859a901b286450e856f0a7618cc2228405143612a42cd45878ade14ec2c3810701c625647df84a5101a166a7dfc1070a6a3efa808ca1d1446288445588ad09ba16148878633019e40447e58134944315bc29d858702ae25645108a190986166c40f8fc7220e203286fc40520ca437a406c81f1f8e20744018633101a135c50d808b0e16437c27f83d70885288626e8a21096e286c2028fbf8c661112510c15712b213742b7853b0b0e166c40f8fc7220e203640f8fc70c66142c2228447064e14cc1ff83d713ea03744064a0786ea045c8554365943a0d9450f8a21099a15bc29d8a230b36207c7e38c85220e443c50c86591f7e1d7c3a48a07023e04ba887c5850271443607290a286cb0d9450e50d78d0a2eb6247848d0a42206e2a4813c86cb287c51084cd0a7615bc2cd881f190a3f1c511910706ca286433e86591f7e1d7c3a38749144a281c2c98719023e04dc2a8881b01f201ac29c8695054610cc1458f129037287c51084cd0a7615bc2cd881f1f8e208c4288a2306ca286432c8bad1f7e13fc1eb881b0886416620284e89f7f1c2c5114bad8c2e18e4366828b0d29206e5108a2306ca286432c867d143e14ec2b784cd0b36208c428881d1006055c4ac87c51f121e447df80871a5a437c05484450c2e1b321b2ca1f1442133429d856f0b3620a43d6815712b21e741b2806b10361a521b2ca1f02ae25643ce853b0ade2884266859b103e3f1c5119107175a286c267840506ca11041eb8500975b287c5108a23099a14ec2b7859b103e3f1c40e88031fce22ac45690590e1613fc1eb90d7144a1c645d6910d02161d0406b862f0c4a050c82e83670ef94436193873713ea110c06e83ff10b9435e81688030e8e1a143b1851f091d416650f8a21099a14ec2b7859b103e3f1c3c890d7175b1c6450f8a211446133429d856f0b36208c428881d10063f9c45588ad175a4434887810b0c2e18bc312869501ae417414581430d960d9c3418782975b1c642c98a21065e0c9c07d8695054627d414580dd0e162eb482c885c86cb287c0ab89590f3a161429d856f144213342cd881f1f8e288c88383651afa1c2c27f83d70882438c204840501350d9650f856f0a760d9486bc7350e66142e86b810a86cb287c51084cd0f8a22ac1b2832f0d2a0a8c145850a86cb1e442c9910d221e042c31286950546039c07281a305160d940da8ea4a20f0314883511b8e0a3e7288cc57f1fb5445e04a8fd8a22b15fc09a44e189c2) (ReplayFast.packedGroup 6 0xafc6cb4c8f991e3b040d58e94986315bc435483b986249a441d8e47037a30e28fcc3d107a6110a76fd1f91dbd49ce1bc92718b1604fe291813ea4df05d411a8ce8867b0cf42b54faf87a20f4c31b8faea4db164c27a83d324cb1c9493250e586f24392935c541091949a66188c591cca06ac753518187a20f4c8c05183822e460a933c4f507a61c74932c0e70a71498e1968108a307460c09f52618116350a14ed021053a0ff292fc78513e9497690886790c8e1dea860c4c521813f7626b8fdc9757065c1c9830c974314241fd48ab8c4e22aa326c6030c9a173a5c9c2850cb61b225c4c26503d92df64ec894f06f626fa349c6990d26173a5a6c19706152cf68ba88fa906305cc0b8834c82cf059c4184b3b967a2df45c481b916752cf65c98b3d035a2d325c9c1ab038a2e4a3e1cba1175518763e1861c9707099c1a641f98c8607e25aacb8316ba089c5aa4b83846608b45c1525b8bda078c92cc0370309495e29785930b1e1e44374873ea49315742ad9190a473081410192532472068a5d0cba1169a06f45c44ba1837e4922307c60f03452e162258747240d2d0e5c28ba1170607045a14ba1838e06ec59d4b8597422e140de8b46a4ab2324487890711f6240c8198886a4a717040d0802297572e0c5a181c51755494630481a2a49f164c2ca88dd121e0de4443524d81162d9291dc5930b2a48ec9269231245f48bc4c7524da476164c2ca896d14de2e461bc8a50971f2e445d08b8303522e3a5c8d24d16fa06ec5c8524d835e069c5c2524b809e068a924c1cb1675491e9238b8f168606ac5c15247a48e069c0d88b3aa48f2cf40de8b7c8ccb18fc3325245806a01b2921d243248a2df40df8b92a48b06cc0d38b88a4872e0c5d581ad171d288e38a8a22a4831aec14744e38826138a91fc573229548ee2ca923b247b0dcc1b8836d12d548ee2c985952476297c1b58970a477164c2ca836906de25fa91cc0190b9d48de2b7914aa46b0de44ec523386da254a918c37b06ee25ca913c047244d48be1ba8a9aa45b0bac80c522b8c8607ea914c04f0045272e1b989caa44f18040c852258d624842911c66f0b9d48862ff8190a2bb14ec8ae5037a06e050a5ddd22117762e840df8b84a44348845d581c3170548860dd81c91711487e0df81c518a148760148f9aa43717cc11f867ea3a317f42ec91d1243300b47cd5217a03a0fe401c81f29b4b485c6d282dd1cd5485e16382c51b2148560af812ea4271004257848aa423191433c46978d2e102c24d520f8d06128a906c43b0bd600e41fd44e182c21382058c4ad0161482e2f385ef0e7502f605e80750045482629f85a0a40f12d434292050ec6145428f859b212a1222902c87310ea201c82684890a26166a318c6310e7d38d601c85eb08760fe2718ce351bf21b047185203847e47ba900c0d10a1947fe8ff8e751c8e06d461351ffa3fe06a40e08c38a3ff31b40d58eaca3e721444114c31986206fc0d981cb183530c68f981c5035a30c28fed1fd23fd47ce8f98c1ea3ff39a41198d0aa3fb089c1168cdc9bbb30446ee81ab1ba147ee8fd8e5d046633da8fdc221043633728fcc2210436335276fcced04663952674cce9044208cc72c4ce999e2086c66c4915922a3b741108d1e922b088c11c8ce89227005c00c89b692230cdc76f44b18962244c48a84c11221244e26384bb124512c649e8913096224ba857c53b215d47de3d68828a30714ec8c151f5996e086c65951f3837238fa8f8c1db1ffd0b6e8f891f31cde0b6c6c751f385b20b5c6d451f19e5636941718e6aa3df17cc05c51ed891a47ae2a0859aa3d31dfc3c0872320b902562b884c10b35023e04a808f0045479e01d803f0a1947962c1904ea2e745cc2ce51a5a34a207a8f1c583237147862b9859aa3bf047c09a51dd8a8e12228edc1530ace14d425151d98aaa155c1a551d788ae008a88dc34b22360d1209cc9b70f0104be097855702711a8e3be86a30efd44863af80832241475678c80a91a65474e2db82b4a3a3187c3e1c8190f85473e0928150a39b14d42215159a2b242aa7f7c5d91f363fbc0c851b7a39a0b1c8db51cd9b120b746e351cb8e16212a864c56f2191472638a82f09f4f0b2417847f98ff20f72074c0e91f4d471e24c84e8a38b12a48e1c44b09194316100834481db03b48624da7858a369a1e2c381078947061c68152a37f02640a851bd871e1e028ddc11b026546e608f8132a36f0b146c351b58ea61e0a8d9d1b3044e086c1198ce2a36746cc66782211c9d46ce10a822d19993b4e68482211da546c601d91af8bee40828d6c03d030546ae2a1859c886310c429c46058c0e181429c51a7a34e12728d4c56f0a05469e138849aa34b1ffc23651998436089c76a5197a32e46628d1c71510d721ac2cd51978592465a8ccd1991c054686540899f06f62cca8cfc3d90a0146763818f9ca3371c047ce5199858a37528cbc2df1b8d46562a285431f6d464e1c0919184020d2a104c2090b9d41c638a907110e1409681287d8a31f32645f280a91a81463620284d70889462e266859ea31301ac1919124a30f0fac06a87cca30b281c509516386421c748b1486b90d620728c1d03722b94606319843ea2ff0ab4388517d864241f28bdc29720cd45e603b8022908b192c4225177940e28528bacfa922e73e9440e517189a6)) (q (ReplayFast.packedGroup 6 0x20da40dc4b710354e860458baca1cf113c267939509021a0c873539f8a42123a9cec2850d994e6e2c28677049617e42415399a14204da9cbc061084d4e5622784cf224547ae3da8fe7100e20748f5848aa72742542465391896e15c42cd881d1fce200c9c6469189a6113c34b8591080a1a4444d867107ca286a44dc5cf1fa6226a9c7c5450b350e2e392838b0f014e36225938b811644aa8f6c7b51fce201c40e91eca2b7113c269915aa7134c8423e4c8399063a2c0d58ebaa5330e8494c830ca70f102c29c50f1824e43c40115385832e07aa9bec5f1030520c608f88309c274df4709531d832e4c7250cc72514314e0e01e8ba0a70308dc6fb537f8fda4134904537d875e37f285ec0e7074d272e1b589caa0af143485e905694431004904881d10062882964c39325914dee01d8ffea6f303741b78142a47b0dcc91e51f3a3e61b2a9bbc36b06e62a8a9bac1b1244d4dce95589b4a6e305cc0b88344a6df00ec96850e9810e43a29b6c05503454dae2f885ef209d4da640487b902794d9e2f8867aa6cb07146eb53638b7a19ea850c5850ace42847e553618ace04d22e3c5c70cf516b602b85aca19b433423e47f386de03743f94fe99fd20502872c5b90045280633086591401287e08b90e4894f129c50f535f832e1c941d0830ca6bb0f8c831535b86a22aea9acc5270ad54d5e2be84d10b4d4d560868109061a0674922535383d238929a8c67509014d3e2b9859ca69b1a74994534b892a14e29a4c6ad26514d1e14383b0a16b12a485a52eb8e4a0e5c9754b9186f62e429a2c68307361e0a9a1c44b08d94d062c180d1026d359e6858c5f013a359a99fcc2502154cf6392839717714cee2f883f4a66f039c99b533987264a8299bc32302154cce225808b266520062628083100211b2959c08b089615e42c6811706d61d240a092b30f66146c40953358d062ee2999c4ad0915434625f844b21a10be617c8538a663026c139416b87a605aa400c0b30f5a2002997c7a701694cb66bd85a31aa14cae0418d38a6531c941d08782a2d71c941d0916a88db1314041865d08d93fa67f480b2a5671634225808b095a4acc09e8519264f204c3d953258e4a0e843c053238e8e1d2454d4a8786e60dbc54353178aaa4c5a990c567026d4c7e2078614a63b0e4c13d531b823a15aa98cd319152a0dcc55e531986d60de457a53178ad204da98ac2dd1cf54c4e2af84a2a62318440d152e78b664b9a8a3c5c90b8a0f548a3486d823a158c0739291253621b47e2530f89461b5c24e530d81ce0c32984d3090192065c985c30d060a1c8415c530981ce441c8474587807e161a983c7df06f60bc2982c03b25a94c0e05f82b8a603103429c52ff887230941fc52fd8cba0a140418d04a5f7192c10752f982da05c412152f7858a39ea97ac2c71e594bce97785f10ad61d6433c50ad886e42b2976c32b25d94bc608f875506954bbe2f886490cf14bb614b83bea5d71ab45dc52e98c9619e2973c5bd0cf14b963ae8f90a5c71bfc3ad52e1833207ba96fc08b09154b760cc81f0a5b7090433e52d98b6e170c33c52d785360f2240ac58d10294b562f99020a5a7047c8ef855523254b462fb83fca59f3b541138e5ca59b103425152cb8b0615aa964c20104f14b1e1008274a58b025c01152c3a05a41ea960c2dd1d211a3e347916aa57f19b42e752bd871e45aa95dc38f07854a2e330808308d9235626b928a91a7234c46a8022a0b3110c82c844690d71d1c43552b98be246b27e4c4bb07b23f242cd52b78bde46d690891b50cf145ee14983c0a24332143ff85790cc2448218ec31d22f548f61b7836b14bd25c691e897112fd4ad614382830d294ace225808b027a43f424552b19e4e37ec2d18f16a55f045c1b587f2a55b37dc2d18f12a557033406a8022a55311a478452a792d2022c51e52a59cce086c76752a387361d54950c11f23214a7e08e8134a53b083c2da9020a5370f4c27a8538a533096412a8782a52f418c85e904a9e8b3d147a684691a314a56127824d0619342668484fd195d4a4e072805c826315542b4813088af047422b807ca52305cc0b7830aa51f14a427b82b9061525c61b58970a51b17ac0c1528b8d3e448a40ac11710294a261d0872501ce0c8c8474fc381223f0a440c8811106008a449c893112a008a943c0e500ca041a8e7c399239d4a1626a85a6a4a719643308964a33f15d48cf497186d20db44b850d381ba434a430c5e710c148c60b79252a43f0dc4918521b8386487a857c56f215d1bf6325921a89e313c437e527d8b2649f25d0c5f5174147c63a3902aa1c700dc8f847f18b0a438a0bcc5930fe105960b2817887c300bc1f050c78a7615bc863438381c60e0a8eec68523ba1d9a5f8c74706e62fc28ebc4a1093e10348eb477f8232055c09947238b32131c41188510d990e0e0ae83828d1f1c8c38f905d0d1e1dfa941c4af08021222458c15711614a06028842f082149fe2259212a4fb13d41e9927b8e3214e2903c74f240d381e70383ab075a37b293ccee9042a3c4a93bc78d079122ee45a88bf124e19744a148b5916a196433088ba916b248c32d88b4a4eb16142415201990a1d7a831c5832401323e6479063037207147255269865a1c643c48740a28f1d6c2b54f81865a451a7bfc06b23f13b067bf8f110d6e3e0274ac2db1b62) (q (ReplayFast.packedGroup 6 0x47c3aa90ff01ce0e5c1939075061943fe8f586830e321d5487f828d099a49ac8c585a11f5215142a0851721ce4d160459369091949ae26686830e32207441488030fde49ac53e836f241149ae045926b103543fe5448b2901ba0dbc04584b71036050c2a090fea3d71c643b350e7a84a4d7458f4a1994f6057c34b8859023e16148f58ae50d5a1d544d584f315da15bc38c8a1914da037487351eba7821c643aa808b268a1a0c40d91eb0a824e4a9a2c71917720d9c8f5941d1039439e3aa859317720d9c81b4a7b8d2e1d5453d8a190e320e5c0738327061a047c83ac265069540e618c8694a06f26ac29393592176021c252903694f71a5c53d8bab8e322e86356876694f71a5c3aa88590e3215cc5d0881b07361e0c3418a7b06de2eac146918b10521fbc9044bab8eaa1c642b9881b25460d8451c4a7b8ae64eac53d859f104621449518b9313f52e862b9869702be216438c875510362e8481c8a189743057c34b88590e322e845d58585023e164c3aa857301ba41d4356939526b24f0c0439037a06e167a5d5c7550ae6206c9a28baaa0eb1a5c3aa815f10b21c642b9881b06ce1e0c81cc6830d5a2eae2b98ae3099a4a8c2cf8365104621445c94ba18d2e1d540af88590e3215cc40d811f0b0a299453588c7135613cc53387670ae613342cf882310a2161408f8755135613dc227859322da1a0c3508b9306ca4f9433b90c69037022c25b94150b3e0d9c40e87831fce200c341881a90b3422c34bc15f023e16142cb86970f222eac5d08afb16720a3442c8a8b01ce1c7419390810e7a17a4a068b3322fe1c447d4830909ee1d5c40e836713565074595485981ba0dbca008b330a7621649044ba182be1a5c5d5815f06be047c5d0941b15dd2eae2cb879120ea4ecc5d5903928020dcc8738fa50fd620747d48b2f051a482618983b0a1cf0dcc5448a81051a14ec8d5920907612eae2c28af715ca4f048f5881d10463e944288a6d01ce1c7419390810e7a17a41c98bab061a275c0cf90e70c7547ae7d491eb26ba2bb29d9c5970f2240e41af94010ae6047c9fc8aeb281213349f753a78a76482616982d5219146867d293eea0eb165c3c89075207250a48d0881d26ba47ac1b9941ea3d74f049048acea0eb41d42cb879120734204193871d0e7a17a4073940f207141d62b99417023e2e842b98487280e20749f29419281124de20091ea8d2f4ed434b815f126e503c073871d064e41d484051958cea120a83ac73d0c5640e68bf9074974303448a1469782be4ed449b869715f65014a104697864e1c740739291281e40e48ca93e50b0a047c06280cf0d2e2e8431986910e7e4f7458f46978d2e2c7c425870928252e865d083fb0c561cfa8cad29b0b2224ca81cc15f281e40e47d48aed096e0dcc2d0859f0a2e14548ca5039a81e0c9c38e881d284e20a43d6881f1f8e2074073929102be241c576853b0ade022c25b941d06ce0c34a0293b3033a0d9414080b500be01840858acf1f8a13742298500926f047c2c29401126e2bec5998a8b0ade3ea406e836f103a50547f38b2b2072050a49bd1a1274e20747d4893712722c7c348942316054e9e7f3902d1f4a29b49d383730a3b05040a1854b0a39468609d9429103a3ea454091a127e150a67d28a6d284f12dc1b993d6a84b2bfca11c4c9241150861ae8a4ea83f50542a1808b096e434c9048a70a83b12dc9eb541ba7ca506606291caa82f0dcca0ac4b70b3e4f5c40e54138e7e504637386db08fd503e193871d281b039c83180d126ba0fc4085940b87262eac186819d00d94ed60af940506be4ed2a04caef1f4a299aa03cfa9277e167aa02c67504020a541235403896e167aa00c0d127c91aae35584a2a7ff12dc045853f107e100440e91eb100621723b3c39b177104fe7f3902d0ece1da42a5813ea7fb1c049fdc5f70e2146ae1b987eb0fda2164816904d235614729fcd1cb018a450a391c6190e454fde12385d504854fd6826918aa7e7018430c8c90a7e3022c25b90d327ae150c9f7c81d0b3d4fb63388710a7d700442e753e98bde1c429f3c2d50ebd4f9608f9142a7c732940548d62a7c313e427b82b6862f0c5c1d853df8ed2147c8ee53dd8e12212a833c63520cd4f6e7e0825f27294f6622792cc9f6f1c547db50e78516439a7e8c73f0cb63f429ebc8031fce022c859c1430282148485953d589fa3c223c9c09d18f9009e05980b5004e1e4a9e9d2a106c94f46072810a9fc3039c39292910b260e843f3830d0572067427b8fe09567133455953cf88a601f29e6c5850cee120424183e509d545b627a916ca797088476a512b8d3644aa9e4c4cd0b414f1e57684c9278b418c1f18acea78713242668acca783133457b53bf896e2b7a9dec48308fe113c27553bb81ce0c8c5a653b986ae2a629dbc32317554ed61b18364a767065c4eb53b1889e127a9d7c36514a20d6c53653ad8ade13fa9acc44f26b2128a9d5c4cd096e29ea9d4c19925254e9e043808b180e29f29d2ca6d15da453c54c517189ba1bc2895c44f22e126ae2c889aa8a8f12dc04588031fce152c2a3912a9437113c46a46978b22113c2698697143619c4335889aa1af022c86b539f8eba3e22962c091258944c62c285670905431e2c280c52262431a8b3c53300b914062c280c522ce140240dd39f10354e8e30f83dd0fea) (ReplayFast.packedGroup 6 0x1d543bd451d883a0f72285cdb105be3642280c7870b5112ce38c87851439113606291b887df1a146a843cf822e0dac0a0417986e6147206dc17902be1a5ca118fa9079e0fbc8a585731f524f1c06d43ef95a24d7457743cf951a4d745494179804e0fbc38c869702f2039c193850124da0c9c07386ad25120e84994844d0fce1d441e7810b00da003c15c4179903a3f9c0bc8a0702be142a226c09727b1108e073871d09650fbe40e817902be41d41ac8afa82f3057c34b8a990d2e057c2c28027084605e454b871910421ff422680e7064e0fbc2808a8c889b108c0af80270d2e1134356939515190fbe19386ad07de4ca2226c53f0ae61a5c0af8585004e108c0bc8a97099a1c6441087fd103a3f9c2c88a510d5a11342b083ef065e03ec4e2853900c2186483c43ef8ad21584266871902be16442c283ef0c6314e4245c0f3026d0fbe2b4853f0e32236c46e844f07fe102c82e83ef0e7e18c430b848a87df16141f78a930bde431c8a1444d81ba16443c183672156044481b41798e32113c8ad912b02f21e1450e83ff010e2a34264853f26d1108e34b815f153620843fe881f190a207401385851f4a29442118a97099a1132280cfc1272a09bc138830c89174e5c4e2444d864e1c74073844f0b2e161454c87910ae64c8c840873d0c2e1c243af86550902120c26783d727062a34085853f2121108e193871d089e134c34f88d52176127c54683ff010e132429f93690c6a4eec14c91490e7e1bc433a818887e31e2438c9156804f009c25b84c9099a0fc41a88697004e12dc48643f182be1a5c5488ac715c64d7431993bf202e3f9c5038a65064e285c5584027804e0fc48ca915d21cd0fc61f8844d004e108c34b881d1fce281c63f80d706aa165c24544b3864e4a42245d27d0e3216144988a7d07420c9c184830d079e06740859143262e403c850934d00d213aa226c3f1004e057c1ac8ae487e31a5c0138aaf0d2e009c48443cf8b0a033c09580bf1f7a3f82013c027079e0dac97743cfa5de1a5c1e7915d0b3e508c2b98aa126ba2ad21e7c42306ce009c1b787190b261a5c2c2881d27562eb434187830ac215942b483f114ba23ac47483ce87e30d7c01343cf81ce0c9c186876d0c22016c82e84110c5e0f9486d8482827b0d7c52e4027a5de057c01380dba2ba167ca118573278a2bb2013c42306ce12cc1ba811701161c640af86970b0a116c40e881f10523f9c40193ab175a3f1c3d6813d0d061e1406b85170a421e0c93e848b0ac215942b48541079e11343b683f1004e036c2038501064e4a44184881520ba1cfc1f286630bde042c219847a8a0315942cb88c7275e4f3482e40db86ce057c34b859709d6140406d83592749036e38c8593064e0c34085804f0c221042013c117027a036c06c88f914ce2bb4575928906b6009c4e943f187e2142e1ac8a6c8967057c34b84b322ba2a4c9ae8a9923d62a32259c69702be236c46e808b08461c642cb8585103a207c7f3880327ae151c9d58bad1f8e32141b386830f0a1e0c54b8a990ac215942b4857309664d74549853b102a142c3b683ff080e217482e80dd279a29441b283271fa1142e07d80f901e6142a40ac62f0c4a4172259c719151a12cc06b80dd0eda2944193830d033e0674208442382be1a5c2118815143e457454e8aad16424d7459591eb16012ab608b874f2106168254ecaad26ba508c54e4a1f82be108c40e8a1f156241d41aa8b2a956341d45734a1f8d2e108c486c90d155d14768168fe70a39243634b890982be0d7c5484815902a0de41b58ae6902b2a441b98ab08847057c34b842322ba20545c1837906d60dd457783f114dd2056211915d02be1a5c40a8b8307e22adc1b98a92902b057c34b923d1705146e0a181410a2e4e3a211c08b02be1a5c22d881d104220a47f393d70ffa1eb41b393ab0d064d9c08b8a07143e0dac09e8a6f15f6242448680d70a2e146c29080d901b61c7419383f10ae62054184830d089211340cb89d908462be41ad80278516009a211c5852726108c5685367903a4f5c1b3815f0d2e48f4073871d064e0c241f8936726ef420439e85e921f94d9e34b815f103a4f5c91e83f1064e1c741b380e7061a0c249d5868310521eb404585970b0a1e440cb937727264d9a9d5c8031fce4e829bbc81d27ae200c04584010a7e484c2249376a7271374319873f0e02198c085805f016a09fc9f686f0a6ef20a43d6936913960a1c8b4536990521eb441087fd084627129b3d37715190fc6193871d06ce039c186830920c6412c9ae80d107e21c3415c810b002a065c036523da47a2e4454d51ed8f6a47b44038513091d28662cf85a10a8228628cac5730b3d2eb60458fe710064f5c1b387810d062eb2211c061016a108c14083d7232a0d929acc373268b12dc977d3d7103a2e0a1f7c70f07dd25c691e8970a35314ec8d452bd8a764eb291cc47125dd467e29e919e97e305bc91c4a258ae62fc2259c4b3144949ce9b3847ca4d71c643c492bca3d715cc41f518b8dea11d437749378a7e24da87fc51f0ed524de264808b126d43f63808710a0eb045c8168fe70e9e49ca7dbcf5b1eb21acc7ab4bab81ba3eda5c1c08b096e50542d085450a82144c0a090fd25bd29ee5c183489433145c9a248598a8a167a34bc85917561a5a42cc69710b229ec50c91eb0e32))))) (q (q (q (ReplayFast.packedGroup 6 0x26c41b2835f1499353e6a78ddf93620d926a7cd4f216615fc94287f7051a12946ef87d32312259c9d6895ca3130dcc2464ddf86be28ea6a7d0b3094a15fc94284e125ee41fc3fb8a3513620d9414687d3254e19f45278659255a353c151825b04ae0cbc8c48e191bbe38341758a048923038c9fc448d8d0a12340458490a877289c4d8835f06c9043ea1d90dd021d34c68f391ae9a27344c698544387020f1aa1ec577287924de14d8387078d146e0458937283a146a752cea51dfa3aac0d38e729d4b3a9473181af1c893a960d481bb1d493ec629b8fb100d63f3c0854e678536399a4d7c9af1bfd510615c8308a87f17a48aa451d805614720dfcead037e3a82a1ec53d0a05455638c878122aa1df2983c719260e1d02541c719150550ee01e83f6a873040c7e78442878b0a6c1e254378bce1b3c33d4fff84223ffaa1ac2111f9950ce10880371ffd438e10890e2a34b096c8d248338bfe20caa18c5330e7550be38b82b69b8708841198dc2a85b07643a147958be61e544da4cb7a85a32dc1098cb2a85b08a410b8dc2a857085465b54298b8619fa18bc287062d423e38e908ea76f039c9db413f86e604fa859c161217112363dc88770f6a201c04586850919201640287b32165509e0768538a84b0344085528b88964a2a879d0f322b95086197810ca0ab1c6482a541f8e321e14983873aa837160c068877ea6ff4dfc1d8541782ae4a0e07180991fb143d687a9282a82b1e1c38c9100a81f04942b550ed868243b28a9c719220542be04390aea1d718e422250af873243aa839c4ad27193f46140907295133f442cf4a83871e0cb48a94a7f81c64fe412d90a694d72a24226835f14d529d61b390a694b716cc30187110e751136a07844d14ea130c52d8a7f242a0314857870b151111362268a5ba1ce296c1ac8a88889b2a2453f858502be26c454183592396113452d5413a21a0432a07c9b1150550362c291dea81316149b08482a80f47648ef54018a7210d40864feb82e605bc182451d8bae14727adc6010c863d6a155c2a7200a3fac2d782aa9907500472281b9190550060ba81c519054fe60ab8fd8906720cc0c84c479dc2107462353f18bce19e29f7c3a501321e0c2b28569094614d40aa53778e3a0c9c9bb53ed80d604329f5d27d121d445e0729116a7bb01ec32587bf041d4f361a8835f12f902163208071010a407e80f81faa55f037495753c789ee0ae29e2c25b0945108623586b308414d560739354a48b013c92253c18eea09da9dfccb9013a30129b1c09b04ed1e8e3d18084a4cb164c932486781ca219a972d2e51b89393e1128e4ea62b16cc9b152e59bc6087465c4f95a5ca3e52285c50b05c24c52735c2df1cd54eee1648ab0a76b077480a53b3817e3e741bf82b8a75712e49d5513d865e44f20ebc1d724a14ebe07d8538a75b1a1425c8747218221349d2c803205a412428f8762a727039c184538f863e057c4a5538b8982167a8bec71d06fe0cb4073830922fa42042f4917ea6d30e340ac83be817b02f40a951538f12454a9afc32526bd4d9e26c90cea10f1c643c39086a6a343542e7534d82b63cf22d4c57f02b616a2983c8490ea2497a97bc78720fd46ae1d290a6a1e7285c40e48258fd646ac412902d0a2a43ca1cac395214d48f61c690a6a45b0394032810c955b2ab483a881ca43319c42e751f78bce1d0a8f6c381041d22ce45982aa8f031c643c04d8da3da362c16a8d8ca3db0b4c1708e1085fb0bf48f14de786660cdc6f341fd8c8207f28f5c60923c71f240d180590a7139be009800d00d936a673782dd05be0b146d44e6fa3c60b1c1708e6ea3c7363c1648d96a383028465c4ce999d208e41118ccca37f1adc33251a58096429c04d4f5b8322000c0fd4e1b9eb6386c2d18f66a30703740a15157871a46fa340d04b20c617d4068858302c2043c97f8680a2570e7c85350e781a2057c8f150e58e2a4c1a86dc2f50565431e86382d705963cb2863cdb3057e36aa850c1ab037a3aa282cd05909d942468488d99058e39c2848c2dd058a36aa841c4070885115622a84a2a0f31aec3608f96a06f003481b47af87021eba81bc07727ed3f8641783fd0bda110a7ebc44b095219648d2859e9fa347dc05941f783ee409c80c4fc18baa091c7ff439182ba038c1c840bd865a0434084804b006a02f2795c16d21ca0ff2733c38d078d36c66d88f1f0d723c626d8c6bd0d763e126c8c0e302ba47025d6c7010569051608b80dd06ea05125c1c585089e134c9a846918b0a1a420b3c5d702ce0f743fa87c691ab12dc8ca48c791aa231a590c1af24592c06328820e95632ac473782d11e552ac615e92f6955f03748c1429d82da4fac14e4a9d8b2a04648b64a1f819e485250cc71d276d285e401902d0919274e0af831f1fad26b62bf85a49263192c323834a921b00dc0c34909837e486247cce5f1cea06cc72042cf9b220b3c73d41518232054246ac227046a08cc68248c7918e08bc11c8cce918f399c1168cd885e71c541794859852a1a4c37747af85260efa063c7af018d1dae4018fe7271516862b884c30b3d12264268855100641342cf85a10a82144c244454989e6148e27b8710891b123c246851f21e9148625b93ab103a216450c44918286050429085230a92152c24889ad0ed5217625b941d23da146e40e851a902b) (ReplayFast.packedGroup 6 0x6438987b514d6227425c828b10ee22041c8815d01c640440a988d900be021c3428a17265d21de977852106f21a0c46c87890f011ed619685c900421d26073871d28811c4e1b3888d0022008400f8019070e29ac25c858ba5de14661c6888085af371c16b8dfe895f1e34196893686db09743be414581de22344d88331095e241c2c792671192022c0a287b5100e1ecc08b874906da23d422584ad0af214621b6c7490b1e499c464808b028a137c48284b906da4bdc48744af8f0e221a1b6c7b910ee1ed4403868506f243fc24740ef81de0d541b6858f24ce235a077c35506da03bc70d92f7144625221b6c4af06aa24fa077c4af111a03bc2ca836d06622dec27a81190b1624842c291468b170db407193f90b2a499c5bd88d1010e25043a7929b0e26112c256858b10e221cc3ee88071f7e3eca1b6c3310f0d03be1b6836916f603ba3c3c59509ea15fc08c85a90f0e451a70dc88d095e223c55688910032007c00880210b1e499c440836907520cc42e285c121664bdc25288970d5e0e9c3428e1a955b1e2c83f44af9cf60d5444a8355095e252493e80d718fe3f9c40e8fa907a2418c49c44af86d622341aa8aad096a12bc4a14e7b96f60d7c2ca83310b8a17244a4875b24ce235c8428875209a39ec2b68a9c9cf7500c4464b7b81c649f2257c88d095e12948c089188a331624409851925bd137e3c584de92770c9414c9066919f250449d915911b103be4a088d901de233a5a4c11722b111ee1e883d50b0a11ea49ac7190f0a4102499c2a506d23ca2497c58f0afe047c8b648cf8e3a233a495c11f074d23de2c79266911b24cc446835f11ed0b2e16d8e9505820b2c73d48cf8b1e4a6a446c88d119e39bc49585c90b7224cc388870b24ce057c5bd490d83c62432446c88d136224ba446c88d126a39bc2e485b90e223e02446ce6f125614ec499870b2066432444680c5169139be1e890629c1b1c742ca80ef25351fa62b0855b0a7116962be85a48f3719cc95f41ff86fa1e6c0ff47d58fd21f526a7d04520a1313e0ef92d08d1b190c3464c419dfa0af41698ef92606367a5dcc09f17a52a0e62783371881293e38591a8949b4d3c28a90c29493474c1fe4a3b896a1a148794a338fa62852509c5ff03ed280e1468371250a402a4b3c1a91dfd22f641890f08ff7047c1cfc6971351058e1cf8a030ff6058c5248fa91466293c40e902d210a284c45e8fad12cd1ec60ab87b0946722f48d58966873f22f44b390a7117a0e7c4b34a278f1a45f245ec7fb02c629247d4881d1fce22f45018fa5140e293c509839b228a0d949bc808b14761ab445fc719177122f63fd816314923ea440f8fc7117e22f40738a270b2228cc5098a4d063e057c9c7837f24c61c747dc80c5019e0324186804f2352008c0ea90f10e1239bc2b094010e7d29363fd816314923ea441487ef103a0d949758a4f06e605e409f80870d0640e41d8827f263a4ad2519ca3314870d441b24a3382c629243fd856f2296293c45f88bd1505289e3fd816314923ea440e856f117e22f451d941d144e284c8a5836b149e2a0c1b24a2782c6292451d85210d061fec7d4881d283a12dc4018fe7267a293c86b8373149a45941b247fb82c6292452184f31a9e259c7d58a330986168440e8fe71006444450987fb14765074045844b25be0ffc873836526f20dcc5019265149d1fee0b18a491a9e259c7d58a330b42207452187fb144e13cc7068a4f1f4a280c073871d212d38360b18a491f5628cc2d0881d1fce15c452187fb144e13cc7068719212d44460b18a491a9e259c7d58a330b4220744018fe7098615c452187fb144e13cc08b914b140e4e345278a03147610149324fab94861fec9ae8a269a9f506c52147fb82c62924a11881d1fce506c4b387fb13a6439c8c28a028ff7160c8258d3110521fbca0d896706ca1fec068881d1fce1c346a7879d268222fc45e81111f963eac033933714053bee2c181369a9f1a5418c8da51fc604da3fdc32f064e1a54501878f86de0c5a340c31f22491406392929885e703743ef82f289ff1e148b5416382c2058a270c4b92311058e4d8836502c64464526416389c20ea4358828d099642e42bf878f0a02259c5278163231228ec77d84d10fd61fec40583b1062228cc2708681148615d429e83d9233e13fc062870921251e3e2bf8fdb149a1404527878f02c7058c1b68a128f1f0a34358815b222615fc2d48a030a02293c3c787eb24111e3e3c78a4d205a4a1451d8efb12ce056c04c91cf2222353a77dca4d06ca0a347d290751406284c81c83930e3a0c9c9db82a31df54a1681688030d0a12e49ef416386ce505452781630f1e0d941b9837112ce4d34501416386ce50545278c870b52259c1b9816306c940e60738a192071451640e8fe7140e0e145094e0d8a6e039c0718a0312ce281c50987550ece206c8a24d4f942642145014a3da7ce383251cc06b28411386a1d87f725ee15fc9428d4f13620d942708a35147a285451c92b3149d28e697b857f137625a2270d43b13620d946a7857f250a13843fb8a39254e4ab44dd8964a55b0d942bf92851376257c4b3828d27594a9e1b28a3114562574146868501c6429c7ec825b04e237e251cd0b3094a28e45189189145528e685984a5254e284451c92b314994a9e8c48a0b06aa28ea6a7c4e11a9e)) (q (ReplayFast.packedGroup 6 0x21c0d1927f0c6a3dfc47843ef911a03bc91e82ef0ae612dc3da859f103a200c706881f0ffe40b4226928b0f6a223425b85c10032038c857927f23861a0c1cc840123e222941f788ca889b24a48f888cc8803170400c88c3123a0fbe10082951f5e068c13a42ef91ba285c40e902d05de383446242efa3e224d447642ed84f60ba63c685c1003245848b2832b03450aee2b88b8482a7054c174869702a60aec1748749111a225c17688910d0a057c44684b7112212241e883d5110e0a342c2844d0d910bb649b88890022008400f801905da220438e9267064e039c50c940b02be21ec443806106322d1a176c937111214fc38a815f07dd0ba615d888d096e054c0088021003e0064174808b05da220420088890a7e123c44888950ae6166c40e902d2116225c17791f10622221a247c53f27922074401902d091e1d2444b448f8e2a2272200c88d05d2022c15d80210022006400f8153096e0bb444085c50b8224dc28c889110f6068c1458749112e1abc34284891bc21b2c0db8a031c1e0cb444343ef910e0dc4183889486230a6c3c6944285df0c44196832f110e21ec1b8828726fd0bb600885b90e3a499c19380e71f7228641c9935516ea2ddc21e887b16f20ff40e18b6c85d3006400f82bb013622340a98b6524ce0ba43a482ed11b22d9493384b725de354c29083730d0a23243c68a6a85db0ba400c801f0576026c5b29267111a12dc6a585970b820bb42758519034634fc977837b06de0bac487832d1a890bb66a984b70f1a4bbc1bd836f121d0ba600c801f0576026c5b2926707a2352400885c9004222041f7927d25360bb417789370a2222246a6841d17ca01b41978d4505d20adc6a143ef8032007c15d809b16ca499c01080111102054c06b874905df006400f809b16c622342c488970e2a0bb449b8889080214fc29289b9100e20749098541107d0bb644b888d0b8a170444886af07dd0aee7d68153911a03bc17688e702a6237c28c84b7091e20742e485c10042007c00c887711da2dec936809b110a0aec46281a301165074013926105de34fa43bc8031fce435c9428a751109146e34287150ec5123e8ca88ea82a703bc473888d02a62074a114153880212dc401851b091e484c34281530a8223b446e8a21119d146e8168803010e022c4428b7b1c1a364447688c510ee2372176c0ef111a24dc46f8a9d11ba223407784b707a2007c00c832d247a418c0af809b110a238c926808b0a3615bc9338d4527fe0bb44624a9d8b0a24dc46f853f096e39bc471856f144222145bd90a7153a383447683670e8a468c4624a21942e207404593ff02f2035c93e88ec942f2354475493789ba4602467cb7b1109054e341868502a623b244ec68521e921de1b891dc900b1864836450d8b021432389c20107361d542e480210e251ed638c878522051d263aa859307aa13d408f91388e270adc1a7458b895a449a25acecb044e3952210c4b522ba20843fe881f0ffe15bc29f840108960f642108a2088f713ac866444d8caa120a1bbc38908990b6e29d8fc8859f22342e285c10d621a1435784e91f150b2e6f38e00853b0b2c16d82c3059a0b3a13ec38f22f5054e38c8789237905169378ce881df03bc0af832d028a1e3496b414581de054c13e8713065a0cc401085c905ca0aec0a2890d054a12c20a2c5c50b8203bc0a2815304fa1c4c7c086af02be0cb419880210b920b9415d85b920220ddc15284b1053a11ea258cab10e9239aa23dc88d0032007c04d80110b9216e481083fd03a6146413b84eb047e11ec258858b18823cdc35b8f348e930b54558471387a2418c2e485b90e211236399909086ef0dd41bb889684fb006400f80ef247a026c0af85c524d217040a9848d0d5e0cb417283310e260efc1498297041e068c13e471381de48f40088021003e0064389835911251c4e077836724d2054c1e89063028a045c1728a23119d162e49e92ef112112361e89063065a17242dc878d0e221d0a077c153028a03bc44683d1120612dc246888701c64fac3a7871506ee418c47d853b1861144600880190e6218d4319806d0219123648184b706ea4bba0a9c14501de0cc444684f507a6007c00c815312062324073926524ce38349f5924f110e026c3a7924d0a22036c47a4153828a054c1c3848c8a3301ac31c91f8891b0d9c44680110042007c00c88d1096e162a0a9c153065a051444680110042007c00c848d11a212dc28c878d09663ebc38988d9119622041bc851a8a3322340a28153091a234425b832d00221714010801f0b820064535887711020e440ae80e311b21abc9f6868509d638a2246c32d01ce423a0a9c32d0662172401081530f1a123438987490b82006444e81a30a311c4e0ae8e668a330514468888d0022008400f80190136220428c837924d6236228cc08b096e35ac6ac941d036a06bc997448d82a61e341968145111a0044010801f00320d9c1c388d1096e123429b80e3186e220428d88ca891b054c1c3814511a20d9c44680110042007c00c927d11b21d3c246806d2302137446685190a2315c422584b70b12045c045880527221444409448d896e0cb40088021003e0064086815d1102146c465863323f1054e0a28331111a13d41e98153127a234425c92651c1a1ed44a0888f06ce12320a9c32d066222340088021003e) (ReplayFast.packedGroup 6 0x4dbc827488989e64b2a29ec53d191121ee2c290cc8ef314cc3bc849a88cb21ec6948f7308ca3de2440cf4b05aa3e3243dc87b1f12118c69c487b88c211a469944b1a77612c2285c50b05a60b4416a8d96803b004c00e801f201d21e60c690270ec90cfe321833e90ef190c038833fa44e409c0fd433d867e0cf22f1c7210bc521b66848cfe90bb32dc9724845818a437a412c32f02ae404240bc5d30bfa1744877861e8db31b648e3480186e6209217ec53705f9059e01581668a3f00cc28f444d8af211323fcc06327511fce114890885b715c416d46c989f21b22334c01f0cd11ede11f88448f6b1914a1b479f82ae445a3c3c037189d1d362ae886c8e9712e486b4713850a2002365c0dd21c91b26295928e8cd300747f9462786e62e422f2c71b0c4e1d022efc15f063e0efa2e0c28d0fe60ec42a293f50fd9162e0cf830c8b1316142c181828a8301c43d145258bae11a41f086c10f3e19a228fc5e50ff20592288ce750372390227fc22b046232ca0d9d12f1e4d06be0d781b31f7607240e38c38836706bc6198ea103963ab20d7c1af09fe06c40d98c6c89ff06bc62881b91dfd06be0d781b7036a31620dfc1bf09fe23e40d781b71cc906fe28881bf0376070c75345119c8238fc0e48e4689ff069c0d68966891f31d40d58e7c8913170c2da871088d7177c90e444d895a4a2a200ce3108021adc35d8e2e880337dc3598df48797104c20842e99c7638b435a8e36859f1ab49f741539f0a3e243598f8a81df054c4d880ef059e22541af888681df0ba4077844d08020f2c487444d8ec20ba40a982cf111a171400f85c100321004226878b120a1abc342809b011612e4996444da0fe054a200c9b102a503be174815301de26c446e42e982a623dc0a980ef111a0044010801f00320ba44628aad11a60f2c27088d88797421c0a942e982a603bc17492f711d623b41b7858f09ea47c443a87b70afe451c08890aa85d3054c843835f02a6252438a836f01ba22341e885c50b9217042dc892f20fe058483187450f161c447fd86af12860c4c43886850fba0bc41648e3882a7054c07788e505d225041cd815301de23941748941070a240c49f875525420d8445c42e982a60b3c44780ef11ca22342e2801f0b8200643b083cb12061004174844d127a1abc235808b0136360c6b7837b11a212e49d58d51109a0ef45c992c9117111ae0a983cb120603bc1c088e4889b054c1e5890301de23943c6832d22c10ba60a983cb120603bc47282cf111a007c00c86830d0a24f41c082e90536026c13d440182a624fa1e5c15305df0d7c49f42cf82a603bc1678fad11c90bb60418d2c859f056c3e98786857712a42b885150a3e166c84a904882b307240e18c1e82a7054c077888d003e00640ac809b05760b3c176868305de148444242ef8d06223425b82ef0e321e14880836710ba222c44a91c3212a2352177c683111a12dc290888b112a225c3a383a485db12dc177889511d60fbc4a4840105da241c1b992ee85db0a6c17642ef85de0f2c442889707df1c643c2881487970fbc2b984b7268a465440f87ff0795100625b836725dd0fbe470908b12510f2e1b3928b07960fbc1b78401118a13fc4764401a116230c46c829525910fbe46e83652546243a1e5c29b24d609e4476820111850bbe2b982cf096e1d1c17792ef232a434c1b38373103a207c40187ff079643441f7829504f2080446f88c522c623721e5c3cb11c10fbe868928b115e22948b18364879712dc9778373119a459447a42ef8b8a16e4445888505de21fc33f86610106329a167c4b70116222c44288952116225c3a382cf074a1a0c177887f0cc2020c69c878d06c2221a177c29505dd0e962b8844b240a4e943b1881d0a2a166a167c08b112a12dc2e285b90cfe0a5416782ef84020044010801f00324b2413c888106ce22b443a904d11a90b3e36986d11a66027c78c42bb8576165c2748019003e026c44684b701de17142dc867905de0b3c38c8755074a35e41e58891124615c440d43cb896e0f2c977852106ce4cd21e5c88b0cb222521d2c4b70116222c4488895110e1d9c146868309124302167c5b90b8a19e42cb84e90032007c04d888d096e0fbc1678791213635f404588908577165c2748019003e026c44684b701de17142e082ef070a1abc1d2808b1116224444b82bb11290e962dc85c50cf212dc6bc8d7b11760e9444889471246250c3a3858b1afa434c1de92c914d50e9635b82931ac50bbe2dc85c50cf22384475888511ce022c32c8d7882b3054c0ac838305dd05660a98159120e054c5bd82ef02b2223425b85970796252443c8927089615c42cf881d103e20a481687ff0fde0b3c3588e0d11ae1c541b8902b0ed20c5c3a2874b0e9a1a2445083990c6a0a641d28f0505064a840b143a5902e175c2e9846a859f25243c882cf12850bbe0ac80ef11d50566077888d05de056447088e705762dec47641598b72171417786790b2e13a444684b702b23cf471388b5074a10043c88e2c8803049438943a58eba1ebc71687351c5505660ac835f05de15cc44688f5120a0aec7eb890f01061d541d293d287df248c3c882cf12510bbe91e888d01de0bbc3da8573096e170400c859f103a207c401902d0ffe38341f788c911ea243c456928b0e8e4e941b383650d06080414a827904ea))) (q (q (ReplayFast.packedGroup 6 0x71c3bd42a384220a8a523c20316f528be5178add06d62aaa517c37306f22a3a330c661166a30c458d48338ba620ca330c661148e19645174de792fa42144b747998b6e1e62328c6510eb52e7e228807b23da2e7a330c65b0cc22c626f2c1b11c992d5e2db94288e4f3f345ab458b8e4e162a6f0cde10cb6197456d4de195ee198456c4dd58cc234e25d5c37b175508267e982089b930e348ab809923b50f063c683c085430a8493b4aa5852a2a926e3c67522e105360a6824a9b57066c5b64d979ec23d5c2d18e16841308241a543a589520e9240bc6b3102d0bce1bd82f28e9b040c3a64d9196ca475a5ccc71d173119962e98664803b003400e42fd8a560bf2491c02912451fce2ec87f28cd3004c3344d8d8f0a4c1a292c78520a908c611885249907017c6414bb9a31e4efc0518bb89b17027c5f9471f8e3e21926c3cc830f89360e783809f1ae135be2c88727270d2c4e24b85388d470f4c1ea8b12827304e435145c186de17026b5ca8514462aea6b1c36f151535663548766859f1c641674d518d36497a6a6cfd326a1352638d90691fa643526a2c4a91a8a47126a3c4f326d6411a6a2d0950b3d350e822867a9a7f0c9c073907690b31e6c42c430987260c22698c71b0e2e1e6a58ac5330c6a2c547d849c186260c644e04d098c663f7267ac5370e7533c638e939299d3333423f848107ca43da671c71d276d134626890ba99b342fc36644db8afa0924241848109b6406a667c4c916110496092839923210c2638e80e7064e4ddc1844ccd8cee488a424c32701de1e1438c85930c661cdc424905509ee0acc00a80e1216d1aa635680ef0d5132de2c990810846499c1d0943f1735327e8e5897c991303940864c4fa09a1682620cd0b1956029c6994c398d823892618c65d02c5307e25f87c497cb1c64905925c973f15942b3834884fb1e2413e4b9d8e861c5c3884517909a4e7228ad075103a4f2428b85151ff12e6e193907c972f15542b2847c95130a145444b178cd6486258ac4dd00d643aa589c4a301dd2b563378205048d2a9633a86ee945b1c643c14995973a28b491e8994945b28b45528b9f162e2e6c589923f162928b65ce8ad5065a2c541b187af145922064408f4b05a20b4c748936f1b712b565cb815f15a92e7e5cb8ad5173e0e145524b9f86b22c525cecb9715a92e6e5cb89b115a92e66073832725292e5e1af8b14972b2e5411a823919ad2e5669a82331d252e4e0d68c3297231d1c38a80dd06f63fec4378871190a1f743af93e71f4d22368f3888d25a226d25c4c595056e0acc9f08705281d2e1615b8da896d7155c1a644b5896a086c5b54b7f857a0b4c6d54b7596ea4f2c6854b7b8aa6155c03e4b799d9a08846814b7799fe08847644b75842a08b467b4b6d8d2609d25b5c4b5042a398a5b3d2cf233208547344b6587a60f5424d80ee96bb2e24377453d8aea14f2349c69f01de1a4a5acced3045a085467a4935926a2d741108b96926b08541168b58842f085c10a822f045a33c227fc0e7261108a649a84ff1ba608a466149359b8a4e0465c4213842624d205ec38d01792d8e01b925b235e1d0a5abcd31209d0b0e7978f4105863d8a49ac93516ae08dc7274b57999e087c67142c1a18e0b046cc41f380d618e40f94b3fa3aa322a558c27f015e028c9f14a9d9c5e388420c8e2694eb17e423a9210949b047c1a54a2197fe06b46004a19813a351a50bc4cd0d99251e4d789471372198c4f34947928e26be4d782bd142e0b4416a8dc726de380a4d7cdff135e0b1c1648d8b26de384250bcdff05a63622501c3451fea0d2a4f3c9e71b920b746c549e785a20b4c6c349b993720b7c16a8dc8937338441688dd492cf133426189e6928f1ddc6c69003001e4b423bbc03b260616dc1fe42cb8596379c19a8de48b031c643be41c78aca1ddc25141bd8b02413a0aec15d0382071c732415d9dfe06f473a40bd82ba038c05e90a4927b0ad45d687030e7924de0718157020d0d3e3aa834e926b084c9524933a05a413452644d9862624ca078c4d901e119963598664925f37cc60780a9197d248e2ec81c51f3524762c089aa92131d1c86941398ea21d4c3548138920b142c98184b091f305bc0b88274858339f41608e7091ef12c40808da890b7216c3af48f5801e01b2478c5e90e8123b639f890d0a1516c608085b091cf00ec0c348e58be617bc28548e3a4e619f2470c4f9278d237e08f8ff691ab0d7c0b148d3948228dc3428a44919f10e486e48cb8da6484245dc601203122e60e49240916b06d419f489589ee13cc9fd489191222e545ab88a5112a02a459f48958ac6154444a48a183c2061a448c8a116fe13dc27c88b903b22e6c44882b9057a2e62448c8b5167e2d5c2b1856111220d2a45cc5630ac213dc27c88b911760ae415b82f5069522ee5cc88a116fe0b1c1648b6b26de2e7245ccb9b11720b545ce48b991422dfc2b1855126de04da45ac8a116fe076c452936f173a22d416a8b9a916b040c45248af80724df2450c2df1141059e20e8166914322845ce48a58ac6154409b48a185a22e6c39a8b9e913b154409b889581fe04d2448c09d01522d9c12d8b94845716142404219993e02946764217842e08e41118ce2842f34141108ece8427084c1148231042e3962109c21919b2084c6784219843208ac666488da03a) (ReplayFast.packedGroup 6 0x7ce42d82a104fa0d1c59b89a106f6037438a893f065a057c1498a1f0f5e2c6c55d82a5210a21bc4388fc70fba0bc418a82d513de41c40f98b2d0a7a2c1a1a3c85b065a2aac150832d068e22144bf815f0f5e0d644bd497f865a28e455c83591f022a9a442c885111e057c50f488582be1d1c4d4811117550d1e150827d065a057c3d7835915790a8642d8885068e09f419689a702be0a844d184cd20ce379c43a904d22ba41c44cf4885865a2aac42d897f16f60d1c0af888495673c1c0bf4885865a0a4c1df8367115a21d48268885132f03440974885910a287c4cb915d06b225e250fc2930b0a26a456a929f242a4be42b1855d0ace4e6c50f488586b2221250fd069143d25fe5bd834704fa48f41ac897e943f0cb450f8fc510ce504a1a3c34720ce0a4c13e832d02be0efc83883671566288c7d2901715692ace5618b4916650d1e19683471557057c1504347a0ce0a4c13e83470ae60cb40af83bf06ce41c4555914b20662acc8d04aab95560d6455b4aab8ae62d248ac8fa915822aac2a5881f0cb21c2c90043478ae60cb41d4858501b626a41df81110ace0d9c1a390ab22b23f9c40e883f0b3e1294266847d16620f8c5854a3982be1eba0f9c639147207cc03585872399028e6b38d8b014602a46554c3f9d6230fc0e08e4c90b70cb41499368812b196442d8094a0e3034490a506782be4b4a832c4b12086142a82ad2f51b652e765ce874099130b4c6df42b182523f4c093802306920ac4104485980c63222298c5310e1e21626b5cb371ad6268213ec32d04f941260d48c2ca083132c544503f8eaa049c1a54f338ae215bc4ca4f0781a2461c7834ab986b22ae2783d2871f953b4e82191bb0565265e261899694933b4c524491192223cca6f2c5670aae11f20d3c1a7207e42846f24c819e0e31f40548d2297fb325c64084fd17f9069e81f8c2d034e30fa81fcc5f214239a2201c475049504a6094801b080540e680493f70076090a5bdc38104022dea817cd390eba34f2813c0dd06f641c483d4f818cb23e0280fc2b70961407660b875d182523d600a88f4932f13344cb5013a3e61672808c28b1e092a261459168900b1334544468980c22012004c68900112c5689e8b1521193c5639c883a9e0b1664263861923e53bfe0f687330961385e01b8f2a923b1acc78a481197c634640e68d368e371c6c84f4687983237f40548cc88807081c50140df89e62472004c6870012037c2018810829b40740a640b3895602ca0d8c1b11c2d2e7e2298b9e919f4bfc46741f3865e07ca10fc1ab043d39563c28efe9a931c5c7824cf1864e33c2298c7171ca90bf629882fc909314a46a444ff8c462122191c32309fd15061128540962b0cbc58a4d458ae235127fdc09901de41923acc75922753fe68d992fb118d210e31c884290030dcc4004ff5a05e42127ecc4b715a50f1e14d83c69267218c499886890031fac4008fe7205a15142a192708ed73f647fa80ee87470e8c85347138992130c56240b3850a020c045844b01661c4c3d385450ed53fd63569324979b342c7fa8f228def404c99d86f6978b2f145e6846916bd362e6c58be29fef32045f18469192537560418dd49feb11a47874ff3835a30fa7eec71d01ce0c9c1854fd9874204e27bfc09f015a35f24b8c9711efd3f5e1ac8a969c834a449148e409f93080c22b4fbfa50239627ddcafb153226345118a6c9f6710bc7ef44358c0a10d42084faf862a29b27d5c08b12d93e9e2b185ac9bdf02a40578d1a997b37bc65e80a918153e6e4a7923513893e062bc8b909eff189c9178a6e9bdb26341bd8a6c997730246f680a91975189e313921f12d93d8e19390889eb71cd460b4f4182c23ee21a7c39b069d3cf61b8837312dd0bb6262865d05d935760568c5097a3029c0568bd0994302ac6504ca99aba32a40558d7a9abb029404e8d2e8433086404e80ab1ab930de4e79069186d3cde25684c315c1398635680ef02e23982060c0c105653cd654389889e5f00dc1fe4f298b0a4e22782c70d0e7524ae08c892a9dff099c3c04ed3801e0aca767c63524053ab62c293989d4f18d4319806c8ef3126c3bc840b22a138e64db8e38939f17bc8fb42ab8986273a0ebc8a10016075a10fc21f05553a8629b91669d2b17fc001819088d7104c27642ab85561eec2354e178d6e385a73dc03725a120ce02388329ceb018456745db8aaa176a1b6c71906da27d2738c555221539be2ab91049cd717e401f83fd053e4082421d0f921d5199642186649ccf01c41ee4e65897e130c4ee492382061d0230ed37b076e04ba2ecc5d9038a18744914e6184d204e272cc0f90a713956386873c94b716fc3058a5a9c8f391c01f9083006e391a727c595284d391e9688e6081db03b47ec415581da0552720c0eb061538fe01f84829c5f01dc154c09b1c5e0aa271dc5290ac21dea71cc61522a138c6433806c9c5f014c04d4e1ba00a3d6a70bd03f26e92c0620984e687f3104c1fc421d82e23f4c5804031843a00c2459c641044a22ca708c643203e00c601680309c1f00040c847b584221ed23d1c04b00d9059615587bb02c90f7601787a307b9383610892d49c071c2c0b14e01820a040c0974dff842219f20c9c2eb032530c620984e487df1a6c1f74b7b868a047c8c9875723b245ba543ca8715ea0dec53441c78d36)) (q (ReplayFast.packedGroup 6 0x13d41e980f7020614e4397873120fe4162124cf330b3d0516124814501790ad638c8d5883ab0c949c2415181a205420b1c0c5149d02f605e81d5056a0d940b182d702ae0d5451942d7a356075215ac16303aa02f415a838306b2285215ac39103a90a9618985c083ab23540ea83650f12057c19692ba83ab0c4405e8969054a0ad451a881f1f8e0e1416b8a290642265c0ea43218a7a0c7e17090de85af02f446088c3156607542cd812e856b0ad405e83850d2e036c1a88a14856b0e1415a81d50b0a0a9440e8fe7097602f44208133140a047c8bb42b58b0a02f41c280d102c60d6450a811f0d2e04ca152c0bd070a3ea42d0942303aa28d49ae8a2882a3047c77d40bd82a20cb405e81d50b061c9c18880d113cd05461b28151062202f40ea8583070a03440b18a25022204ca0a8c0bd03aa160c0a8872701a2412c188870d1082058c4aa835f06ca439c1968957056a0a9416b8d888623058c1af815f06c9054605e941b03a9043e1c9858b113102f605e83f0821314ec2b7859d10521fbc14693a7076102f60af80bd063e039c2cd8108812b14ec2b78094817b05441c2853b0ade45cc1c483770646208c428881f190a207481681510e2a043c05e83850ade21f443f81630e8e22b487d83670d060c84196922d06220efc4b2827f0a36257c20293951f8625747e29253220e21ac3af43898706043a1bbc151021e02f41c291750706256a191cfa907090c861c29175099a130c25b8383023e257c43e895b10fe2594348895c82a30e147d480bd13ee043c1c2856f103a207c7f38803190a0e0c4aa838102c61d1c1968311077e29ac3a589fb27b627e433e8a011479043e0878661070a45d491e8956821f19844f940bd817a1a540a88321070a15bc0878599103a40b429d8323210a4bb41c6917312ad0c8e1c289f30a2a25541c692ec817b054419083850ade043c2cc88210ffa131c29d80bd13e6404434485150d0627ec6e48954817b0e142b78599103a40b429d90851152229c05e917306ed05461c2856f021e166440e902d02c60e04976869502a241ec1c1837682a3043c1c2856f0b3220741908381100620a43d692ed0d2a047c41087fd1fce131c29d815112aa1d2c808911f0d060f641e14151821e0e141908381023e05448ab8087147627ea190c16306460e2413f832112950e261c48695070a14ec2b7810f0b320c8c08f88290f5a20843fe87231e0a19643418685078718641c284c700c22a24213808707fe26a43ee84a314550e26191832b052e252a191c389021e0f0c1bb83230d290dde1c2856f0b32208c42888210ffa131c35884130a76165c1458619223e285c1eb83d90caa0ddc4ae43c3821e0e142b7914b070a15bc2cc882310a220843fe84c70d62104c29d859706461a541458619223e285c1eb83d90caa28241bbc5852779043e1bb83c3070a15bc8a584c923420e14264841309f61e341968e2d078e0f14269810f1c460f6425789f8878b0f1450543c7a68a0d9c1e343c3870a14ec264923d095e255438a878d065a0f0c0b183670d010dde1bb859b870a12ee0628e0310950dde1c2853b0ade0ddc51884bb07b20b6c2cd870910421ff4196909286ef0e1429d856f0b0a46e4508893d12ca3fd41bb493d8b0a46e4508914b070b0e1446a8dde91a73c540d34385870a283c330c35902c50e161f888d313fe0e041c1896321ce07540af811f02c615dc1c2832d14960f0c5c8878d13521982469c3f106fe4e3c0af8b99280d22f61df8297128d22de6c2875d1b0121ae384875d19b11a062b9886a83ab23540ea438b82b626f20eac1d51bbe28fa0eac1d512c2055c1c581d50fa625821c5ca0d1486075491e896083ab0e2c52281d513fa1a045118a0c8d030e2c52281d513fa23541b2815f02c615cc08f91a1098626a44ca41d583aa0fc646a836483ab0c9c07383f10e3a0e2c45b8a2702be1a04931837f271e290401a80c9061a075412c804f117a15843f49355212e10cc26688d31c510fc60b1838b148a48fc506438b91aa0d943c4893d13fa0e2c341852107e228da49ec8d506ca0e1450682a505ca1e24196815f127a3812523c27f148e2962560cac11d32088c72e4ac1843608d47794abd870222f255cc8f7232d2ade64881ab1d852aae35c86b51d262a9e75f81ab1919297e6d88f251f261b147c5491d923a3c4478d86b51e39247648e86bf0d723c8248ec91d1e25296676086bd0d863e3a523c6bb0d8a3e1a51cca39193608e46aa4a39846a08cc6534a1f943e08d41198cc2943f32cc11c8dd292ff085465684fd19d525ee11682211b3613f4764438788a21202191c387064524ce11c8f22918b32e41138cb2910b370c8fa46a384a6094435142379bae38dc11b8cc881a7034c99f485b8ae61d1c499875e8fbb154c9b047af948e4a7a15ecda505a20b4c15e8d8e8bbf31841628c208a872dfc82a434789963c62178c82f23ce4b4482742a1a3ce092a149c543175509f61bf8a4c83e707cc14983870bbd07ce4d8885b065a2aac0f982a104fa2a144b78a8b065a29ac28a8a3914b90a860f982a1065a057c3d7835914b10a860f982a1065a0bc45558a6a85e30cb4178815f0f5e0d644b542f1899a1d1c2b98515232a207c6428b7b118a057c50f8a550cb241c43af870b14ad0a860f9827d065a057c3d7835914bd) (q (ReplayFast.packedGroup 6 0x2bdc575870b0aee1d345358fd706f622b45c8811f10de21cc0998fc7100e03142828503287a144c56687f709aa2b64571845d25bd1d360b0857f0e3a3d04420874d02690efe0b0857f06be0d448ef8abe871b48540f980bd071a0e041df438d82be0e3419688bc877f0d5c1b18abe871b0324067815f023e4bb409a832d02be0efc177854f0aa215547da91d9113e2e64105922d056e1d2438b8e3082b7056c853838d02b6235c8d5879091af0e2c0adc15b11a3262c0f980bd06c6268a1d4d2a306c202f20adc15b235623220adc8d1075226944a284910f22056c46ac0cf01923fea468c3a90ec21e441c588c8919b0bbc34048c986be268a461c22f1a69230645382c71b36088465748ab858e32b2454ccb9045e330a453c8a719f2085467248a7845a0884763416797c634a467081671a6d21b65ac897b12fe21b227ec60f09f9228e1538e1a821f1c74075830c80230044087489f80222af244dc01119d10ac600882b08a630044298489980224b12047c011011d225e0088e409127004471c488f802230da3bcc0110ef1222e0088eac910f00448f4421d80220872441c0111c9d03b600880ec82ab00440aa42098022082243fc0111a9921f60088d3090a70044666484980222122422c011162d1e6e00890688d1f00443474139802204e22f1c0110bc51e3e008879a8f1300448aa474b802236323a4c01128251c9e00893728d530044a0f452580221492351c01111351a86008910c8d2b004495540eb802203aa326c0110c991a4600888aa824f0044093468980221a82342c01121451a060088fc48cfb00444db46618022417231dc011201d173e0088fca8b9b00447e945cb8022214a2e4c0111fa9171e00885ce8047004401145c5825e4c147e694088b8716ec2e345b997aa06a45eb459f8b3e3a4c10d8eee8b3f08d41118e568b3b06dc665459b802240fa1e2c3c5046a08e466a45999e3608e468145198f86478a27ed2510ddd080610080bc89eb08d411c8cd089a70b4416a8e8e898f104c31d44bb86c60d744eb44af8bde43f2256cbbd171a0afc5da42d999ba3a440558c2c859b0b6468b82cd1a190b6615f82d91a1d123e69e8d2909fa32c21f8cef71b3a13f477243d58a5e1cf21e9cc3f091e06d482443d19cb608cc67943c7878e337411c8e98878f08d41198d38878b3a341198d2c878708e465f43918b861f3438843898f9a3ecc82b43778ad614a4478854886cb0ddc1b284ad096e2c621bbc4b9098a133458743659646130c588434f86c602f2188c11f069d0bbe2e5816d0b7605cc17780d10e222ae2177c16d02e60c44177434f82e205cc1a743238dca0512148c29101790c4684887351b510bbe0b68173057909160b8816d25f246cc05e4213848a084c05e42d786c60d5c47442b581ca1ca439a886702190a7695080bc82b715fc0ad913282f300440b89178827f47bc10b4131987a3abc0e08e4a81e308cc72b40ef8022445409780cf1f9500862bf9366803f2fdc1708c5c8033106463d40118b72007c0f98011027e40841e89063065a171400c80ef01e22e74753802081e307cc2e285b90f1a19ec1c440ef8b7217241e890630e2207cc0089021065a1714086910f1d461cfc3c68021a0a20e2200fc0ef0b22499c00f88c906be235a00fc3110022008400f801901e2221c1af889281e303c438c85c90b9a16e4098890706b2356446e413181e24bdc1e89063027e03bc1e9831306be24fc49c85c1128634248ad8d511232249c422813081e303c4487835f129103c62dc85c907a2418c09f8711062203bc2c892670022008400f801902f24d5c07890b30afe445409791df12560b5c48290211e560a44703890706b223720bcc179053a0d7c4438b3d11910a760088021003e006444988d722ea24e20bcc2ef120504fe0ab815f01de164493383d102c2418c0bc829d027e495214ec0ef0b22499c1e8816120c60c8c0bc85b90b921c4401082b70022007c00c83a711ee0ddc1b28f2b12061464389417981de1644933816107a2418c19185b90b921c4401082b70022173400f801924fa03ec0799061053a1e14795851909da1aa45b2413f81de1644933816107a2418c19183d507a60ad409f87910d3e4c3c5b28087094a05e4177413f82c216e42e483d120c61c4415a80ef0b22499c1918021056e004400f8019027e423479588f6827f03bc2c8926707a217142dc8679027e1194466888b132a24a48ba8920827f03bc2c89267094a13b428c813e856b16e42e485cd05690e0e95180bc86470584191874907060d7c0088021003e00644498697127d0c8e0b0858501de0f541e8847d094a418c2c8926706ee0d9c191437781de1644933837712e249f438c86ad01e64c5c3c1437787a2058483180ef0b22499c191c32306cb0d441af88ea827f0d94124881d205a04fc1bb8886827f092441487ef103a3ccc07783d507a60e4446488d902f204fc043920e86cb223c468890312822a1c7d2836487234684487878f11450e2605e81450d46231a10bc217048f091c05e4385874e1e444b88e1c8707240c06d888682f3092440e8fe7205a0ddc0bc937911b10dde0088021003e0064441889323e2225a1b2c7eb103a09244688317113d0c8e4818887119223ec55788dc86431c2c16d4311802200842e68ffb09210b5e077859107a2) (ReplayFast.packedGroup 6 0x2dfc121879503e6210498b88c1031307cc0c4827d0e99118e37086db0da20884116802f1d963b342318ed08f2b07cc5bf8a4b16fe07cc5ac82430f2a161c436899501060cae0f98b1106560b5459e4b77845a2dda5d5cbab19e52cd659a8cee975708546834b9f96b6089c5a94b87970e08cc1168e5e970f33ec1138cd0970708cc73149698a1602fc258446388c625a21e8c3d10442086c66d4b7f83e60a6c6ff4b7b834218520acc1cd02b12db60c28242944f4ecc2584a1f90b21a024dcce830466347a4b3c41f144e3d0a442c967069e13144f243bd881a025c24e43b9819e04ba0c2c297077a07cc50f8185143e0ef41dc89b9143e0a6c0f9888516d7192c20b4885877a22140f94b659bd2086c6e74a1f943e0a5c1de81f3124e04ba523c03b025d287e1de8a1f03e514ae295852709f2291a01ac12f135200d42e74185830a04ba4dcc5ef13712d8e2c28ab8830b17cc01d818481e303c4110821b19ad2b061278ac086470c8c1214b578c962d262f9867a967b339c10a8cfa966b085468144f589ea34541198e769663088c69c4b2f910a24fc50f40f181e233ba591cb23045a50aa591cde3044232e258ccfff0172003c7f64b17962e088c10d8e82962f394c11a8edc926724cc6854b11827e090a407c6eb0dba092a254c4a9101d2c2e387904a8fd70dcc7d287eb062d2bc609789271189037e06880de95c715c49c549698d7225a2087cfeb021d0e462da839095ab132c88f461d83b2187255ec6251c8d28d67e0824290870cbc4214193836e064a077c16101dd252e4a581f2928328d44a046518e0a194205ec0910179090e8d9824285f70bec8ce42ad87264dc42e683490eb20ab42e34ab98b9e04d242fc1730e02171a424c2ef10bd13fe17784fe8ef31de4443461d8c3a07ca104d371041114be2978848918f0a5437283c68497231c1254a89852a065c5448b6d0f1e05f41094a4f949e090a559c55516d52ac60b08996955f06b461a4aa59aba2f6a544c5bf0b660a646d54a59a366293e37181449497085c47491b2948f01740114a418cea11fa512ca251ca208d476c4a258436088c73b4651868619424fdcc970eba324a2bdc57b219d029e4fd80a7193202b46a040a7814e47024dec9bd00de29045128bea9477018460f4a15937a1f145128a3b17d526f64de8a14918b291c11688c4948f23141198dc4948b179c33d4939927208fa521cd2d045e3402520ca3b156201ba51fc7cd27f528f613580a294772ac45e84a378f3214349f44a3583be50ca519ccbf0466373a15fcb8717660afc5db4a31a6de39ec0854a2b865e1cfa40ac67d102928a63308782944f107420c8c6a837706ec62c4a25814e02845ec49bd814a26f250ad3e3015e3282508c54f0a71072e0ae81cb038a397a507c0cf0d02219c3a44a0d8e064c0a505cbcf0d762f2a504c5912695281682d8852940311dc81449ffa75e1cf24fec1050f89072e0e5815c85c725c47b48e8705c636da4fdcdf3197e027c6a549f985de27de2c2877e93e7130c262834e93cf12dc594482b905638c24e9c6e30dbe42023a5c69d0e95030e06180228c3f174c2ff81b90c3d26f655893e3013a34024dbc5f3082d26964298482934717dc39a873303e200dc33f498b8be6084248ec91d148e1b0452c497f8f363f7a4bdc6150b8d25a62eb84190bfa4e8a4b2c20300f9258e5fd92bc871b04644d442c1858204cc1a742c185820e34597835f15d50b063b0859713a61e4482580d120c6039c84083270e1a042c71a890d05823f8c8a1477f8922023404986810efd210e0358639227a210c3a184cf1f6108461088fa292c308445ab45c38422170a09fc211027d171610885c4817b3f2405e47af8f5e02f24afc2111ff10a8615080bc9137226c05e42b1856202f2298c5310179257686280bc92b740e405e4403880602f2094c129017907ce0f980bc829b053405e495784224c524aac21124b11876108861c929708445cf479984221e6210ec2110439082610480bc9293371c05e4945954a02f226dc4db017921f643e80bc90a7214c05e49438422350a092c125017925061088b62927f08449ee493d84224142471c21111c524e610892fa925308446a7478f8f1e02f2493c21126f5248610890148f2b08443ca491984224ed2487cb830179241e81b80bc92074b1c05e48fb842246ba47bc21121b123c6a0280bc91d74e6c05e48e984224c1246ec21125392366108925a91af2fc405e48bda49202f244fc21123dd210610891b08fef08447fe407b842201ea0c4c21103111d3610890348cdf19bc05e4241848202f20bdc17b017919fe1089020847f08fc05e423b847602f211ec23d0179081610280bc8407080c05e40b9842202e20c2c211030919b633680bc853f0a7c05e4295852a02f233ac675017919ee108867e841f0844107424b849602f233bc677017905f60be80bc8ce719cc05e4243848602f220bc2110cf5081e10380bc826704cc83f434f966a1d340f9834e882b105c20a80b68e9b2cd41af8af08aef4ce405e43bf86263e94805438986e247220adc38d02662bc40ad879115ee15cc38c83be81bf0c9c073810b10821c642c984f30b06412c069838910ce1c3c01385cf1ade198406f43bf86b22a5c3aa881b17422b8a099c38d02b615fc859816125ee265c25283bf15f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19362f3864c8033006463c8f51083a3d5a00cc01918ee107c7a940198836006250cc22d17c12836117823917b122a61118eca90c33b2c1108d008da32cd41168b7888c706140f98b2303e606141a088c503120dfe2c2813523be047449c4341868237dc1168cc2868308e4454432b8db61b4498f8844863b07cc4ee8189141a50d4474889f034a0c743cc832b0682450a195c18503e62d64195846316ed0c764ee81f31c1a003c47482b9056e0dfc3fa81f31c1a00dc44f886106392836420870127f650d428649dd93ba28340c4815f135128360f98b6d068315a42ae85630aae0d0449f49dd830a092a4edc0371c19274e2c88b1292f71cd46fd44d98bae13624b4c0cd1369253629384f712f51f1e79b8ad6838747fc0e187c6922b34b469586b31a5d23d64ca84c30525231e38485448b2b31b490d8c208a8b0c9c24242bfa4662532149d1a10a8a0a4a076c5930b2a48ec1d382be811f023c076487f835631c2430c6db0f6d1d6e08f858510fd10c62f590308823015c2188497082117762ee882e8e1f19f43c146eb81c642f22eec6392035167e01785dd08d240322c0c22d045e34e22bfc2531459139e0f0892089b734e46c0809d1925136620e8b48862b1cd42c0826913e90b0e1318bb8854705dc15142b58c8e1d6a0b0c2ef0e1a1c3c4bf840f0b8d04ce0998e85059239b2099c2df058a3cc2083c59f0dd503be2bf816123be03bc08e82c281df0bbc08380e501dd041e15a832707164bdc1d389710afe058476982ef20fe1cbc70087350e720cbc7ed8133156242cc2c78107019e1a0409a87dd0ac615a42d68539223a103c2738cbd18160a8c42984db04a628646908d1d0d66347a161c16122290ad697b857f02c23f6c177813320fe42cc252858f23be04d41c5812f01de158c08e80cf10b248b415a8a0f0e3a1c5c3968a0d12560c541af8971120a20bc2ea9409058619641ac8a8e862b0c545388aa109b22b3a18ac971062a365c30c89f112a2270c82989c8862b275c5368619062a382a273c015081a05ac27344bb8e5e443a1dcce19046a372a14dcb831a010a6644c92cd00450a561dc8b6282ef0a54129817502da0a640bb84bb0bee1aa214ccb99052b0a5414d836306ae0d7454c8175052a0a6430f84bb124e0e4c3fad31714991e0644c8d908c3f0e6c978459d93ba130c4ed417582ea15fc3c588c7219d13d6569808b130505d614a8175154d0aae6a980a1199105d612982ab02ea093c4e9878109750aae0ba8b9e836f02940508be1046a2f520bac24d04a21fd414a86ed0dc61ba41e28a39055606dc70081750c3e08e40528bd4836f2e5427a81b70386392411c859c8feb0d7414a44bb94fe05dc25d85f305320a5455785b505362c647ff8927001a245498b9022897705dc14a829b053212ec2f78bb309ea1cd41e344bb852a12ec1e386ed176a0f1225dc17705360a642db862b052a1b8c37288610fea12ec8fd47f592d2040c47a8b8489771fd425d4ac19bda2bea4b4c969203d24561078914955f093c14a829b05322abc0a286e5176a3b7a557c3a71632249c559892b026d2a9e52c91fa922b0e9c48a4a4b837238f2512c16f24621a8a50dc35d149527f65ed8221188527467a682391a3127364e68e9d035631224e6c1c5035a30ba2cfc59f1d6a06ac63d459f838a2aba0bac23502ea093455381c5035a30ea0bac235043605d42cf81c518951bae4fe8e8086f706e46e04177852a0d7414d829914fe2ed414a89cd06f605dc4df894f13ae15cc1ac91a1138a422c4ec437b85360a6414a84bb052a0a6405c829b144a0d8c53f89d10dca1bac3768a4b14da26348458afb06f62b0458b8e811b96093408289fd9c8606e461149d1976a0a64512829501720a541b18a7f0536292c536898d21162bec1bd8e7f049e09544e889fd16c9274673a86331905273614d8aad052a0d8c57942ab85360a644ea84b709920aac4e88a1b13992ed614a836306ba0a6c5568af30986132425b8adb159e286c5724a25852a0a6405c8bb505362edc1ae8363097605dc73e878b0dc62bcc51284c3096e094456d8c0715c92ede14c829b052a02e45db86e509e92ede739817709752ed614c829b052a2ece1ae83631f5e12ea5cfc3c7052924564b88914937326e411c823519a5254e1b8836f12a52dfe4ea80db129d2d4e1cc91d89033130c05b87ab104616822cec59d19ad1fd60bb824d0f973a5c72681b918590aae15589d48f8f06dc0e68c1a8c3f392474981b9185114763e588190f8e1fd420e851d0cba187a5a4c5ff0c4220dc3fa80830a392cf67d58a6494970d8c9dc43c183b20f02513c35f12c30d4455048c1973e08b41198b809157158c43385ce9137193c3774795913e0902291c89b09e61e542fc85229137226c3ca84f30b0e158c4d481012285226e294873f0f2a10dc279858702da13dc2a89435105e18a444d41c983923e82453c07d00451e562a88563026e149c01d87950a52243403581031cf61cfa3cac4430c723f823a6c891044208545ad43c183ba1d0213ec21b16a506260f98dff053609f40c4864b03e625846ff867b0be617bc1e08a270a1509f613e81f323fa07cc13e83bb118909f60c4864b169207ca0c4cb7f04861e540f98841262e0624453827d115607cc5bf87950486210498b8189045a230213ec1f3042a) (ReplayFast.packedGroup 6 0x2c07381a304ea09dc4958a7b0dd5075e07682ef0042188c3c7887d0e7a1bfc36e86cf0cda19d40bb8243091a080c06480cf0f021d2422c812d02560dda099cb1905aa3222010c46302ee008412382050266188c39b834902ea239c2a1413382ee03b41238a3d0ddd00860af80ef004205dc377869f061603b4231813f02be04cc67a94310e860bbc10b8201040609ac134826500ba061c2728443105e2e6c34082e2830f092c417861d02025022099c49104e2429a010c30b05de118c0bb86330c56188c36a8247040a0804101879b0b8e13dc0998021030e046404c84e52286239c125418782ee118c123820305de18ac102879b0c46171c27b830b0daa080409981870b22125c4ff850d0495061e04d800b030e092a010c58f0b520084154413382be118c0bb813f0e7a12445cd8971074e09ec0eb84fd0a2204ca286ca47030d0c2e0bb86f3048e09ac50a80ed81da0c2c2868e010e8514360bb890d04950c2e23180ed02ee39ec12540ed85de21f407686dd1c021d02076c0ed06161b3c840430b8cda0bbc43e846302ee1bd43198623121a1e3c1938b9b01ce0d242469245061503b633682ef10fa05dc28686f50c4624343c782430402080c0af84f7121a188c1778e010e7a0d2424680ed01fe283a286c67305de21f423186cf0d261cec6a484af1cf614340818105236d143649182bc891305dc8fe4463865e118a0aac11902a9030e2e780c288c7122434c863502ee0bbc35384630a1a14c45b181ed04ca084a286c63502ee143410b894104ca07c2286cb5d0425118e0bb846289ff099412144898c6a05dc377832f08c717944e7863505de2c5450e8b9d0e2e418c422921687930b7c16e8dbe86773a6c1708d98827f1c643c2813f0c6a1cec19d8740827f1d2c0bb87850e320bbc1e486a90e76149434d862b0d9e04fc3c443c98e960cee0bb87850e6e1a7492f86ef0ea24fa40689316827f13fc19d8213027e091a1dbc11f0b910e060af87c709863f62196c35f26b50ca643e889b0f350c7e100895a846f13dc2df85191075083e1b98801076107ce4e1815f06be26fa0c0c0e50301064e0f985f7032602e20f9c24316b2092a0c9c841286a143442094350326057c47d800d0bee1edc38884890b021c5c10789a30f2209943b34193946e085a09ac5550ad204d20c4c0cf019202f444c92cd0d01061618f82da82bf064c196818502be064c194415f832607cc11b815f023e26a40c4432983e60edc8fe4185830a064c0f9832902be457c0c2c3c902be064c0f981850702047c3ac83c7139e105a1e4c78d22c2057a14bc2211da1064e1e48193052e1e520c9c3c9030a07cc8718919286a16540c943c983e6057c08f83c908c616021e4c1f303120eee474914286af0d8c1ab8aba865b0eec0c281f30653277447b824a82bf057c194832d128d0ca619482970791118e0af8462936f26dc3db86470c9224d43a6856a93cb133466749d183a61fda4e5ca0d18b5252e4a582391485252e789822d1a590f2623183c891ef0af418e84b09123114c98d42bf9f36272c15f487981c2008a13ec891044209f241ac11d279d20464088d93058e39b2408c2dd1b4d1efe6478aab1b0d0166207853900b2185238fc2dd05a639ca329ccf104aa3f7230ed1312285147619a82eb10f113662ff86530f2e383c85843b396ce192c52291fd0ce9064e0f98193049a2cc20c9c61d032506e66498f9103723b120c9c1f313a2064c40882391706324a0c9c1f309b208e46948d3717c63384023851d1992064c1d98d228d1f1d4438f402d805a42c2310c8350c41141e1338216876b09440a2438f88264e0a1a4c5e910bd0cae5ab84df0f6d0c762f7884104862d54460864b0cf60cac2838349095e252c18e833d095e4fa437f9022863b2104195834923fa0c7423183b51f690d2619588410486192c2f7867b11822d5412285850c9623dc2f783490f7e0e3c34745079082090c32588f70bde19ec19585090a0e47f4370831d129611f21a4c64b11ee1e143df432b9082090c32585ef0cf6161447b91fd11822d5412287850e521efc1058349065621121a4c11f0e6a2e1c12185bf0dfe1c04156834904c23bfc5d9429b8536089c1168cd4929b0bbc2e3432b86561a549f4432b83420caa3c5c52912991676732859d09922792365c78d0f0a3eec3c587851ad61e14365835115851b2e365835112f91b2e3c68785173e1b2c5c94b9f8a7615bc8a5917314b91b2e1d3897106a2297418986cb058e412c06887351b592e4e5408a2315690eee1dd846282eb05d412549218c6a248412586e9078d2cc6779823919ed16561108b308a23005415941c3838614420e5c1cb0b2914468ff851117263082288c1c50a212e566378c6908d22f6a5c2c413207513666498f791f2234e426c8ec4970707347c84b7783be3cba0d9c1b317fa02a424744ad96ee3e4c7c886b71e3d0dde256837696f3012c9238e2e96ef41e479186b30d823c925b6c03b11411efe10792e300f61efa246c70109190be638e82f896cb0d741b18aec9137226c10b4b638c6a2e742fb86a6936326c40774b598bde2daa499cd63134d16062c08932969308b469b4b359e1e08b46944b199e9e0b846d94b1783ba50b2589c3a726611d2e177874a8823104429c4ab1813a35f2557c1010e812a9e54b835915ed)) (q (ReplayFast.packedGroup 6 0x2b723a0c15f15a51cee0af89828e4b057c531471b82be2b62389c15f15ad1bde0af88f28de7057c56f46e382be2b9a36ac15f15211aa60af89848d4f057c532469b82be2b8234cc15f15dd1a4e0af8a928d23057c533465182be2ba2315c15f15c9183e0af8af68bf7057c57945e582be2bb22ecc15f15b517560af894e8b93057c4eb45a782be27622cec15f138916560af8a508afb057c547454382be2a52298c15f11b514be0af87908a4b057c485451982be2bea288c15f131113f60af896c89db057c4c344e582be25ca24bc15f131912360af898e874f057c1d3448982be2baa236c15f15f111660af8af4889b057c54d440f82be2a621bdc15f152d0d0e0af8a68863b37740e2837a843b4e7c7c641b382ee06cc0bac21d0aae158c2ae856902ee05d4a1a8243023e24fa11bd43504950876a1a821d02ea0c74371823714b21e14328832f11ed0c76a1a848882eb50d40ba421d82be1fdc10e84750546092a10ec7f7043a05dc11bcb550496230437d421d82ee1fdc2268243048a176c2f8855b0ac21554207895f043a0d0c297869923fa08dc22c803d063a008c05d871b12d20fea207c2430bb6082c03b813f056a103c4d480ff142911362ed83b38db60eca224c4f30a46406a1f7c5630aba15a408f8b2e874740743708c0e873f111c059439d80d602ca1b0c26304850c6622782a5a24602ca144c57d0b4d083e63c833318c503be2f9867881670a2407780b31612083c1aa8a9e851304fc144420f863202cc107836105490c6607780b3054a0d84584420f841e04fc58642a587060a26059820f06be2c32077c0ef06320e0c144839f054a25d218cc39d05120c621cec0ef073e02cc853839d06c22a821cfc35101650a968d580ee851303bc14492f7092d0a2605982a5051229c4077828925ee125c059857306aa294c38c844881df057c077820f051229cc059839f01a22c1418981090b820d9c8538992873f083c059828914e60e7c15289928513083c05983a3161a0d840af86b1074626c43c8820f07de2a8c08f891b0166113414489e1064a0e4c2bb875922121d5c348444d82be0e8c1078b0d089a2bf44d8849715c6208c42884c10cb21ac43c886cd0c2e4202226c3a3041e26c424b83ef15461fec1ca899287df0e8c1078b0d06aa02ca077c0ef092d0e8e059835f25ee0fbc1d1872501662644045848d174225821f7c3a3132202cc24b86b113ca11347d4881d1fce200c1e78aa10eaa0fba226c91701be2c0a224c75510362e8424643efa6524d2434193a109190c66059835f1321083e4d88319041e02ca18cca270167057c567815f1362125c18c8583159202cc8e580c5073f055c09743198166055c4dd80b285c7214c738424785222852059c2e3048e02cc1f7815f1362125c1718247159e0c643899195103e1ffc562848d089a0e0a059c15f05c626044d884970ff6091c171838302be26c424b8ac50b42207c3ff857109da2b3412389810166020c236848d100a1124874424782be2b3c0af898115a226c424b824727860a4c5308acd05c6047c2b98747232a1e4440f8393190a1d643fd8ac509da196484d875f27e2231a123c2470633057c171811f130226c41cf8496848f057c5688acf0e8e057c4d884970e262b14171811f048e4d0456442479362125c2d0881f190a05dc2b982e30e161d7c89086550402091a171c15f130226c424b8a8d05c62b448a58573159d0b8e09f815f1362125c567857313022a3408b88ef2786465440e8fe71006281c1ad8a610e4a0b8c246881b20e615a4562802713510b8e9a486ad0aaa15942b48287831204da107c35f092e0a1c7d4881d205a3f9c7d684e5041e29c2143c11f26820b8a107c497072a0d7c4c8820f063213f2107c20f050e13f667189de89cb47c44d98990892f057c24b8aca897f0b7c731449786be2c1a246caff02be0d7c56344638c32132c9cb44599b521cd415e440f8e0a1bfc6d443c98dc2092a157c5451fba0abc80142c5804208045274237881e2dea0ebc177036719d4125416b87920cea010c17708c600840b5889f0b0105ae2448020829b098c05140ed9e760b1c6dd402185de008443e81b3029a1cec076918d0cda223c339867508c605dc09f86b1210205ac49b81d7105e17549018abd0886002c00684590f924d8a0ebc73b0a92424442f90a90bf61c6c5e58b8d0bb22d420b5c73b05de50e40648aaf019e05ac48387ae829b06cc01086730cda0bbc43e867501da118c0bb813f03ae053434c869f0da61a4c42f89ad2102116411b859d1d220b1479c445982be217c17785d524064dbc005800d076e24dc3078b12829b05dc23182ef004219d443e81b303ae19cc2a486f5029a057c38085bf05de03bc840874108b21754901936f025e002c07d81a309ca274c13b4459a1222abc0af80ef0fba0624272414d804219cc0eb867508c605dc3888583111a418c9c1814d063e003c1bbd00321210c2e101824283af0bbc010887d0e7606ce01086730cea0bbc31986230f1e06cc38689b5207647920d9c1d70e6e008436e86330cea03b42318177027e06cc193815f048628541008267214e25c464041b382ee1b7437b88e70366265418584bf167d0c2e0af8ac905c70d7c58141d782be0bbc01086230f1e1b3c43e846302ee04fc39e84af0dfe075c76785d51462) (ReplayFast.packedGroup 6 0x127626b8405087d122614f815a88db0cb42a14395880a12821bdc57126850dbe279877685831014059415b8582056c1b783511f5a2afa1b7c35f05810d3e3cf88cc860f02cc946844085ff0bfca1742c191b60b041ca815a85830c1c160815b071614ba183c15b058229ac183941b09110c1e0ad85a9069e11b438a853b214e0d9c183860e85831ec40ad417f880a12720adc2c106de183c0bf815b16960d641bd436f86be246c0bf875506be0b041a788c906de29ac99e86830a424d24594436f82fe1c641af82c1069e23241b7934517422ca20c3c675030d18de4618c82835f06bc1cf451d844614722bfc24f0afd18ce1978a1e8aaf1574455431d80be0c721f7c55707dd08964998518810b0894042459b849a0b0a2adc53b128113662aa855a835b06b426c44eb8b0a2242254c5710951104e9b8859a80db104c0364445882613aa1fac41307e90fee20983fa87ef104c1fb40b3888a02ca21fc43f0165110622080b287d70fac05944cf899e02ca26bc4d7016510de21b80b2887310e405943e387c602ca1f3c3e7016510ce21980b2885f10bc059442d885a02ca215c42b016518be31b80b28c5318cc05946258c5202ca1f4c3e901650f961f280b287db0fb405945238c4a02ca21ec62f016510ee21d80b2884710f4059406580ca02ca034c0690165102620480b2880f101c05940098e2a002206fc42301bd0c26588895a85834bdc0bfc9b10a5e0d3c464817f16720b0427d856f0a7648dc8b98abf061229aa160c34f0c1e0b045358a2305261fac55f89e713ca1fec421888482ff2324297835f08da0d7c1a785732296148c1bd811f02fe13ec8e5903314d60b1c19393771e59148e1a7857322960dec08f93a702ff1224160817f14d61a5c29182929193232446846ab88161aaa4c6c0ff0c752526100834c90ff252464547cb8f962adc0e28ff28c73149c98941b58c7202ca098c13110fe30ac0da8e7890ff06a443f415b82b614bc1a8835d06be0e0c55f47939a461e4c6b8498993122f740508bee931302940558ca2930f35b468d809d18f1260e4c18df8930b157409b4983982a02a4662471f8e3e260c1688d9493071c7c6d749819d160b7c7c148f391e63a2a430c861045a08546764971980a24bc0558cb8883f311c20c841f18891f8e7738ee308363122223c447016625c44c087e318ad260620c841f18a925c62238971016525d69e083a692e7106420e87c492d32cd420e896892e33c4462c841b1e1525b65a48f1e92d3317c1168be2844f089c6e649679ba2089c6fa49619b9e089c6f9495f87263e724a7c47526f921962238865016525267c2841d1ee524ee7c888fd992610747bc48c39186391474881b50e7239ca461c1c103563af439c8eaa90cb230c4328221188d230e69582211dcd22a674582331a5516662cc822d118522864e58a0d143108e6450822d04723c32450ccff045e349a432cd2517be34ac3bcc44711f91a86454927889ab135405942af840a090a035c63502ee039c2a28ce30e3a065c49d9149169a0abc01b806b27fa198c7f19143252d1a3e8fe8b570b011a166ff83c68623384c45086ee85af1cfc242919c83971a849808684838f04e4347869d0b8e19f42058865038e159413687790dba224a0ddc31105ad057608f85cd111245fa0acc1cb02b205740dd8c26928b047c1a64943991a106c7ba401980320e7a4a0c56f219524fe1b483750ba91c5e2c9871692370d4455f490b82da16145238ab890731edc5ba47e39e12107478847778b5a1a522adc5610ab615a44a14443888602ca38bc755023e280226ec4dd01650cae3b7852e85f720e43f1420b865608fa0bcc24b0bde23da086c10d128e05e4097810d121609148ef854f0aa2082c5074179825e0434064871d0e2e0adc4d7410d9c0209140978bb911aa04345dc8245025e242c03b80970d010436086891b280e2bc4100410d821a2ee409a812f0192033c07b890b04ce09ac1618179197a1ddc3c1830f05f60afa3bbcfb90e322112187c783061e211217dc26305f623843bb8b7892571b84297492384ce090a48dcbb904ce242a48bca2d0a5d04365dc8245025e242c03b868100a60432485ca35148e090a480c04711ff17fc0d68fee8a171ccc28547e5898a12e44f145af8e3214ba1bec0eb23d507fe0bb8b6a831b0df43f28797203206342d7800303fd23f620e80b291f72434473810a91ef092c974824290fb090423f47e78ee24c5c3f380c91f7921ee9a486ad03124c5a3d1d33d04ca187a202c40501651dfe0ba86748e37425c059452393e61c4c266871a860b09ac12f8242835f259c7a341878496061c41788e70c39061e10b824b09be161413188f104ce09ac4a289491caa20bc30e940900761ddc3d18523030e06bc182887d06be1b2a291c2450efd11ee2c284f30abe158c291887b1352168c23d48f39e8e06a475d48ef84d6085a0afc15f1581236e0af8aa68dd7057c37548c782be2d9244fc15f1435226e0af8f34911f057c5be44f582be13d2446c15f167921f60af8b7e870b057c1c2462782be189a422c15f12e10afe0af82be900b057c54347f782be28ba3e3c15f1bc11ebe0af93228f2b057c98c479182be495a3c7c15f13a91e360af89008f0b057c47e478182be23fa151c15f05451d9e0af8a6e8e97057c536474982be))) (q (q (ReplayFast.packedGroup 6 0x8a6023940d0b0a0e3466487dd0556018c94f847d0156094460c8deb009610bc19a809b234e3872110c4052281085626386070c0642ea023ce2d008e373c16f82d11c561cd470441e986ce0cd49788062839b0cd403140a7881202ca023c1e91bd2011c1108cbe808f029c02381db03d237a41208e270c8232fc038812f26de38ac3ae859f105e387a023c0a70482389c0f48de9181e08a470482e91c4a08540e6882f053e073c0ad8ddb0d66011c714851d04ba3852174c0a703ba1432114c229042a2db40974229814e076441742159c4a303c3bc8e1e814f37cc10a810d05e207a46f48229197e029c497807104e209bc0f181df1c2a376c7128e09066a0bac50942299c5237cc10a810d03d237a465f892f00e2078c0ef922b1c4a382480283af0fae22e20f4c1e90452056c0bb8df3014e24bc086821504d6106a0f4ca33040207a411e829104a605dc7138e2902b60ba43598e250e72251a0f4ca331b9e32fc1788df3014e24bc491810d060a098c70a81e91c52376c1d687bb0f7a180415387d916420a3c70486bb26a507a63f98e2505a207a470442298d620f0c11d823f1be624bc713810d03c608a21e1c3c30f6e389a20dc23f03c60af21bfc6b30a4108a63618c38844f0d643654215918a089c10a810d06822c8c3db862f02ea276c1cf42278682106c4624215821a0dfc10a84e510ba08a43258dff0cf618b411344e586820dfc20dc6fd164508564b0822f042a389c37e8de886ff0dfc1168cbe86ff23141bf9435045e2a7471088d90836304a1bfc8c506fe2c8a113c5f112ce1064113446d80c611361a883590b9110ce4a2833700c5109e5e98c05015a303a207c59b042d0bc60d2810c85970d5403142bd923a058e378815a827f0b2c09ec34500c5030e2a78984818318a40ad40b78aa64c82058c44f02fd018e03189b108d9025626f815a80d70e740f84063816e44ac058871d064e039c02f806300d6002c0098015009e019444b853f2846132441087fd0d92400c15c88670a8a16dc2df85910c2e2434263906d02ee2e3c4e3406b8162018c193809500d6130c031871d064e039c177806d914a23b473d871f057a400c007806d0c7610cc508409581fe251a035c09501821c7407382ef00be165c2c2829501fe04dc31d88a5262e222c2ae80690072129429c853f284618741ff88210ffa109c30b908112561b849a4844480c70bbc02f8063073a019c2e780c3268203ec19380e7012a26544bb935f00d61fdc084815a81f7019c031858501bf263414a40c3a84620843fe84c9018603ec9a08ab4818714fc16d83d90e1210a430b85448163165c058845b016e039c1938f630e3a031406190df10961c2439f873d0c5210f40da88fb0a5e1f9c28088f68187039c193942501bd02de2cb80950c1e03ec52e40b18b2e025430780b1016e25ac4fc8a54816f039c1938fb91ec650940ab80c5193e25e2058c0b70b2e025430780c3027a037c06880b0827b165c04a889f0c1e03ec52e8ac31f720dcc0138109121e056a07dc35f0129037e04a835f1569030e04a80c186be2aa205bc597012a183c05b80b1012a03140688843004e26548e58aa8816f165c04a889f05de183c05b80c501a2210c08080c114ba2aa4227887a8183165c04a860f018232dc3f393488183472c52b40b78b2e025430780b19ec604f204ac8ab09ca058c04a857d01b6009c2c9813f0e32056c20784cd016e4654080832f104222942ce87fd275e0ffc202853f08c5025620785a110462144261857108b6025445581630162139405b832f064e16742ca8293089a164c09f871902b6196414587230d9a185c060869320c6160c5858fdf0b6210ac92e909a8183168440f8c85103a15c438589630ebe0f5c2a38443080a1b5205bc0950162509408594190d25025644f88ab02c61394298853701ce03ec07080f301ca03042ca82bd262e02dc2be85710b42130c40e882305263f9c428844d027e206c207815b0daa1ab405e878300460d9c0bd803f21561674831854b05161a4c4358094816f058c07d80f301ce030415e889f0a62039445584e501b61614013813f0c76113c207815b02f638fc01f847d0ae6167432a84cf05161c8a058c8ab09ca14c40b1810501fe02c48318583184a2c2c05b857d119e0fe4261871f073a0bc205bc583184a412c27980ff01f2036c334859301be1c645d68867018502c6455816309ca1a4c2b7840f0e1602c4025805100ca018c16d859d0afa036c013880d027e1a0c808815a81631a4c207870b12c60f5c0b180ff115604142728531016215f406d85850e3223b430e863b095e00dc15e40b192c60f5c7d488290f5a20843fe881f190a20742b7853b01fe03e4455805f09ca14c426182db073a01a42ce85cf016211a409b88a50ebe153c3d785470e321b5434b8538816302dc058828b0daa12760ad86290939058e4cb81629157506c0ab81638d263ea440f8fc7025e058c2074891880a128434fc69f02b5221633a815a908726c4236860f108626c43078fb914ad210e8e58fb914b91fee20485388d2f0ffc84e84048c1f0d7c172846d0d2e506c307897c8d2f0d7c34b8157071a429c1b3846d02ae038c55a8aa91f52061441487ef062e27243cfc39d28411a5e9e682e508da183e18985c102b61b2c0104543827e056a290c17702b5) (ReplayFast.packedGroup 6 0x15c01682410a3a27f2016c5ef00ae00b462181ff047900b62ef805718422f6c2f7802d18da00c42de86450c8e1924638815d04aa0124619415d83ea0734633404980e2086c300922b0fa21e5c024919b09c901260b98057168e0b940ae819500c6012419a822f17d900c602b86df1842086c5ed80710bde140433c8c7108b63842016c7011842086c5ed85ef168e2d1430b8031005a070c16e84af1fc62fe42c1919b208a0c04308885e8063308410d8bdb00e207d43dd87c1200a1e94018845b18ea293c33c863d03f508be12d8c6680af08bc6288057154a31ac63a8b47168a2f6c65d809f17da03cc1a0422f80ae31d45fc873305c231ca02bcc5100ae31ac0568bda830f31ac6368c6908320e7a02bcc6d18a214c40c3853702b61edc14286bb188631c463a8bdb1976015c04f80710b4631a45f685d7093208c4274845b07b9061e2988c6d051e0bec62881a518de1b040ad8c750dae31c40c385fd18de174c360822f0c360eb441b418798de3144360815b18ea1b5c638863f0bfa06942e981871862121c345884718de08bc1d6c82d237e20bc5ca418782b63144637822f18a2061c5ed809f17d90bee2568c74851f31b463783ad18a21b040ad8c750dae31c42e986c1045e0a3c17d87da875b31441d68c6717b6085c04f826717d914c6636824b18a214c40ad85378dc231d2298cbdb013e2fb435d830518e114760bb87b6876f0edc031450d8e6631d2280c60318420b7c2ef834918e5139616e8bf8866f0cdc63044ad8b46302223dc46b0369109e1298144883f0b7c610441b873e106c00c81cd949a073220dc41f0fc5105e6c18d2286671e4c1998d691a2202746324311862204f2209c5f1082d10461078129081f0cd410c440782da170c0a244018972133453c43c38ac203a482343af85de04b414e8201063e1d5c544911a858318a426b82c086c30d840ad42e380c21132074c5650ac214bc3a880e9088a0b8c1cd40e98ac22e5c2ed803d0be2214c1fd860501d10e8e1b284e90f890e6e3b6852e86c327cc26683510e250d06396860508210b8e215840705c501d603a839e86230c4448842f982e605c49b8806305f20c4619a83331dad0be60b9817126e2244403142eb82b627cc266891e85d3348c7438f6723a23d82173cd0b0156317a0e9c1d300c5016601e85b30c2a0164203869507f50b0e6bd8d770d6635e215cc0ff0d023a840c642b1831a1a02155c4070c4a110a118c6d709321112116c9590885082e1cd806283ef0e0c03141eb8dc6421435341d3873225720e8c20100c5072607383270a0106c60da8a2a832313e42af856312ca008a0c6c0e50ff504fe2fc83fa825326244c340e9880e02ca03ac4cb10fd010e1b1835d0c55006e0ad8443099611ac43f40038662227a000c07505560bc400080030252006c4c1804301d237dc6ec86b10d0e1b9c4198df481d30bc4086834102f61ac40548cc3196a06c418886e7027d01d602180e90555010e001815b0d0e01d43db804280eb0434000801b1306056c0c68b7116e6000c20080750d0e0aac5dc81b50e5a11ac2d6890a80eb056c00d89830006043400082ab094a1a1c021820b080206340f0873303224ac2021c01b130604a4001810d000201d4054804303c21ccc65d82d5198d064616a8cba831b02a435b8cc280eb2c8c1788074827f20cc66040e98dc21a1a03acde31bb221dc65c401b8252000c08682ab177209140c685f30da608440bd823f0d0e09c465e81c900ae09c436982110c8a126400d88bd0322417c357860d0885015e3698a74803704fc031801b066a2dba00dc49900ae01d400d80e880eb238436982b900461c1403a8a012421015e470801500ae014c15982f9261507265dc86d30be608440bd86450932091458084450b1e242c23d879b0b5906463b7877308263e9c1a5418d91de2ee2094cbb904de1a1c5dc810d0006074c00082ab1306103c13185f30dc22c8c0ad817b0086378c5dc8055048a09b40cd8197197a0ac40e6404381521aec6604005895a1bbc0ad40039772090c131810d000637140f5868705be25ea001c10d03d600040548cb30d0e0b7c39a8cc680030434000800303d62ffc174868680072ee40868361000330145e9822d177205ec000823f180601c40018c110086300413781d1130632ec35d922b204a0722001cbd3180a08b4000823f180601c40b4817b05560bc40f081d3197630041d7800313061804321922b0fa21e5c0c89019000a0b941738129181a063437c87011fe2178460b418d9f3a0b4c5fa412988ea42b2001c6dd17721264138864520be32f43b0833505d60632000cc191826085c60282ab1772000413586e713061adc0ad40019826085c6028bd3045a05ec0be82ab094a0bc460885d30d82056c36b82c3130630040f88601025213ec81e822d06be205c2e88231107a303415383f92442116c00080030cc904a631f86c102b608b409488170ba20fec41e8c0d054e3a542cf41298e6a0e8a021cc11180a2f4c11682ab05e208fc6018c1900e217fc1168bb9048a1b840ad86bb130612641388cbd066a018c41381f70fa20b943cb81292442010c01180e981d2026a174c2df1eb50aae0238427015e25c2114c047045237f40568cc8853f180c26342298a42011c26584c5099a16ac25c8229161e10143ee913f0555)) (q (ReplayFast.packedGroup 6 0x84e2e6829c83d319f451441c78be217ac15e41c38706070a0afc15f1e7a08920e2c5f1060100a64d88028829b355c616809d19b9051e4fd902f013a22da022c64508a900a60e38437085610e401f802902e208141018045029a100c0e2826303d217c44a792b906020ccc00580c3042602640a384e90a721b8419442138136135c33c41e9807e053412541c5807e05342018045038e07144a7824a838b10e41f6824b01461b8447b414d808a00a40e3842b02ee0944129814d07da0f9c0e28322829b00a41298251049a05dc1018171038e10ac21c852b01ee13a408392930b9d041e4d4914301e6017434040f78b22128c15085530fba0ae409b409385424d02022c1c707c6024c274803f087210dc07b8029040608041f5804502e2160c15083768127071c1f583e9005203dc21b842b087200fc0bb86b1040a080c100804502e2160c12580150dc2008c0a6889301464b840498267057e0ba204bc1ef08990116129826503de11b2014c03f0682025c0f48045038e10dc21c824302ee096412e84e90d5a041c2978eb700523d946b88c7d043e3a1a083c03f0682041a0f4d1c70db21b4c1094097807e0c7404b803f03d20cdc12d8341008a071c21c91ad03064c5c007829d04b63d8c1598810812f00fc1a081e902ee13a419b80970926071c1f5858305de173c1434337838e10ac01f834103d205dc27484a30ace154c19b81c506ef412c7e78136866f00fc18ec5f1028907162b38553235a04da022c03f06820c7402281070425011618e81c5007e0d040e38437087205dc12f825909d21ab429780299cba31347788d5f1d3e00a402288fe863b07a4177803f0682051418e80d125710c762f8817709d20a441b380f7038e10ac01f9317053a19e42f8817706ce115448b833702720afa0f4c03f0485071619a8063007e090c1b38a4d0ac2047c8ec88bd007e0d040bb92f30289070e4a9888e820f17c446540f7838e10dc21c803f038a20ec3e586ed01ee094c1a084e90d5a14ba07bc1c70872071421b803f10761f2c37680f704b6041c12881c303d214ba0e1c9cd183a292c72b40f7838e10dc21c803f038a20ec3e586ed1676070c07b842b063a4a4c1bf84e907ce0ddc8a181710b9d0dfe31c872f275d0cde1288099068213a2191c4a309d107160e281c70856093412c825702ee03dc1bb84e9016e128a0e2c1c5066e00820a6c14d06450cde01f83c9038b00fc0e38439086e1f0c0ac80f70856056c1458337038a39a439793af025d07160e3843902b60a2c07b81c505ba2fda0e2c1c7086e03dc0ad828b038a0b746d04377807e0d0623a8144866f2ea45c081c5168103de1a080f702ee0bc207bc03d01a2253c1bf803f01ee0cdc20140f78682071c21b8439007e03dc7199365183103de06884e90b223f3c06481c7086e10e425d873f01ee0dda1bfc341038e10dc01f843906390dde01e81c7085614e42a8855f0ac64a7c4d4852f09d246b435685bb05310d060e38437087200fc1a0810103850d060e38437087200fc1a0810102b10d0601e824d028a03444a7431d9bba0c745104337849a0512199c1ef02190c0627991ad11490bee0908b88851f0ddc0b541c7851e0bec18083330b06071c01f824b201217c45c24333807e0fd4339824a838f071c82542a18ace046c14c41c78b060c044d882fb18620a3c01f85f5071e0fe409b82a1119e203c1918245023219b437080a3038e099c1318c81107607bc15f430182ee0a3a17dc28f007e05dc201428f936200fc222846b0b22113c23a8473080605140b882910402093c1288253040a1aac31c93d9101a14d42998431050e15a42e7803d07e600e40318959051e217c39a8332851f245ca18423196be2d3c04e8b68845f34dc6bf809d1921088e01f824a8437092c2f888f683ff462c0feca5f02b507ee26284cd163607d61af8712839f2f245d886bd179d03362e788a6802b0054066863a8297052c853403f807e17e40b68589039e07d433a81fb0b9e18ec9a080c907f6137442441fb82da20bc0fa80fb039e17e401f81fb07f603443ce41fb89ba18bc05341f58bf200fc2c481f5105d073e2fc803f0b1220bc0e781f58b0e03440b681f4839f17e401f8589105e05b40e783fb01a207d20e7c82f0522073a0ecd3d10c75073e0b6882f039e17e401f858903b207d63ce863a83b30f8c0b6882f01f626c42fc8449020217745ce81cd03e214bc39493fb0b261d440c084eb0d01073e2fc803f105e05b44cb858707f60a541ce885903b200020e6c7430cce14ba0cacab300c5061e5a9806282e7148c2e340578e7e10b429c4049884a144c2144031872e018a016c02d083e31ca016c057005a31bc0188c4300920a8c11a8c2103ba094c636837f18e105962bf852e82bb1bb40ad40498062310c02b823b18420b745fc85df0402198a018c15d009217d40188c2105ba43f42848bf882bb00c42ef40498a1a31a4016803118de015c0c380490dda31d2024cc6d1842088c02b815b0d6631c412c825f1866070c0b28bec806300b40248c69172a00c2024c049005a31bc02b8bdb0bee00fc1fc92d11cd606d40d281cf02b631b461985ff0d6622cc638825f17d901260168c6f0446015c22d803118d200fc14892d0806300b4637822317b601c4017854120020f843d084fb200a4ff419b81fc805b) (q (ReplayFast.packedGroup 6 0x6840cf807d01c6172a03ec15b099a12e44d8869b133610044e092ae809f005412b824d04aa05bc01c91d9009e16cc2de81a1024e0d2c2b2807c809f005412a824d005205dc0ad8013099605bc01c8291009e025c05985eb0425025e265816f007e10243e48127063a0ab2027c34502de013c217924b024e039c18187e90695015e7db83351dd23b9c3598eea802700fc00a824d028a17c412a825702de00e40bb802900ae004c0b2809700c603842084165849a095412b816f009e068409480bb0426018a009c03f028a17c40b7802908f211c433780e1025202ec03188bd068a02fc0b08013023e28920b0c127114d038607f804680fb05bc0c888bd024e1a8c03e8a2501c2184207ed3e500c5015e00a82570052093412a8057007200fc00a824d028a17c40b7804f0385025e2f8818309e622f48ec812725e5015e09480bb0fea018a01cc01502ee056c0148039007a025c12b8255049a04a407e8057017604c646f806280af132c1f3839500ad03f601c8029002a025c12b82550252093401e817702b64c5c05b829d093e018c05d84cb07ce0d9205dc40f0f89025e4d88097007a00540bb815b005202dc05d84cb098a12e4266842d07ce126c58740bb817600e400a8291005200fc3e2863708d9032e01f92c11b7102ee01e93171362025c2f58039002a05dc0148383023e0a749f2852f2682096c1fa839506ca0e8c5588d32812f00a400a817702b602ec01e8291007e025c9f2846c817700f400a8291007e00a40bb815b012e030c05b93170176222408f846c817726c401e8015007e00a40bb815b262e00e406583f5099617c43e2814502ca02ea065c015052200fc014817702b6025c01c80cb080a1f941d180bb0a5e0e0c23640bb80720094014803f0175032e0148039016502ee16c8ebd12023e1204bc03d0072361c26583e700ae101405b849a80af133425c84c513622c3a00ac029007e005402680570072099441d40578052013400a81c7007e02ec02b858f0b262eec92182ef009e014439a852f03ae060c185872680af00a402681c7007e0abc02b8097048a1e2a04bc029007e0abc04b81c7048a1e6a04bc097002a02ec0d2882a812f00fc026801500ae06fc07e80ba80af00a405d81c7002a00fc06585bf033e090c0d28057009e4c440b78096819700a40e38015034a02ec01f82af02de1e6c065804f0b8e068c27b8539061603aa065c5350a4e20aa05dc029009a005401f819b1075025e46b80bb0385015e01f84f911ae090a026c1310052071c01f82af048a013427984f707f605ca026c03f002a00a40e3813100ae032c0b081a70e66491c15782450f36090c101804d07f626d43bb8a14809b00a40e3813100ae091401f82af02c2005404b80cb034e148c31483e30a5e01340f441618052071c00a813100ae032c01f82af048a1e6c1218203034a10ec90684f302c2171c311819910ce21e4302419982b62e3c39c81ce82c316fc0eb84c6819700fc15782450486080c014860904c6171c50a804f241a008c065870d0a1d015e0988029038e00540d2803f055e38d40c183f909e6148c314816102de1e6c2e3870d00ae056c39c82fd039e10c202bc16f034a00fc5a1805706160df20b0c1310052071c0c18e35002a00fc92381a70e5a1ccc17789b506160dbc50a4131802a00a401f8039007a09940d388d30a15025e00a8029038e00fc15780970496090c100813107ce2ab433c41318262086c2bd83f48263069426f85a5098e1ce439985bf1209025e01481c7002a06942c7809707f20fec26f82890b4a13cc26387330c0a03cc8374097805200fc0e38aad11ee10b401f82af0052071c00a81a505de1e6c2c785230b8e13dc29c8aad02b610ec97b82430b4a080c100873911060df407581311d4a0e9c42286bd18a5016633e861503d100560148161002a014637a81fc802b00fc1578029038e066400a88f904ea080c0b082bd00b21e2c028890300c609ec0f68675012e075495c4097807e0abc3cd8063018616b40e18039012d01663cd878b0b2607a45168059262d07b615e806304f623e40e381d5089a07bc01c804b115e0fec297842f09a2026a0eac44d03da07bc39a804b0e4d070e2c4863a82c3066400a890302c2018c0da844c82c300fc125805103320054481806304ea080c13d8029038e05841fa920d07f6070c33a803d0a66181c0ad84c7262e1e0c26581d5041e21146f78f0282c300a40e38199002a09ec13a820300a200fc48182af0b0603440619317136a04dc2b381610136126c29a85330c0e217c187881082c3014c0b041c387ea0fec85d800b01350146853801583320054026c03f055e070c01f824302e200a40e38039241a16241fd8183057a1e2c2178675009a163c85c879b0aae18c2026c2bd0072071c0ff879b0a5e155c2c987710df500560e180390b0600fc18582af048a00540118051009a00a40e38245268215744bf42878f36155a0e1c029007e090c1338a14833300fc014826503860662132c0390337090c1318a148333066c0b78029038e00fc2c4824304c6066431d804f1429066601f830b02de09940cc868084cb00fc12182630052043407f812883870984121419b86ce429c132819f033607cc49f81c300c509961b3816f0052071c01f82af03d2087c0cb88450402090a10fc367057e) (ReplayFast.packedGroup 6 0x214c27b8721021e450c08d813f27b20a640b380a3029a03ec082803704c2131c0df844c82cf00f48a1811b00f2111422785850052120c120828e829b028c12180fb1c2d04fe2c8849504ba3964051410f94120622075c23d067a2d7c5b4809f175d01e603c8021007a00a433a861d281204042c2912902ee091434080ff01e6092c47886e725ba28c40318485044d01e60bb824513ed00f601e858500f2043c4d48137029a03ac0ba80ff033d03ae0a6803d00f2092c2c2810f026e00ec0758445089e120c9a0813e829b00f403c824b0b0a043c09b884101d6160426e852f0e3206c4493410f807a01e412582170b0a043a075c03d00f2092c10b858501d6043e2b3811d023e38fc46e40eb807a01e44d485a30b0101e64d8803d00f203ac23a85851256043c4db87b70b8a04ac01e8192821f00f44608717113d03ae41c91fc80f311d401e824509ba1b8433886dd23fa25b44b480fb12a900f64d88177007a01e41278253113e1614151811f117e04dc2978841162d01e644f8585007a047c09b803b11d219fc2c2811f026e16dc2fc8e71149a257c4a2403d807a01e423b80eb25ee043c0a691de821f03ac03c92f70b1e00f413e81770f320ad4500810f025e05360d091fa821f04ac1f740eb807a0d0403c91fb125609f438b8063054629fc831928906a60d6c1ab84970e96453c2f24079828a00f60d1807b02ce0534127825302ee161401e92f7122e15a498b8483018a0f5c9a0810e807b16140d1807b02ce0534126824f02e205dc151852f0b460e2c0d38483137226a4097884500f200f407583250619069e38e88450771068e0a6824f04a605dc2c288bf0a5e168c8ef4167829a11dc1278253113e477c45f81a0829b227c1e3820d034616141268251054605dc22d847508de2d6449e816716b20a8c119814d171a079487684b082cf059c5b08cdd03ca43b416641a3971608cc5af4193842e2dd43708193037a21b446341a18b4624aa0cfc8a10472160420e86e70b31067659b835f08b1066e7878c5f083a3c7a0ccc67502c9064601f887c831f0a5c5d5418385361edc43041738aa2157c23e416f8e7216920b2c22308fd001e31b8006821f018c1a9835706b6156c2f240a1846e11fa049c331279a02461ac8496811b1b6ca088175044501f627b8523129901662c2866f070d015e03193710b9a2932029c4cb20821ea403086190ffa012201cc9b1002700540bb815b00ae132c00983e503f5004e00a817700ae00b401c801306ca0bac0c180910125004e0298029002a05dc0ad8057099612e4266802d04a2096c0098039052200fc1f18145247219bc18c89eb125a1e2c03e80590a5e02843e5899b011a469203ec589007e14d42968409085e173c0e187cb078615aa029c07d002a00b412d8013007200a401f8589053a014c94f82290e721ccc087906480a701f400a802d04b60a7402b8251002600e40bb816f05f2056c265843b02ca173c2b1855d0256014c2d68731021505962c4848b02c905be03e801502ee00b412d891682cb018c188815522860d820aac10101924c2c821407d802a05dc0ad8057099610b421d84cd0972004c1488029007e15542b085650ad2126c1b289eb1352450c079839b02020f4a02bc015005a096c01c816500ae01f451685690ea60bbc0f4852326820fea03ec015005a096c0b2807d00ae05540bb89170ad21d4498b934102021c440e6405782ca0054016825104b605dc0ad80290be217ac02b81f682cb00540bb852f02ab0054016825104b6004c014803f1d223af47c58f5f1dda3e7c3e88797035a063c7c28f4b0e6e029616f8f8c80fb00a4023402d805201f4016803f008e03fc082871e80fb01f401689b1002600e400a817702b60a4401484cb098a12e42668395087610bc4cd8b0f13d624b4050859300ca1c6414a81910c2a3efa050c17702b6133425c869b164e1fac200852f210101f653f801480e71864479402d807e00b40a2802900fa1f1403985eb1362004c01c801502ee0a4401f8171040a080c100824f0a5604a40aa80a1014a164c0f4870f0c0a03cc98b40a58c6e0afa050c1351c5a1c3c297407d805a01cc2f589b1002600e400a817702b600a426584c5097213341ca842d125a2c3c2c484811cde114c083402d80e626c4009801502ee056c1488029007e01f426584b9099a0e544f5802d014202ac64d81ab193902865f98be717d21ce40d48bec805b028405285b9005a1ce45f1407d8026005411e8029007e1f146548219009e18dc03840739362004c00a8177052200a401f807d047a05943e28d87195208640278071867e01cc0388ca482cb056c26584b9099a0e544f5869b0f962c9429783a9059501f64d88013002a05dc0ad8291005200fc3df807d02ca12e426689ea82cb0054014817702b61f14093c2c3013a245203ec039005212841ca93b1017a10341fb83f90b7617d4393404f9ab6027466f4013802a05dc0ad82910052095c12a801309960e54027806300fa059492589b1024d059600a8257005205dc0ad801309960e54126816f007206740b289b106ca20d434081c282cb013c031801504ae00a40bb815b0026132c1ca84b9098a0f941a88740824f056c04bc4cd09721a6c2008369025101f60278063002a095c014817702b6004c265839504aa05bc01c829104fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf219ec8530c0600e219bc00b172e05ec177864d00710bfe1998337004716140e080e9001605b411f8241007e00ec23e8173172e1fc42ac80f901d6243405f89bd00460bfc2d6433783a2090a199c00b08fe00fc198c1d102890856129803883331ac410a415b8332056a0c1c6b103050a7e358829e811b02340ad432b8d620caa196c6b1238d0ca6358847a864b1ac426343238d6211aa18fc6b109c50c76556815a85830b040ad430f8d62101a184c6b109d1018e03183af02b50c0e35889168603252403142fd8d62104a175c77f02b5006e358801a85d31e8c03141798d6205e216cc33106ad0b3635884d885971ec403142c58eb6018a161c6b111ed0afe3588684836706cc0ad417582ea056a15ec063058a056a010c02102b503be35880ee856b24840ad42b38766056a157c6b116b10ab669f806285431ac45b5429d8c3e018a14cc2ad00c50a5e40a8062851f29040ad4289866224e2143ca8902b509f67d6806284f71ac44c54125824a018a139ca4d00c509be3588dfe84db15dc03142118d620842133c6b10b8505460a880628023004403142659742018a131c95d00c509861848062849f1d6403142398d62255a11bc3310c4d08c619882be844f1ac43cc42238d622f9210dd15300c5084e35887c684130824031420f8d62351a106cce300c5081e5a58062840b477c03142039406018a100c6b1256d07fe358893c83fb0cc447041fb8d62238a0f8c6b1208d07be35887b683db1ac449441e9866229220ecc7d300c5075ea03806283ab1ac49f841cda81a018a0e5c93100c5071e4188062838712cc0ad41c1a012018a0dfc6a300c506f69b8806283631ac497341ad8d6246d20d5c6b1247106a603186b125e5069e35892da83471ac496c41a1853a018a0cfc8bd00c5064e8ec8062831b3f94031407b866201ea0bdc75700c505de106806282e31d5403141678cd6056a0b0c6e902b50556372815a829b1b840ad41418d9e056a09fc69d02b5047e31a815a82371ac435741118dbe056a087c6db02b503e61a5806281d70d3403140e9823e018a06fc6b10a5d03361c9806281870e64031407986620e9a036c59324f501061da824a802f005c3cd8866801726c4005403d88a604744b2403781360aa400b879a804f1acc2e98ef51ef6399c69d400d9eaa0cd4772400b85de00dc02e803d13f213742c280290016009c4d49409052a477c2b1855d0cee19bc204818d0886178c4898384801700dc02e803d13f2133c26e8029001600340678041021e026c30e93e504821edc051852f1ec6292403684430f9225d4139406d8a461ccc5024027806e017401e8029004e1024072844300da49d42af855908a214e421e879a80db00dc02e8027007a00a4204844300da116c33b866f0f3606d429183fd10a613dc0c680c316a22f1c5c681010a3e07045de406d807a00a401b805d0812110c2c284dd007a00a42d7852f0a46164c0c684f70abe2692013c03700ba00f40149063099e13742c2863b0b9e03cc34091290cee19bc013892b0b2603a4500852700fa110a013c03d0052161431d8681225219bc33b845301e6032408085cf006e0174013820702c20044501825b063e0aac3518b6116a202a45d84027807a00a42c2863b0d0244a422980f3019200dc02e806d004e08f4066825b04ae01e2013c037099e00f44fc805d00c6024c01380290b0a44a433b81010146241c06f826d036a07c206fc8870f2a3202036c68101e6032403680a3040609bc138807982aa0c42036c23d04be033202ec58500ca01a417780de806f161401e802900f2111422784830cee19bc177803713520a5400582870b0a00f40148079088a113c24182ef006e0a5400589a90236158c94f866f0cee01b4495889900b901b600584450b2219f40e540378b0a00f40148079088a113c24182ef0cde19dc01b867d00da03cc177859101d6103429c84f70d120622075c2ef017a1a02036c079088a161401e8029089e120c17780370cee19bc33e8591094a4f9445280eb020a03e407d886700d903ae01e914302364c5c9f28079088a1614014844f09060bbc01b86770cde19f40758495081625643bd878310a61cd486d905a81d71ab4075410f82f60102075c8a50b2200f42c28029089e120c33b82ef0cde19f49d793e500c6450c08d931702b620343c1825b04ce3d8c0ec8243056605ec226806105162a0a01bc079007a111401b80eb0932021c227818913f2450c9f2811100c6024c0878f631089043e03181411fce2074a118359065a17ea01bc0eb0b0a00f40148079088a113c241892b01fe012c8a193e505de18ec08d8037051d03ae2c2803d005201e4222844f090624ac4fc867702b603ac17c805d01f6043c11e84170d56087c263861920d5043e01e8079088a1614014844f090624ac07582f900ba03fc45285910622043c9ec88670c161c0c429410f81d6161401e802900f21114227848312560be402e80ff062219bc33b863b006e1aac42f816a80bb161401e8029089e120c0518241047a115c02e8681008218ea02ec40d01ca4f6412c805c81d7161401e802900f211142278483125619bc33b8591021e4f9408f80eb01fe033c06480f308ae0bbc11880230d461034308805c821f161401e802900f211142278483125627e433b8063074e1bac05e86ab05de) (ReplayFast.packedGroup 6 0x5c2d6806f0302091c26583fd1b0e113201bc07b01be1c6401b8023001600e45cb8782806f01ec06f8023002a002c19581f700e600fc11f8de51e5200dc20d4073860a01ec06f86ad0656002c0398a150252094c0e48097017501ce177805d1c0201f407d807280fb096427f4073889a01ec2658015001601ca03dc023001614840ad406f802a002c05340598eea037a025c25f0071008e025802305460e7401185210096002c00a839f07ca01bc150825100b20f140db8a3880df0164025800b002a0e7c1f280230a420ccc0a2821101e21ae41e840598016012c00a9435073d012e01185210546005400584cb0096076c037805904a2094c28e812680b3008c29082a30096076c2658015001650d4432404b804614842658015001622a401185210996002c76f80230546002c025897303ca0f5c29084cb00461484005847f055e344c11984d31ce5012e011852109960ccc005804b078a192c17e404b80460ccc290800b1d1208d47b682af05be3dc2011c363004602540258059050617ec25b84c90c56002c011869f0631016601181750096002c00a844700b203fc794405985de002c00a8447052a37d46f8841900c9012e4fc8023012a002c023804b05020a0c2e484970bf6070c06d404b8046002c0238175002a111c07f81050087367c1698efc80470a1400a800b0046060c02182430da209ec35c818e8087002c01181830972161432581fb089e010a011c00b0141005600580150046016403e804b129608ac0bb807b015501f6011800b00fa05140b2821508fd01660058059051e01f40d940598046002c0ba847e8097079c1514023802a008c442811109ce03f2011c015001605bc025807d0046005439c800b00b2179c05681e7011a00e4301811b053e0c1405840ad802a380400580a3167e02b40e6408d8016161400a847d1e5204043ee407d802a002c01f8b6d1e51012e01185e7002a002c1428239066e1ed413382270096037c03e82a3039e06fc5d782c480fb079c0f08b6680970054005816e8047005439c85e7002a02bc03e802303c239841214023815e19142f3808d0422005403e82450cfa180c330877d10a6012c39b870704d2090c0f4802280fb179c12e807c815f38ec04685930b0a002c4fa85650ad207b401c847c811b179c0a08885021e059c0dd81bd052d01f639c82f90f11012e2f380150e720bbc3b540359e4e1d747914015806a00542c2800b0e66412c9068049867e3ca401bc0ff13510056005804900b2023401a804d002a066421e807d015e097c025831900721fc401b40af811a02bc2c280eb0296064425c835906a218aa0c8c0af002a0644075800b0f8a077431b844c83bb002c12682550821066604680af01d6002c26582e30f89052e00580b12132179c0cc40af80920a4400a404b82960e32024c00301d500d604680eb006a012426682d9002a0644025808d006a012426684b90996095c02e83d30522002c11089ea8097023402484cb0972133401a80eb001602c434d83551649012600a819105fd00560248015006b002c4d64015802a0124046800b048a07340568b3f009600d407f888a815b0a3414584cd015e02b435e878f17c634ec0f18304839b002c78c84cb00ba0b9a0e3c00b1efd06fe142800b1e32133416c40498092005604681bf0bce005419b81ff0422002c121827713a244da024c08d009a06fc00a83370e9a0122026c58f0b26037a024c1bf011a179c00a82cd066e084432a858501d6185c00581ed09d6046402483190996060a024c09b00aa09d41a9836706b6125c31584b927ae145a00ac1bf0bce16140058059048a1e6c00a8243007e37943f88173172e11f479489a91356156407f81c71379005600a800b0b0a073423e804d04d6285200ac00b0b0a073423e83d7037e1954046861700be10ec26580490ffa213c3638683002907360df85e7048a002c02c879b0abe1564229844f0fba02dc07f800b142a071e0a582a8837f002c0b280eb0016085c03d822a811b03ac290808d037b14840de852100160bac07e88850fe20a245ba40eb837e03ac005815b037e03ac0e3810f0569071e07491fd077616020dfc0eb0a41064600581dd054606420dec00b0b02056a07ec2b3110903ae07e8603067a0c3c07584cb0016071c2c8844f01621a9420291a704be064c0de80e911d606fa0e3c30f067a03f414e86030016016408d40fd867a0c3c07584cb039a03f4074800b0b0a00e43f88b9708fe05cc23e81c701f2008c2ac824304b6095415c433f8016159c23e433d861e074211fc00b007e08fc23f430f81d602ae18783370996002c23f83e3241a0cf4142800b049622844de80ab04d6341435a8d06861f0c3c0bb85e7044e08e419f874d126a0b1219fc4cb067b06d41514177828a246410b40eb801603ac1428177174e2e9419e84b50d4205b42f6822704720b1219ec0eb02ee002c4a583378bce0a820bbc33700160a8c0ee817703fe0f1219bc2a303ba0cce0058ede85ff002c17f8f4b1ce60b7c192c7331e910bfe00582d109a61ccc74841c180163a441688f4a81d70ccc17f823d0b0a0704074833701d609b47ce83330b0a03a417f81c7067a08f40e081cd01f2096c12a800b08fa0a442ac8173106a179c2df832505710cf62f3866f0f3608f40758471067a16fc38081bf0f22)) (q (ReplayFast.packedGroup 6 0xafc004418f88c60022077c009001603ba0c5ca0b0011060e005826f00110426084800882fb2b54004417ba02600220bbca17001105d6391800882e70bb4004416fa5fa00220b3c00b044600220b2c0090016084a0b1c0090016083a0b0c51500110576004800b0401056e004800b03e1056628d800882ab1704004415189c200220a6c4210011052e00585868283002c0ea8008827f002400581b08273002400581ac824f06ac0044123801606a4004411f8012002c0d3411b8016068c0044115a40e0022089d0c10011044684d8008821f00240059224820f07bc00440fd801646b207dc00b1f9d03c635d800881d70a2c00440e3851a002206fc6570011037632e800881b71acc00440c18d82002205dc65b001102c632c8008815f002c3e78008815b002c3a440ab80161d02053c00b1635028600589948137002c39d409780161c9204ac00b0e25024e00586f6811f1b0c004408d89560022041c4bd001101f6362800880f71afc004407389820022037c4c5001101ae266800880cf046c00440638c32002202ec00b0bb101560058924809b037c00440498d9a002201bc00b14ed008e0058998803b002400584cd098a26c458d800b0012131426681f4802b02dc152830502fd0026005801d006e002424880870046506c0ab805f002a0c7402492830701007600580090922021c011941b02ae00dc02f80150092130c1af801d13d10126005824910521eb405a827f021900de004849105de235449b401580aa00dc0048015091209140ab80e3065e22c489a8632802b008c290801509920e7201bc05500ba00dc0ae90e3009900de02e8055001200dc0a6824b03be22c4024800902ae038c091834e80bb01540248009091209140ab80e300ce04bc09180c9011d01564128008809b05541e3404980160c7461880090092038c004404982ae1e7a011c009214e0c7401185fb06b2030a011c023063a0124197835f13dd012600482ef092223544584023801200760ab852105e1004e0058b1c8013004c0058543003a0024177809306be0d740748999134e168440e8829205a1fbc02e82bd02be25bc01f83172056418c4a88745133e047c197817d0602061487e82d7073a08b200ec0090a860d7c1a8835d0092007401190628093002c3f68801209a168458e401d80120d7c2a1801d02be4d140268a8100924e9c9a3404d80160d741af805516662c74595818500990156005917511e90126005835f0a862a0454581f314ee4d640c28a7d073a0b0200ec35d06a20bbc02e401380261c2400e80e717361514193811f02c2043c47d824a803b0024384904b003a0c742a180490e162cdc54287df01ba0c4c164838880930d7c596401d863a267438589a08027004c177800906a20d7402e40138a860c740048049033a150c18e8805003a288c0a8801280930d7c4d0401d86be2a12009c00b063a1fac1af83131f4a0efc58d89ef165a0bcc405827f023e0cbc29e818b00d50026005831d00261e3438987850a2216342a185fb08b215e43a3801d100a0d0c456871510de21c443988751f8e201c024865109de018c5c8870b00aa197c29e846107b6117424e854d0d360454089808b25be470c289850300120b1c278406380160c742a184590bf622b443780490ca23f1c389857907ae0156385850505a60b1c8134049863a17ec831835906c6008e01f82bc803b004c00e831d00430d642fd401d863a17ec3c0836300b9004e010801306c6125a009c021092e0d6400580210e76130c009906309da457440e902d03ee123400e8367019a13f44568496803b002c010801320c613b439d8497003a1c2c16d849c803b002c0d0874503a2064c01081f7091a03a439d85210d520e94341801d04e9004e005873b098615c418e804900261aa4341813f08960aec902848d0ec61da43a2874f06ce068200ec27900aa026c94f80630039008603d85a1103a01cc03781d103ee148403e8fa50106030402680210dc6022c011408383ee14642d0881d10064344371804920c60c8434c407d80e601bc177805d00f6168440e88030e9601f486886a70092418c190869080fb01cc03782ef00ba01ec2d081d10a420304010804d111a1a9c011c023029a085a03dc00b00e601bc0fb86f70e92176403d805d83a21484066805d03260982037c07d0016150c037914b0e9101f62b8914b0a860d6428c407380e60d8c2a1851880e701bc290914b00e6130c2d08083052620a43d683630e9608342e482811fa2206419380c100be005c0ac407b8e4a2424149808709ea1294264889080e7002c1b185d880df002c2b985710bb1017606681d104da05ec143404d893a012618e869f002500f62b0856301f100de005868f16e9008e40f87ff103a200c6a290b50d060ffc0b1843f0caa0f5c254401781ce0c9c5188544802b002c430829b0dfa252a005c9b1002e01ec011800b006e00fc01c8305002a094c50a8c4100ba071c1a34015802e00dc02482f9004627e401c803f060a00f400a8145048619dc1488259027201343c987cb043e08c430680e9020d013600b8037004600fc03d805d1c02132c0e04049804600e401f825d04d2090a01bc0170b0a01ec00a800b009201d200bc07b0046037c38c803700b2082c01c807b0046002c23f866f0cee05cc026801505de3ca43f88681019e) (ReplayFast.packedGroup 6 0x1d84073871d064e01348408b9b036a00e40478880807310f42a44035807a039c19380350b06418c0698b0b036d00d6008803d064e1c7407382ef0ec226c4010801d036601f40ab802500a202141ec8bc3178214e401a830d1ea2184c02d8379066a0f2c0cb85110baa3b8405e82db01d62e643408038806b0044010805107b226c40d9801d0ec201f4042803d1a4a1c740738bc1178614e41938f430aea015403c80eb00c6014c51d8f091ed6021c07f886704ba00d421a4079936200840ab80250f1e452c2ea405585ca06940cb829106363ae478487e1013e0a9c6b988bb04e23dba01ec7611362008400e81b302ae009403c8237009a3d7a010c99700a226c40128021002201bc0128161007a457440e902d01221d8401281190922053c04c81ea80a326c4012865102c200f427694170de500f6008857108960452012c02503b200f424b89b101d21d840268093002200f44d885fb00e6026a01ec011016200943b080e913620bbc026800f0126015471b81d1025e04fc08d89cf01920adc1db4025936200440748761003a01340ab8093014202c40128367007a1c24007805105aa3d32028c04d139e01341ea873d0a52014475180770215014607f8132807b00443a3857901621d7c42d886306864b0c288402580221d84026801d02ae03a404980a1004a0744127819f007a064c04a8123015e05044e7810500a1025600880a101621d840268095012e3d94014889b20c61c2c27682930d2102862fd849701370a4c3a5409780221d8405885790e8e1d7c7b28869189e226a04ac0111ebe3e24058815e8127039c0668327055a2e6c840824f0b160d22047c1b30e3606b2042c03f035217ac2f881450496094c026815280fb060c0b2804d1f1101ee0598029088501d60b2932a80bb05cc00840558306059471b40378366011a009c06f006d0046008805d002600461af8010803705c42bf829c802326c400d8010806b02dc24f4011812a01ac008853b0142418c06883630052032a008c09500d615cc8f0881d205a0d641b180e90022025c01a809b043602b43a388ad02b20d9c05581d1013204841014035a2e600d2008c0e9001e024c8408b9b01ce004201ac207015900be02289cf015d00960c18dd4801f003c4d8801b809a0d641b181f6801f0d8c0078005003600740128e9100520ceca188103005e110a012c00f006a00a40178024806b001400e80a4805f26c40d98075020a08a2012ce01136201540d6401b804a003c002802f00363e5478f85f316ee34dc0548c90803700140078025005e00d42f9810f16ee006c03d8f27175e000403b82e11b4501ee0788d3b0152325201ac02f205e00d470080a913f500be01f824104763e547bc8ef3005e380426d825704be06e476281551f2d00be70088fc804b003c0028655017602c47ca807b0182087401a8029004a08ec817807d005e02143ae8ef680fb1d747be4025800a19540208e01028d003e002800f0caa00941258035121a27ec054902e804b003c05880bb0caa00140f3807d0bda2db441783fd047626d4012902f014202141f8407d801e195405d814506b2074203bc12b025a056a007c00500ee003c7cc4077800a01dc007c13f023605042f3864b0c8e0bbc1ac83b704e60bd47ce82b702d6003c0f083fc80ef0b7c1708e9916da36f201cd3d51b3d009e0c9819505ea3e72002c067000a060c2f7810f015e00e41c840058e6a0014033807d004e109c9fe825304ba0c42013c0670e6a1cdc002807700fa0bbc395808f0bee0f049fe93fb029602e42df823b076e0c44226836704b606fc084822f01b6009c7bd84691a75023e39a819100721cd40c887371362014203ec7370e6a35243e68583026e03a47f18003007e424203bc067020a04ba033c7350e6e001439581c5032203ec5578c87020601460188074800b1cac00281830e6a1cdc2f7810f00a200a400d85ef015e046c9f4854905de0e442c180d502b60474095855706de2ee200dc18b1761001612587350b0200fc39a87370f0e006c51f86ff000a1f3452d93fd072201dc033819b018203b2033c7350e6e019c00240778e6a1cdc7918f9100fa3e2403b9435005101de39a87370f0e006c00287cd072228fc49d8a5b0dfe019e221840500ce0c5410b401b912a1e1c2fb87350e6e1cac07d936f0036111c0e0839f00fa023c4a1401b800a01dc00d8216806306cc018401b800a06c424a801a8363193c0d882ab1cc2019a03bc58f135a16a4051821700ee126415441c587824dba0e1c5ef015d070643f839e82ab175c2fe88a30c41049e16f8f1682133d9412d84da814f17c4093810f05490166167804c806306b40148054804710140d6401380b2004c053803106260d440aa82cb004501660538031003a0a4c1b8802328360162053c9b1014d01562028442806f06b40234031806e26c40738055064e0d440748031009a42045cd80118bd20042018c3270e3a00c4174930c80b30424050400980b20022013c027001106fe9f9800880a7014c004415382a60022005c00b038906f6005832d001106ee004800b065106de00583f88367002c191800883630024005831e835b0024005830883570dec00441a980160fd20d3c303001101d603a80088347002c183401b8016006c00441798012002c0bc41998012002c16141918016))) (q (q (ReplayFast.packedGroup 6 0x94412d800d00ad008600e8020804b096c2518639016e1f74079806c8043001c26a801901d2009c001800709aa108c21b80e9268206d400c80e3080a342c5f18d290056008469c811b027e05042f3820904b60112010c01103a233dc69480e90caa037c3b281450fa217b480383df11ce4c5c24790fd06010066008818302de06ec1514015950a03a414c4005800a1c7a003c011004210140378015088203840088003002e001c0108405002a110421f806900ca505c17785cf0c2e418c4d8806f01c602dc09b82a50ada1a0c4d0899f0a7605ea00ac0110032052c0378021080a005405980a7028a092c020804704a6009200ac14b004217ac07e8014803300840688019007e0052010c0031362001c1a880e92682505c010402780720132010c011002e267c0c289a0801312fc78b400780060044071806f000e00840b9803f004e00440018007004201bc0048173007e00ec11d8035007a0dac1398263017a0a442b280bf077a3caa01ac25b007605b412e80c91b21002600880030042001c0378035003200fc11d80b700120dac01e825b04ba127a01ec0111ea23d642348d1a8013004405b9317026209cc12d84650012127a01ac003002201bc0718f1301ba00ce01f8027807a3402010c0030022001c03780e30b1a16440c18241020e00fc5d18f091a023b2c1e6807f0102119c22f81690042367c98b80b7001600cc08b8339004e204c04380890f6605fc63f83d901b2031a019c0b7262e367c0748889005f4ff41708f16804f000c2c68117079e0ce499340218022000c071806f000e060c1208ba50be6011c2c880768017000c008806f01c63b2c2198ef8800f004403780470b22001c013800b0be201dc00380270be202dc010810f093d008601080190096001a013c1450042006410a80068043001c12585f10331001e0038011000601bc0718e6302f2049a003c01100de00640038021047a0a4401387c5043200bc12e8255072a32a4027806100e100be0088003002e01bc3e2813b082204a407481f7027a0dcc1d581cb028208944f881af05ee361a013c011000601bc0238019004208f4012825d04b2009c1b5827301fe4c5a013c0110c8a01bc6b68e7f1ea23acc044803311fe05047ab4025893e03fc05b4021803a0064198401d86a2000a00cc18300b9001e001801100de096c04380e30b1a001c1b58117079e3d445df8fe90f66119c22f846910263d6419c823d1db5001e008800300de011c00c83ab003a39cc082800705c204046ca401d80060044037801907560dcc04380e305be001c02f80b50f56208c2d0801703ee26c459b400780060044037837304b6007412b800703ce0c947a540078022005c03781f704c6001c4f8401d802201bc3e2839f035e00147b8841d1301006612d8e7f05a20b7c16e8f3f1eba36d408187370031005e1af8002801f049404c8565031a074406181d3030e0bea001c01714fe009400189b10bf6125c31580110116112c007811700de1684896881c8007007417789b10d5a00840d98003017a009c0178035081a1a0201ac9b1004206cc3568017262e02dc1b681a704b6127a017c49b0abe01b2013c2ef0a6a039424d8681016d008600184050d5a1c644d8801700424c5c05b8026804310147e1859105de06242af82b0803b26c400b800f003a116424680210ece1c740738653005e07f438d402f802226c400e84590b4220a43d688210ffa15c4037801704fe14fc0d9807d0522169c0c7817d02ea11a420a402786da4f140d34017804a009c8d5802725ee17ec007849700421d2c017832701ce4a2447d8016805f004401392f70bf6003c24b80210e960e840398003048a1c642c9830b064e33c498680e703fa060404786810e3d000e001800e804f007428c802586b2003a011c5f30271003e0078023003a009497b83630a3100961b185fa8047003c00e89b103ee1162007c023030607dc00880230caa165c039801d004a009c01787cd0d3245744118851006a003c30b81b5009203ac2d3400f8b6a007428c804d0f9a003c5ce40358b2e01340e180ef02d500be00880270046060c32a859700e603a400e83d7005200bc34c915d103e029c3ff84a90dc500be0c180290be2002c2c1804d1792056a013c011004a008c0c180730b2e03a401380291df60212013c011004a00743e681850d310096008801d04fa12342cb807301d2168440e8803004a009c0d686e3008e4ccc1ff934101fe033c0d14027802203a4012801d004619540c185970b42208c42885250b2202f42028035004e03fc06480cf03461a0401888990ff2185c2d380eb02ed009e0088023003a09f4246859701d200940c1840503a2168440e8fe7040a04d40eb811b009a09b41b380270ece460c043802e806b03a42c18162804b004400e85a1103e3f1c062919f26821a62011c011006a01d40088597006a01440d684870366008c2d0882310a2007410381d10a3202c477980250b4e03ac08981770bfa07e43ea868c804b06d40124051802201cc074801d1f1204440b280390a3100d6008859701d2013401a8173007100d62cb804d0e3200d201ec01125523c4a009c0130021008e0d98022807305c40e8820b01f100d613281ac804b0e7403d402180220dd48a685a0803b009401081571362007401a8359014100d601a89b1003a) (ReplayFast.packedGroup 5 0x4a004c0270002005400d8029035a2e9c78c8ba5009a008c3b880090486002c01f85f300ee367c3e6802e8013000400a864b020e070c00440238052000400a81ad1e32013438c815d00460022013c001002a006c01481ad0066092a00ac06b004e0082007c183035a0172000c0070002135400780590029003e0078000802306ac008404988ca0042001c151000501160a6801080830f3c001403d894e004201dd0d1002100e686f8010806b0f64008403188960042015c571002100a60718002804f023400840258106004200bc01713d9008600b8b24803f005c58f401b86ba000a00cc017133d003600b89a08003000c00384d5001a013400a800101c6101400c8dfd00f6380407f8f0105a6368a00cc019000e1354006804d002a02f40008405094a01ec177805f1c02019434080b7262e006c25188e5021d006e0018011002e038c043825b016a06843d387ab1fce208c1e7802480330044001800709aa00340268015005200040718405179a2f1400c8e3700f60bbc05e810500d23d141d58f6504ba095412d80f6803300440018019002a00a40718bcd08d2388c7bb80db1ef601ec12e81051eaa0eac7a240198022000c00a802901c62f3469b8cc91a72036c69d807b04ba041469183ab1a310056008818301ba4caa006c011000600340c1816f06a6006a006c001000e1354202859100621c64177806500d2173c44e806d1cb203d40974001800200340da82a3001f007400740018006001c26a8423001a005407184051a162d6c000804d0e7201b467d8149075633f200ac011003e001c21b8423080a00540108d7508d2006426d40218132003200fc011000e10dc2118405010e027400a8ff7003301140a04015801a001c26a8058801b000c003842301c6135401081b5001a01343998523087a0bbc33080150332239c00c809d003d0066001800709aa003421e87390e660bbc02685230cc2108c2528015003206f40d383670c2e038c08580d7004e012432a8506804f004400b884d10aa3f9c8268143004b16844d040198006038c6b082d51ac9005600384d5009a10143568025034d00360088007094a13542118437004206d430b8015021a388c60c8469013a38dc09f85e7001900560018011000e129426a8423086e008430b80e3080a148c21e801518be3fdc0068141010e011200ac011002e000c00384d5087a148c2528423086e006401081b500fe185c0718591013a00340518bcd03322ebc0de8655020e059c03b8f2500923b547b1885726da057c3f78ea9116a0ec2006c0110006005c071800d08d2012442688551fce41342d089a1079e4de400a400d9aea)) (q (ReplayFast.packedGroup 2 0x94831904b01a200fc002400b800200940d98047005620fc40f87ff103a200c018803b008a438401e8011010e1a0c0ab8019005a418a004c001004a26c40ab8036800326c4000804d003600740fb4001800206b400a801b0012002c74882df25820b447c68db900ce3d2a005c11f007e0122004c0090002) (q (ReplayFast.packedGroup 1 0xc0458809033a1ee402081f6800b00ac000883f10421ff429f8025005206cc003800b001e001400f8039006a03140be801705220cbc02140058002) (ReplayFast.packedGroup 0 0x9b100020014004800d0366001c00780210076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30539 : (runProg 6 (evenMask 217) (s30539,get4 s30539 0) p30539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h64 h70 h76 h78 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1070 87),Z5450,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1789 43),(R Z6765 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z7345 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z260 8),Z4206,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u8 Z1213 8),(R Z5696 u126 126),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1993 u70 70),(R Z6868 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2786 u126 126),Z7463,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u76 Z603 76),Z4571,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1400,Z5801,Z1400,Z1400⟩,⟨Z2177,(R Z6976 u70 70),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z7651 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z930 u90 90),Z5268,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1600 87),Z6302,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),(R Z7169 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3262,Z7834,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1103 30),Z5469,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1858,Z6783,Z1858,Z1858⟩,⟨(R Z2652 u60 60),(R Z7379 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4308 u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1242,(R Z5723 u126 126),Z1242,Z1242⟩,⟨Z2047,(R Z6889 u70 70),Z2047,Z2047⟩,⟨Z2827,Z7502,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z657 109),Z4632,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 Z1446 124),Z5842,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2223 43),(R Z7013 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),Z7682,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z981 87),(R Z5305 u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1616 87),Z6456,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7233,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3813,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1134,Z5495,Z1134,Z1134⟩,⟨(R Z1885 u108 108),Z6806,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2688 49),Z7401,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1310 26),Z5749,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2063,(R (R Z6927 u16 16) u70 70),Z2063,Z2063⟩,⟨Z2853,Z7558,Z2853,Z2853⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨(R u45 Z2299 45),(R Z7056 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7744,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z1003,Z5358,Z1003,Z1003⟩,⟨(R Z1673 u94 94),Z6630,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2513 113),(R Z7293 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3868,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1185 87),Z5663,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1955,Z6829,Z1955,Z1955⟩,⟨Z2754,Z7426,Z2754,Z2754⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4524,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u30 (R u26 Z1326 26) 30),Z5769,(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨Z2092,(R (R Z6958 u64 64) u70 70),Z2092,Z2092⟩,⟨Z2880,Z7612,Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5216,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u30 Z1534 30),(R (R Z6100 u64 64) u70 70),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2323 109),Z7108,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7811 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1030,Z5389,Z1030,Z1030⟩,⟨Z1756,(R Z6727 u70 70),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7317 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z5456,Z1077,Z1077⟩,⟨(R u107 Z1819 107),(R Z6769 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7356 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4220,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1219,(R Z5703 u126 126),Z1219,Z1219⟩,⟨Z2017,Z6872,Z2017,Z2017⟩,⟨Z2804,Z7468,Z2804,Z2804⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4585,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1409,(R Z5812 u126 126),Z1409,Z1409⟩,⟨Z2201,(R Z6980 u70 70),Z2201,Z2201⟩,⟨Z2946,Z7667,Z2946,Z2946⟩⟩,⟨⟨(R Z934 u90 90),Z5272,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1604,Z6332,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7177 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3297 124),(R Z7839 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5480,Z1107,Z1107⟩,⟨Z1863,Z6789,Z1863,Z1863⟩,⟨Z2664,(R Z7385 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z365 8),Z4328,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1261 26),(R Z5730 u126 126),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2051,(R Z6898 u70 70),Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R Z7511 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z664 109),Z4648,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u76 Z1456 76),(R Z5848 u126 126),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 Z2233 107),(R (R Z7021 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),Z7689,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z991,Z5315,Z991,Z991⟩,⟨Z1625,Z6474,Z1625,Z1625⟩,⟨(R Z2484 u108 108),Z7246,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5501 u126 126),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1890,Z6813,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7407,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4476,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u30 (R u26 Z1314 26) 30),Z5755,(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u8 Z2067 8),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2864 u64 64),Z7571,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z756,(R Z4732 u126 126),Z756,Z756⟩,⟨(R Z1515 u94 94),Z6006,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7061 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3115 45),Z7757,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1007,(R Z5371 u126 126),Z1007,Z1007⟩,⟨(R Z1677 u94 94),(R Z6672 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2518 113),(R Z7297 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3878,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1189 87),Z5667,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1962,Z6841,Z1962,Z1962⟩,⟨Z2760,(R Z7433 u64 64),Z2760,Z2760⟩⟩,⟨⟨(R u107 Z551 107),(R Z4546 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1363,Z5774,Z1363,Z1363⟩,⟨(R Z2099 u72 72),(R Z6963 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2884,Z7619,Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5221,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,(R Z6166 u64 64),Z1573,Z1573⟩,⟨(R u109 Z2327 109),(R Z7127 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),(R Z7817 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1035,(R Z5395 u126 126),Z1035,Z1035⟩,⟨Z1771,Z6734,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R Z7326 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5460,Z1095,Z1095⟩,⟨Z1833,(R Z6774 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z7360 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4240,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1228 87),Z5710,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2022,(R Z6877 u64 64),Z2022,Z2022⟩,⟨Z2816,(R Z7478 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨Z1413,Z5819,Z1413,Z1413⟩,⟨(R u43 Z2210 43),(R (R Z6991 u64 64) u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7673,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z959 u23 23),(R Z5283 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1608,Z6364,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7192,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3314 u126 126),(R Z7845 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z5484,Z1111,Z1111⟩,⟨Z1869,Z6794,Z1869,Z1869⟩,⟨(R u124 Z2669 124),(R Z7389 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4337,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1299,Z5737,Z1299,Z1299⟩,⟨Z2055,(R (R Z6916 u64 64) u70 70),Z2055,Z2055⟩,⟨Z2840,(R Z7530 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4666 u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1466,Z5859,Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R Z7025 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3087 124),Z7710,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z995,Z5319,Z995,Z995⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6492 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z7255,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1177 87),Z5653,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1924 109),Z6819,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),Z7413,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4496,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u30 (R u26 Z1318 26) 30),Z5760,(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨Z2077,(R Z6936 u70 70),Z2077,Z2077⟩,⟨Z2868,Z7575,Z2868,Z2868⟩⟩,⟨⟨Z774,(R Z5206 u126 126),Z774,Z774⟩,⟨(R u30 (R u26 Z1520 26) 30),(R Z6028 u64 64),(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u109 Z2314 109),(R Z7065 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),Z7797,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1017,Z5375,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z7302 u16 16),Z2522,Z2522⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1194 87),(R Z5678 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1975,Z6845,Z1975,Z1975⟩,⟨Z2772,(R Z7443 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z558 107),Z4556,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1383,Z5779,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6967 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2889,(R Z7626 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5257,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,(R Z6246 u16 16),Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R Z7151 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3241,Z7821,Z3241,Z3241⟩⟩,⟨⟨Z1040,(R Z5417 u126 126),Z1040,Z1040⟩,⟨Z1775,Z6742,Z1775,Z1775⟩,⟨(R u113 Z2554 113),(R Z7336 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,Z5465,Z1099,Z1099⟩,⟨Z1849,(R (R Z6778 u16 16) u64 64),Z1849,Z1849⟩,⟨Z2647,(R Z7373 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z346 87),Z4254,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1234 87),(R Z5715 u126 126),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2032,(R (R Z6885 u16 16) u70 70),Z2032,Z2032⟩,⟨(R u87 Z2820 87),(R Z7485 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4616 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1424 26),Z5828,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2216 43),(R (R Z7000 u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7677 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u87 Z968 87),(R Z5290 u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1612 87),Z6406,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2456 u64 64),(R Z7201 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3320,(R Z7851 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1115 30),Z5490,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1876,Z6801,Z1876,Z1876⟩,⟨(R u124 Z2674 124),(R Z7395 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1305 u90 90),Z5743,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2059 8),(R (R Z6920 u16 16) u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2846,Z7546,Z2846,Z2846⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4688 u126 126),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u30 Z1475 30),(R Z5871 u126 126),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z7033 u64 64) u70 70),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 Z3096 124),(R Z7722 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z999,Z5323,Z999,Z999⟩,⟨Z1669,Z6546,Z1669,Z1669⟩,⟨(R u113 Z2509 113),(R Z7282 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1181 87),Z5658,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1939,Z6824,Z1939,Z1939⟩,⟨Z2748,Z7419,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z525 43),Z4512,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1322 26),Z5764,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2083,(R Z6942 u70 70),Z2083,Z2083⟩,⟨Z2876,Z7593,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z806 78),Z5212,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u30 (R u26 Z1526 26) 30),(R Z6052 u70 70),(R u30 (R u26 Z1526 26) 30),(R u30 (R u26 Z1526 26) 30)⟩,⟨(R u109 Z2319 109),Z7087,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3151 109),Z7804,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1026,Z5381,Z1026,Z1026⟩,⟨Z1742,(R Z6719 u70 70),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z7308 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3966 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1198 87),Z5688,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1986,Z6857,Z1986,Z1986⟩,⟨(R Z2781 u126 126),Z7450,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4565,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1389,Z5785,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6971 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7637,Z2893,Z2893⟩⟩,⟨⟨Z906,Z5262,Z906,Z906⟩,⟨Z1588,(R Z6276 u16 16),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z7159,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3255,(R Z7829 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z1064 u23 23),Z5446,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1780,Z6754,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z7340 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1071 87),(R Z5452 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1802 43),(R Z6766 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),(R Z7351 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4208,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1215 8),Z5698,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1994 u70 70),Z6869,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2787,Z7464,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z605 76),Z4572,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1401,(R Z5805 u126 126),Z1401,Z1401⟩,⟨Z2178,(R Z6977 u70 70),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7661,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z931 u90 90),Z5269,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1601,Z6304,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7171 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3263,Z7835,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1104 30),(R Z5471 u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1859,Z6785,Z1859,Z1859⟩,⟨(R u124 Z2659 124),(R (R Z7382 u16 16) u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z359 8),Z4312,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1253 u72 72),Z5724,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2048,(R Z6893 u70 70),Z2048,Z2048⟩,⟨(R u87 Z2828 87),Z7504,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4636,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u76 Z1447 76),Z5843,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u43 Z2224 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),(R Z7684 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z986,(R Z5308 u126 126),Z986,Z986⟩,⟨Z1617,Z6469,Z1617,Z1617⟩,⟨Z2481,(R Z7237 u64 64),Z2481,Z2481⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5497 u126 126),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1887 u108 108),Z6808,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2694 49),Z7403,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨(R u26 Z1311 26),(R Z5752 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2064 8),(R (R Z6928 u16 16) u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,(R Z7560 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z749 u16 16),(R Z4716 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1510,Z5984,Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R Z7057 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7748,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z1004,(R Z5361 u126 126),Z1004,Z1004⟩,⟨(R Z1674 u94 94),Z6632,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2515 113),(R Z7294 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3873,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1186 87),Z5664,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,⟨Z2756,Z7428,Z2756,Z2756⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4532,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u26 Z1327 26),Z5770,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2096,(R Z6959 u70 70),Z2096,Z2096⟩,⟨Z2881,Z7613,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z819 78),Z5217,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u30 (R u26 Z1537 26) 30),(R Z6105 u16 16),(R u30 (R u26 Z1537 26) 30),(R u30 (R u26 Z1537 26) 30)⟩,⟨(R u109 Z2324 109),Z7112,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),Z7813,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1031,Z5390,Z1031,Z1031⟩,⟨Z1768,(R (R Z6730 u64 64) u70 70),Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z7320 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1082 87),Z5457,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1827 107),(R Z6771 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z7357 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4224,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1220 8),(R Z5707 u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2018,(R Z6873 u64 64),Z2018,Z2018⟩,⟨(R Z2810 u23 23),Z7474,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4586,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1410,Z5813,Z1410,Z1410⟩,⟨(R Z2202 u108 108),(R (R Z6981 u64 64) u70 70),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u26 Z2965 26),Z7668,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z936,Z5273,Z936,Z936⟩,⟨Z1605,(R Z6346 u64 64),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7178 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3307 124),(R Z7841 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5481,Z1108,Z1108⟩,⟨Z1864,Z6790,Z1864,Z1864⟩,⟨(R u124 Z2665 124),(R Z7386 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z366 8),Z4330,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1292,Z5731,Z1292,Z1292⟩,⟨Z2052,(R (R Z6900 u64 64) u70 70),Z2052,Z2052⟩,⟨(R u87 Z2832 87),Z7525,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z698 78),Z4652,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u124 Z1457 124),(R Z5852 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2234 107),(R Z7022 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3082 124),Z7695,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z992,Z5316,Z992,Z992⟩,⟨(R u30 Z1626 30),Z6476,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2486 u108 108),(R Z7247 u64 64),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5502,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u45 Z1892 45),Z6814,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z7408,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4480,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1315 26),Z5756,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2068 8),(R Z6932 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2865 u64 64),Z7572,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z758,Z5193,Z758,Z758⟩,⟨(R Z1516 u94 94),Z6008,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),(R Z7062 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),(R Z7758 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1008,Z5372,Z1008,Z1008⟩,⟨Z1678,(R Z6688 u64 64),Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R Z7299 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3880,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1190 87),Z5668,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1964,Z6842,Z1964,Z1964⟩,⟨Z2763,Z7434,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z554 107),(R Z4548 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1365,Z5775,Z1365,Z1365⟩,⟨(R Z2100 u72 72),(R Z6964 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,Z7620,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5247,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,Z6182,Z1575,Z1575⟩,⟨(R u109 Z2328 109),Z7129,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z7818,Z3237,Z3237⟩⟩,⟨⟨Z1036,Z5398,Z1036,Z1036⟩,⟨Z1772,Z6736,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z5462 u126 126),Z1096,Z1096⟩,⟨Z1837,(R Z6775 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4246 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1229 87),Z5711,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2026,(R Z6880 u64 64),Z2026,Z2026⟩,⟨(R u87 Z2817 87),Z7479,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z631 45),Z4604,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1414 26),Z5823,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2212 43),(R Z6995 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7674,Z2999,Z2999⟩⟩,⟨⟨Z960,Z5284,Z960,Z960⟩,⟨(R u87 Z1609 87),Z6384,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7194,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R Z7847 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1112 30),(R Z5486 u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1870,Z6796,Z1870,Z1870⟩,⟨(R u124 Z2671 124),(R (R Z7391 u16 16) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4338,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1301 u90 90),Z5739,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2056 8),(R (R Z6917 u16 16) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,Z7540,Z2841,Z2841⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4668 u126 126),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u30 Z1467 30),(R Z5862 u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2238 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3089 124),(R Z7711 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z996,Z5320,Z996,Z996⟩,⟨Z1659,Z6504,Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R Z7256 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1178 87),Z5654,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1925 109),Z6821,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z7415,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4498,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u30 (R u26 Z1319 26) 30),Z5761,(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨Z2078,(R Z6938 u70 70),Z2078,Z2078⟩,⟨Z2869,Z7576,Z2869,Z2869⟩⟩,⟨⟨Z775,Z5207,Z775,Z775⟩,⟨(R u30 Z1521 30),(R Z6042 u70 70),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2315 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),Z7798,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1019,Z5376,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6715 u16 16) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7303 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1195 87),Z5679,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1980,Z6846,Z1980,Z1980⟩,⟨Z2773,Z7447,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z592 76),Z4558,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1385,(R Z5781 u126 126),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6968 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,(R Z7629 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5258,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z6248 u16 16),Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z7152,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3242,(R Z7822 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1041,Z5443,Z1041,Z1041⟩,⟨Z1776,(R Z6747 u64 64),Z1776,Z1776⟩,⟨(R u113 Z2555 113),(R Z7337 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1100 30),Z5466,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1850,Z6779,Z1850,Z1850⟩,⟨(R Z2649 u60 60),(R Z7374 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z348 u72 72),Z4256,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1236 87),Z5716,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2043,(R Z6886 u70 70),Z2043,Z2043⟩,⟨Z2821,(R Z7488 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4618,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5830 u126 126),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u43 Z2218 43),(R Z7010 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7678,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u87 Z969 87),Z5293,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1613 87),Z6410,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2457 u16 16),Z7215,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R Z5492 u126 126),Z1122,Z1122⟩,⟨Z1879,Z6802,Z1879,Z1879⟩,⟨Z2677,(R (R Z7396 u16 16) u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,(R Z5745 u126 126),Z1306,Z1306⟩,⟨Z2060,(R (R Z6922 u16 16) u70 70),Z2060,Z2060⟩,⟨Z2847,Z7552,Z2847,Z2847⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1503,Z5972,Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R (R Z7035 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7726 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z1000,(R Z5325 u126 126),Z1000,Z1000⟩,⟨Z1670,Z6552,Z1670,Z1670⟩,⟨(R u113 Z2510 113),(R Z7286 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1182 87),Z5659,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1943,Z6825,Z1943,Z1943⟩,⟨Z2749,Z7420,Z2749,Z2749⟩⟩,⟨⟨(R u43 Z530 43),Z4514,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1323 26),(R Z5766 u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2086,(R Z6943 u70 70),Z2086,Z2086⟩,⟨Z2877,Z7606,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z807 78),Z5213,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u30 Z1528 30),(R Z6054 u70 70),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3153 u126 126),Z7805,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1027,Z5382,Z1027,Z1027⟩,⟨Z1749,(R Z6721 u70 70),Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z7314 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4192,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),Z5689,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1990,Z6858,Z1990,Z1990⟩,⟨(R Z2782 u126 126),Z7451,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4568,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1390,(R Z5788 u126 126),Z1390,Z1390⟩,⟨Z2155,(R Z6972 u70 70),Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z7644,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z921,Z5263,Z921,Z921⟩,⟨Z1591,(R Z6288 u16 16),Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z7160,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3258,(R Z7831 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z1065 u23 23),Z5447,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1781,Z6758,Z1781,Z1781⟩,⟨Z2575,(R Z7341 u16 16),Z2575,Z2575⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1072 87),Z5453,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1815 107),(R Z6767 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4212,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u8 Z1217 8),(R Z5700 u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1995 u70 70),Z6870,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2795,Z7466,Z2795,Z2795⟩⟩,⟨⟨(R u76 Z608 76),Z4576,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1407,Z5806,Z1407,Z1407⟩,⟨Z2180,(R Z6978 u70 70),Z2180,Z2180⟩,⟨(R u113 Z2937 113),Z7662,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z932,Z5270,Z932,Z932⟩,⟨Z1602,Z6312,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7172 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3295 124),(R Z7836 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z1105,Z5472,Z1105,Z1105⟩,⟨Z1860,Z6787,Z1860,Z1860⟩,⟨(R u124 Z2662 124),(R Z7383 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4324,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1255 26),Z5726,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,(R Z6895 u70 70),Z2049,Z2049⟩,⟨(R u87 Z2829 87),Z7506,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4642 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 Z1448 124),(R Z5845 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2225 43),(R Z7016 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),(R Z7686 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z989,Z5309,Z989,Z989⟩,⟨(R u87 Z1618 87),Z6470,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2482 u108 108),Z7238,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u94 94),Z5498,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1888 u108 108),Z6811,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2708 113),Z7405,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨(R u30 (R u26 Z1312 26) 30),Z5753,(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u8 Z2065 8),(R (R Z6929 u16 16) u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2859,(R Z7563 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z750,Z4718,Z750,Z750⟩,⟨(R Z1513 u94 94),Z5990,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),(R Z7058 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R Z7753 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1005,Z5363,Z1005,Z1005⟩,⟨(R Z1675 u94 94),(R Z6650 u64 64),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2516 113),(R Z7295 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3874,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1187 87),Z5665,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1959,(R Z6838 u64 64),Z1959,Z1959⟩,⟨Z2757,Z7429,Z2757,Z2757⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4536,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1360,(R Z5772 u126 126),Z1360,Z1360⟩,⟨(R Z2097 u72 72),(R Z6960 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R Z7617 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5218,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 (R Z1543 u14 14) 30),(R Z6108 u16 16),(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,⟨(R u109 Z2325 109),Z7116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z7814 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1032,Z5392,Z1032,Z1032⟩,⟨Z1769,(R Z6732 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z7321 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1083 87),Z5458,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1828 107),(R Z6772 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z7358 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4228,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u8 Z1221 8),Z5708,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2020,Z6874,Z2020,Z2020⟩,⟨(R Z2813 u23 23),Z7475,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4587,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1411,(R Z5816 u126 126),Z1411,Z1411⟩,⟨(R Z2203 u108 108),(R Z6982 u70 70),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 Z2975 124),Z7669,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z957 u23 23),(R Z5275 u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1606 87),(R Z6348 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3308 124),(R Z7842 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1109 30),Z5482,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1866,(R Z6792 u64 64),Z1866,Z1866⟩,⟨Z2667,(R (R Z7387 u16 16) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z369 8),Z4332,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1293,Z5732,Z1293,Z1293⟩,⟨(R u8 Z2053 8),(R Z6904 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2833 87),Z7526,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z710 78),Z4654,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5855 u126 126),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u107 Z2235 107),(R Z7023 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3083 124),(R Z7696 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z993,Z5317,Z993,Z993⟩,⟨(R u30 Z1627 30),Z6486,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2490 49),Z7249,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1175 87),(R Z5504 u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1905 45),(R Z6817 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2718 113),(R Z7410 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4484,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1316 26),Z5757,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2069 8),(R Z6933 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2866 u64 64),Z7573,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z772,Z5197,Z772,Z772⟩,⟨(R Z1517 u94 94),Z6012,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7063 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3119 45),(R Z7765 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1009,Z5373,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6698 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z7300 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3517⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1191 87),(R Z5670 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1967,Z6843,Z1967,Z1967⟩,⟨Z2764,Z7436,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1366,(R Z5777 u126 126),Z1366,Z1366⟩,⟨(R Z2101 u72 72),(R Z6965 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2886,(R Z7622 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1576,(R Z6236 u16 16),Z1576,Z1576⟩,⟨Z2329,Z7146,Z2329,Z2329⟩,⟨Z3238,Z7819,Z3238,Z3238⟩⟩,⟨⟨Z1037,(R Z5401 u126 126),Z1037,Z1037⟩,⟨Z1773,Z6738,Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R Z7333 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1097 30),Z5463,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1838,(R Z6776 u16 16),Z1838,Z1838⟩,⟨Z2626,(R Z7371 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z344,(R Z4248 u126 126),Z344,Z344⟩,⟨(R u87 Z1231 87),Z5712,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2028,(R Z6882 u64 64),Z2028,Z2028⟩,⟨Z2818,Z7480,Z2818,Z2818⟩⟩,⟨⟨(R u45 Z633 45),Z4608,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1415 26),(R Z5826 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2213 43),(R Z6997 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7675,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z962 u23 23),Z5286,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1610,Z6402,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7196,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3318,(R Z7848 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1113 30),Z5487,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1873,Z6798,Z1873,Z1873⟩,⟨(R u124 Z2672 124),(R Z7392 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4340,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1302 u90 90),(R Z5741 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2057,(R (R Z6918 u16 16) u70 70),Z2057,Z2057⟩,⟨Z2843,Z7541,Z2843,Z2843⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4672,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R u30 Z1468 30),(R Z5864 u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2239 107),(R Z7027 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3091 124),Z7719,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z997,Z5321,Z997,Z997⟩,⟨Z1661,(R Z6532 u64 64),Z1661,Z1661⟩,⟨(R u113 Z2507 113),Z7266,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1179 87),Z5655,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1930 109),Z6822,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7417,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z503 78),Z4500,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u30 (R u26 Z1320 26) 30),Z5762,(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨Z2080,(R Z6940 u70 70),Z2080,Z2080⟩,⟨Z2872,(R Z7577 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z776,Z5210,Z776,Z776⟩,⟨(R u30 Z1523 30),(R Z6044 u70 70),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2316 109),Z7078,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3147 109),(R Z7802 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1021,Z5377,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6716 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7305 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1196 87),Z5683,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1981,(R Z6847 u64 64),Z1981,Z1981⟩,⟨Z2776,Z7448,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z593 76),Z4560,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1387,Z5782,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6969 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R Z7631 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z883,Z5259,Z883,Z883⟩,⟨Z1584,(R Z6256 u16 16),Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R Z7157 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3246,Z7823,Z3246,Z3246⟩⟩,⟨⟨Z1042,Z5444,Z1042,Z1042⟩,⟨Z1778,(R Z6748 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R Z7338 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5467,Z1101,Z1101⟩,⟨Z1853,Z6780,Z1853,Z1853⟩,⟨(R Z2650 u60 60),(R (R Z7376 u16 16) u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4268,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1238,Z5718,Z1238,Z1238⟩,⟨Z2044,(R Z6887 u70 70),Z2044,Z2044⟩,⟨(R u87 Z2822 87),Z7496,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4620,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1444,(R Z5837 u126 126),Z1444,Z1444⟩,⟨(R u43 Z2221 43),(R Z7011 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7679,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z979 87),Z5298,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1614,Z6442,Z1614,Z1614⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7226 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z5493,Z1125,Z1125⟩,⟨Z1882,Z6803,Z1882,Z1882⟩,⟨Z2681,Z7398,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),(R Z4362 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u26 Z1308 26) 30),Z5746,(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨Z2061,(R (R Z6924 u16 16) u70 70),Z2061,Z2061⟩,⟨Z2850,(R Z7556 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z746 u16 16),Z4696,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1506,Z5976,Z1506,Z1506⟩,⟨(R u43 Z2244 43),(R (R Z7036 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7732 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z1001,Z5326,Z1001,Z1001⟩,⟨Z1671,(R Z6568 u64 64),Z1671,Z1671⟩,⟨(R u113 Z2511 113),(R Z7289 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨(R u87 Z1183 87),(R Z5661 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1949,Z6827,Z1949,Z1949⟩,⟨Z2750,(R Z7422 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u43 Z531 43),Z4516,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u26 Z1324 26) 30),Z5767,(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨Z2087,(R (R Z6945 u64 64) u70 70),Z2087,Z2087⟩,⟨Z2878,Z7608,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z809 76),Z5214,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u30 (R u26 Z1530 26) 30),(R Z6056 u70 70),(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u109 Z2321 109),Z7101,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u30 Z3176 30),Z7806,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z1028,Z5385,Z1028,Z1028⟩,⟨Z1754,(R Z6723 u70 70),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z7315 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4194,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1200 87),(R Z5691 u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1991 u70 70),(R Z6862 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2784 u126 126),(R Z7452 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u76 Z599 76),Z4569,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1394,Z5795,Z1394,Z1394⟩,⟨Z2175,(R Z6974 u70 70),Z2175,Z2175⟩,⟨Z2916,Z7646,Z2916,Z2916⟩⟩,⟨⟨Z922,(R Z5266 u126 126),Z922,Z922⟩,⟨(R Z1594 u23 23),Z6296,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2357 109),(R Z7162 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,(R Z7832 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z1067,Z5448,Z1067,Z1067⟩,⟨Z1782,(R Z6763 u64 64),Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3684,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z5454,Z1076,Z1076⟩,⟨(R u107 Z1818 107),(R Z6768 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z7354 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u8 Z1218 8),Z5701,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,Z6871,Z1996,Z1996⟩,⟨Z2801,(R Z7467 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4584 u126 126),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1408,(R Z5809 u126 126),Z1408,Z1408⟩,⟨Z2200,(R Z6979 u70 70),Z2200,Z2200⟩,⟨Z2942,(R Z7666 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z933 u90 90),Z5271,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1603 87),Z6320,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3296 124),Z7837,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1106 30),(R Z5479 u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1862,Z6788,Z1862,Z1862⟩,⟨(R u124 Z2663 124),(R Z7384 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z363 8),Z4326,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1258 26),Z5727,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2050,(R Z6897 u70 70),Z2050,Z2050⟩,⟨Z2830,Z7507,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z663 109),(R Z4644 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5846,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u107 Z2232 107),(R Z7018 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7687 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z990,(R Z5312 u126 126),Z990,Z990⟩,⟨Z1621,Z6472,Z1621,Z1621⟩,⟨(R Z2483 u108 108),Z7240,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5499,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1889 u108 108),Z6812,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4474,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u30 (R u26 Z1313 26) 30),Z5754,(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z2066,(R (R Z6930 u16 16) u70 70),Z2066,Z2066⟩,⟨(R Z2861 u64 64),Z7567,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z755,Z4720,Z755,Z755⟩,⟨(R Z1514 u94 94),Z5992,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7060 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3108 45),Z7754,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1006,Z5366,Z1006,Z1006⟩,⟨Z1676,(R Z6652 u64 64),Z1676,Z1676⟩,⟨(R u113 Z2517 113),(R Z7296 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3875,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1188 87),Z5666,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1961,Z6840,Z1961,Z1961⟩,⟨Z2759,Z7430,Z2759,Z2759⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4540,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1362,Z5773,Z1362,Z1362⟩,⟨(R Z2098 u72 72),(R Z6961 u70 70),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2883,Z7618,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5220 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z6118,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z7117 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z7816 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1033,Z5393,Z1033,Z1033⟩,⟨Z1770,Z6733,Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z7324 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,Z5459,Z1093,Z1093⟩,⟨(R u107 Z1830 107),(R Z6773 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R Z7359 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z4236,Z341,Z341⟩,⟨(R Z1223 u23 23),Z5709,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2021,Z6875,Z2021,Z2021⟩,⟨Z2815,Z7477,Z2815,Z2815⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4588,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1412,Z5818,Z1412,Z1412⟩,⟨(R Z2204 u108 108),(R Z6990 u70 70),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2986 124),(R Z7672 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z958 u23 23),Z5276,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1607 87),Z6356,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7191,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3309 124),Z7843,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1110 30),Z5483,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1867,Z6793,Z1867,Z1867⟩,⟨(R u124 Z2668 124),(R Z7388 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z372 8),Z4336,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1296,(R Z5736 u126 126),Z1296,Z1296⟩,⟨Z2054,(R Z6905 u70 70),Z2054,Z2054⟩,⟨Z2834,Z7528,Z2834,Z2834⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4656,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5858 u126 126),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u107 Z2236 107),(R Z7024 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3085 124),Z7708,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z994,Z5318,Z994,Z994⟩,⟨(R u30 Z1636 30),(R Z6490 u64 64),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2495 49),Z7251,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1176 87),(R Z5508 u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1918 109),Z6818,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),Z7411,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4488,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u26 Z1317 26),(R Z5759 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2076,(R Z6934 u70 70),Z2076,Z2076⟩,⟨Z2867,Z7574,Z2867,Z2867⟩⟩,⟨⟨Z773,Z5198,Z773,Z773⟩,⟨Z1518,(R Z6026 u64 64),Z1518,Z1518⟩,⟨(R u109 Z2313 109),(R Z7064 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3121 45),(R Z7768 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1016,Z5374,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6708 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7301 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),Z5671,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1972,Z6844,Z1972,Z1972⟩,⟨Z2770,Z7442,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z557 107),Z4554,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1371,Z5778,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2888,Z7623,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5256 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R Z6244 u16 16),Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z7149,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,Z7820,Z3239,Z3239⟩⟩,⟨⟨Z1038,(R Z5410 u126 126),Z1038,Z1038⟩,⟨Z1774,Z6740,Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R Z7335 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,Z5464,Z1098,Z1098⟩,⟨Z1841,(R Z6777 u16 16),Z1841,Z1841⟩,⟨Z2628,(R Z7372 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z4252,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1232 87),Z5713,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2029,(R Z6883 u64 64),Z2029,Z2029⟩,⟨Z2819,(R Z7482 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z634 45),(R Z4614 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1418,Z5827,Z1418,Z1418⟩,⟨(R u43 Z2214 43),(R Z6999 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7676,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u87 Z967 87),Z5288,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1611,Z6404,Z1611,Z1611⟩,⟨Z2435,Z7200,Z2435,Z2435⟩,⟨Z3319,(R Z7850 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨Z1875,Z6800,Z1875,Z1875⟩,⟨Z2673,(R (R Z7394 u16 16) u64 64),Z2673,Z2673⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4348,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1304 u90 90),Z5742,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2058 8),(R (R Z6919 u16 16) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2844,(R Z7545 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4686 u126 126),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u30 Z1471 30),(R Z5868 u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2240 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3093 124),Z7720,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z998,Z5322,Z998,Z998⟩,⟨Z1668,Z6540,Z1668,Z1668⟩,⟨(R u113 Z2508 113),(R Z7271 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1180 87),Z5657,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1931 109),Z6823,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2746,Z7418,Z2746,Z2746⟩⟩,⟨⟨Z512,(R Z4508 u126 126),Z512,Z512⟩,⟨(R u26 Z1321 26),Z5763,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2081,(R Z6941 u70 70),Z2081,Z2081⟩,⟨Z2874,(R Z7587 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5211,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨(R u30 (R u26 Z1524 26) 30),(R Z6050 u70 70),(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u109 Z2317 109),(R Z7081 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3150 109),Z7803,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1024,(R Z5380 u126 126),Z1024,Z1024⟩,⟨Z1731,(R Z6717 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),(R Z5685 u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1983,Z6856,Z1983,Z1983⟩,⟨Z2779,Z7449,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z594 76),Z4564,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1388,(R Z5784 u126 126),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6970 u64 64) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R Z7632 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u26 Z894 26),Z5260,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1585,(R Z6272 u16 16),Z1585,Z1585⟩,⟨(R u45 Z2335 45),Z7158,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3252,(R Z7826 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z1063 u23 23),Z5445,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1779,Z6752,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z7339 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5468,Z1102,Z1102⟩,⟨Z1856,Z6781,Z1856,Z1856⟩,⟨Z2651,(R Z7377 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z356 8),Z4296,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1240,Z5721,Z1240,Z1240⟩,⟨Z2046,(R Z6888 u70 70),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R Z7500 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4630,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u76 Z1445 76),(R Z5841 u126 126),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2222 43),(R Z7012 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R Z7681 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z980 87),(R Z5301 u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1615 87),(R Z6446 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7232,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5494,Z1128,Z1128⟩,⟨(R Z1884 u108 108),(R Z6805 u64 64),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2682 49),Z7399,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4364 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1309 26),(R Z5748 u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2062 8),(R (R Z6926 u16 16) u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,Z7557,Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),(R Z4704 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z7054 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7742,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z1002,Z5353,Z1002,Z1002⟩,⟨(R Z1672 u94 94),Z6605,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2512 113),(R Z7292 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u87 Z1184 87),Z5662,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1950,(R Z6828 u64 64),Z1950,Z1950⟩,⟨Z2751,Z7424,Z2751,Z2751⟩⟩,⟨⟨(R u43 Z532 43),Z4520,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 (R u26 Z1325 26) 30),Z5768,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨Z2089,(R Z6953 u70 70),Z2089,Z2089⟩,⟨Z2879,(R Z7611 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5215,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u30 (R u26 Z1532 26) 30),(R (R Z6098 u64 64) u70 70),(R u30 (R u26 Z1532 26) 30),(R u30 (R u26 Z1532 26) 30)⟩,⟨(R u109 Z2322 109),(R Z7106 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z7807 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1029,(R Z5388 u126 126),Z1029,Z1029⟩,⟨Z1755,(R Z6725 u70 70),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7316 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u8 Z251 8),Z4196,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1201,Z5694,Z1201,Z1201⟩,⟨(R Z1992 u70 70),Z6863,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2785 u126 126),Z7462,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u76 Z602 76),Z4570,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1399,(R Z5800 u126 126),Z1399,Z1399⟩,⟨Z2176,(R Z6975 u70 70),Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7647,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z925,Z5267,Z925,Z925⟩,⟨Z1599,Z6298,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7166 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3261,Z7833,Z3261,Z3261⟩⟩,⟨⟨(R Z1068 u23 23),Z5449,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1784,(R Z6764 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7343 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30539 ok30539)
