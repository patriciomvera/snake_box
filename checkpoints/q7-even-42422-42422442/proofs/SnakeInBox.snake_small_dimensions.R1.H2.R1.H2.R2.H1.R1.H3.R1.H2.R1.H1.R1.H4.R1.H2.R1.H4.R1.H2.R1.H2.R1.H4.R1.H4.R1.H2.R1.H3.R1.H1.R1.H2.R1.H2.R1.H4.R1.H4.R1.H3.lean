import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s29940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 6863008545114027376684) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 6789203534629336137736) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749316948012) (lf 9002857882564526833714) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 110512261111941) (lf 4496818200) (lf 110512261111941) (lf 110512261111941)) (node (lf 4094107685) (lf 1080976068271767598) (lf 4094107685) (lf 4094107685)) (node (lf 132505178595529) (lf 1153012773467504652) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587536) (lf 8707908145663846449220) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 1080971125435793466) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 1144050653250650176) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 8707601874500905631764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9187586568371679461560)) (node (node (lf 7046766631) (lf 100059182383128) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 1071972721200316458) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1153051257985663012) (lf 7986798631) (lf 7986798631)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 4228243471) (lf 927836086473326636) (lf 4228243471) (lf 4228243471)) (node (lf 130306155323589) (lf 7674692286165279014920) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 7674701319752812838968) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476787339) (lf 107213926809644) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 100062001102902) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 7674674273965792755724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131109)) (node (node (lf 1270046982567772170) (lf 131952334995520) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548349) (lf 950349690455752712) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 6936804515414115024916) (lf 843877) (lf 843877)) (lf 17249034485)) (node (node (lf 101716168319113) (lf 116553870213144) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503777927) (lf 950373883335802942) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 8707709970787567370278) (lf 66528037642281) (lf 66528037642281)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 368681) (lf 837769590141796398) (lf 368681) (lf 368681)) (node (lf 114912858267791) (lf 8781587002582412951560) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1153051259327840312) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3154239495) (lf 13086752814) (lf 3154239495) (lf 3154239495)) (node (lf 135802505322663) (lf 8855355991966666555450) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 1153029266142167052) (lf 1777875) (lf 1777875)) (lf 16712130803)) (node (node (lf 1400995) (lf 112163273048140) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 1044951121422778380) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925315) (lf 6936723459416915230756) (lf 1925315) (lf 1925315)) (lf 69827243663423)) (node (node (lf 129205167038635) (lf 918826688060964904) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 7674476113383164837896) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 7231970447087142141994) (lf 128108474212521) (lf 128108474212521)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 133603213598867) (lf 113254932676654) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465225) (lf 7674512144379207122956) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 8707908141265799938108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812127763) (lf 954863187500105782) (lf 1812127763) (lf 1812127763)) (node (lf 4362543145) (lf 1117004865827602496) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 7674674275065304383502) (lf 6510288969) (lf 6510288969)) (lf 13872496542763149099064)) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 950352990869733412) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7010591500505180471332) (lf 6778560549) (lf 6778560549)) (lf 1153061709118554302)) (node (node (lf 59927477723179) (lf 8855337967672552390696) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 6789140484234552836104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 8707908131370195288106) (lf 7181262891) (lf 7181262891)) (lf 3162431)))) (node (node (node (node (lf 548875) (lf 3457359) (lf 548875) (lf 548875)) (node (lf 1062952877763674276) (lf 7600878308063751618604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 1153019370268934152) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1153035865762168882) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 900812293645844612) (lf 113262784528408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852204069) (lf 1080980466318344238) (lf 7852204069) (lf 7852204069)) (node (lf 131955422773452) (lf 7010528436916257636364) (lf 131955422773452) (lf 131955422773452)) (node (lf 1990771) (lf 8781713142954398154832) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 109955995140131) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 954873078608461896) (lf 34638576115755) (lf 34638576115755)) (node (lf 16778936522) (lf 6936723450620822208532) (lf 16778936522) (lf 16778936522)) (lf 8523833459)) (node (node (lf 7046766629) (lf 112155286683672) (lf 7046766629) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 140751649783858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 8707628905994274553894) (lf 15638257863) (lf 15638257863)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 1116987273641459756) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697860) (lf 9002857859474782650376) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574767) (lf 9002893914660080746552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 94568939257900) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1116992771199860790) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 1153022669072302092) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16712114405)) (node (node (lf 12684796045) (lf 136347495456832) (lf 12684796045) (lf 12684796045)) (node (lf 1423172670715281452) (lf 950373879711924232) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876611) (lf 8707691946493453205524) (lf 876611) (lf 876611)) (lf 16846332093)) (node (node (lf 828755251310133384) (lf 139646432968728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 1062965524495695952) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 1153025969352065062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 532521) (lf 1116992771199516718) (lf 532521) (lf 532521)) (node (lf 131405532684431) (lf 1153051256106614792) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 9002866895261339729980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892706443) (lf 116561319460910) (lf 13892706443) (lf 13892706443)) (node (lf 9076626847213796245654) (lf 1144016568389992506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 8707908114877520871436) (lf 1728711) (lf 1728711)) (lf 17114783987)) (node (node (lf 95119098552453) (lf 113262784675918) (lf 95119098552453) (lf 95119098552453)) (node (lf 96114251527134608856891438) (lf 950340894765252622) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1597603) (lf 7674611236765148987428) (lf 1597603) (lf 1597603)) (lf 14093884494345342271550)) (node (node (lf 1053936882281627786) (lf 1116985074618056744) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013061) (lf 6567680476157833232392) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835670185) (lf 8781496949281563050026) (lf 136904835670185) (lf 136904835670185)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376418857106) (lf 136347495432238) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395977) (lf 6272631652368769122316) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 9003074060844199149628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1144021519950659638) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 1080977167783411776) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 7674692289463813898254) (lf 5973286937) (lf 5973286937)) (lf 136905775456441)) (node (node (lf 127005875298439) (lf 1144050657881211000) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1153022670682914852) (lf 15638241445) (lf 15638241445)) (lf 17249067249)) (node (node (lf 7315234853) (lf 9150503887250951602216) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 9002749773083725561864) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1153055656434892842) (lf 15906726059) (lf 15906726059)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 837764092986343468) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 7674674271766769500168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177957) (lf 7010609525898806263864) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 131954482479128) (lf 1006739467) (lf 1006739467)) (node (lf 7852236821) (lf 1117024657037197358) (lf 7852236821) (lf 7852236821)) (node (lf 1745107) (lf 9002776796880513089548) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 1153051262549065832) (lf 16846348531) (lf 16846348531))) (node (node (lf 31337759301641) (lf 112163272884288) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648939) (lf 8855365009061525962828) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 8707628896098669903892) (lf 794719) (lf 794719)) (lf 2056435)) (node (node (lf 7046897705) (lf 136347495284760) (lf 7046897705) (lf 7046897705)) (node (lf 6912811079) (lf 1098994319904112696) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 7674674288259443916838) (lf 16040911015) (lf 16040911015)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 4362461229) (lf 9371846803936382615596) (lf 4362461229) (lf 4362461229)) (node (lf 1062963875027648652) (lf 8560145008904202862600) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438094895) (lf 9002947957855609290808) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11610988683) (lf 107213927219244) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 927843783054721082) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 8707709956493916209164) (lf 729159) (lf 729159)) (lf 1117027414004498644)) (node (node (lf 1564815) (lf 918844288233209928) (lf 1564815) (lf 1564815)) (node (lf 1548461) (lf 950349690724188172) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 7674692292762348781588) (lf 1990885) (lf 1990885)) (lf 17248919741)) (node (node (lf 1044936279962452104) (lf 116554675683352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 1099008065611399276) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 8707664936990316838954) (lf 132506789404873) (lf 132506789404873)) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11216124835161132335144) (lf 918836583665713198) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1071971074416623758) (lf 6936615359831718608908) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144046262788341966) (lf 8707746011679214305340) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 122893) (lf 131954482479150) (lf 122893) (lf 122893)) (node (lf 4362543159) (lf 109957605818432) (lf 4362543159) (lf 4362543159)) (node (lf 1630359) (lf 1153052355886694412) (lf 1630359) (lf 1630359)) (lf 16577781943)) (node (node (lf 1026915284316102818) (lf 1080980469741125716) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325175) (lf 1098994317085540366) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1153014974101405732) (lf 7852597349) (lf 7852597349)) (lf 141304358985919)) (node (node (lf 3020251173) (lf 918826688061112360) (lf 3020251173) (lf 3020251173)) (node (lf 119310502109321) (lf 7674485120582419595272) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150634525732254580904) (lf 1153025969620500522) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 13086605347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825623061) (lf 954873077803057198) (lf 3825623061) (lf 3825623061)) (node (lf 6510223437) (lf 8707601870102859120652) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 7674728344649111994430) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704425491) (lf 900822190994817082) (lf 5704425491) (lf 5704425491)) (node (lf 66524279021593) (lf 1080980466318344256) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 1153025967741452302) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 8486322021408760414342) (lf 1116985074618007576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 950357389318963242) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 8707709969688055742500) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 33538124849165) (lf 837764092583591980) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 8560036922513145774088) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 7674674294856513683506) (lf 16846250155) (lf 16846250155)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 7449468971) (lf 9150422824656682041388) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 9002839845076273135624) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 8707709980683172020280) (lf 16175177901) (lf 16175177901))) (node (node (lf 2885804043) (lf 139651063988248) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 9150422830154240180278) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9002812825677532119052) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 10330573028832560988180) (lf 6442975267) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 855787295844221098) (lf 1117005965339394126) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600517712) (lf 6936777493816350752788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816747)) (node (node (lf 128104447402149) (lf 102258876825624) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 1098994320172548156) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1153022670817132582) (lf 1908841) (lf 1908841)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 385065) (lf 8855364991469339918380) (lf 385065) (lf 385065)) (node (lf 100949364644900102929465358) (lf 8781532959386884407304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332299202606) (lf 9003056044246666379320) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918828891447050372) (lf 100066497314862) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841255) (lf 1116994970222854202) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 8707718963693170966540) (lf 974919) (lf 974919)) (lf 8523800691)) (node (node (lf 352291) (lf 1080973874818842696) (lf 352291) (lf 352291)) (node (lf 69823350956091) (lf 950362884863918092) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 1153035863748902932) (lf 1990887) (lf 1990887)) (lf 140754267504828)) (node (node (lf 90068884532267570048622626) (lf 774711497971826728) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877768) (lf 6272523563778688778248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 7674674290458467172394) (lf 128108608430249) (lf 128108608430249)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (node (lf 92487031319406406267060242) (lf 1116994970222805038) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412365) (lf 6051198665889813790732) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 8707800054874742849596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 663565) (lf 878304194132918326) (lf 663565) (lf 663565)) (node (lf 35737953558553) (lf 927853678659469376) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 8781397854696597929998) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164312)) (node (node (lf 1368103) (lf 131954482479200) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 950360686377500692) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 8707664933691781955620) (lf 7315693637) (lf 7315693637)) (lf 140204578889919)) (node (node (lf 33538124898341) (lf 1080956277062369320) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 7674512142180183867400) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1153029268155433002) (lf 7449976939) (lf 7449976939)) (lf 3195197))) (node (node (node (lf 4899151881) (lf 102265520603160) (lf 4899151881) (lf 4899151881)) (node (lf 7852236851) (lf 1144024264971190318) (lf 7852236851) (lf 7852236851)) (node (lf 7583965257) (lf 6789149493632830849036) (lf 7583965257) (lf 7583965257)) (node (lf 141303419347153) (lf 1153035866567475262) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5704425477) (lf 954865386523361338) (lf 5704425477) (lf 5704425477)) (node (lf 136351858475176) (lf 136347495694400) (lf 136351858475176) (lf 136351858475176)) (node (lf 761883) (lf 6272631656766815633428) (lf 761883) (lf 761883)) (lf 141303956054201)) (node (node (lf 22542605918217) (lf 94562295316504) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 950367284923760682) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 9002866882067200196644) (lf 1892455) (lf 1892455)) (lf 3260675)) (node (node (lf 103915460059301) (lf 94564442816556) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 7674611221371986198536) (lf 13893197963) (lf 13893197963)) (node (lf 62129722466349) (lf 9002839868166017318962) (lf 62129722466349) (lf 62129722466349)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 819749694476828716) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 6936777487219280986120) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 1153024870645727282) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92368171745412) (lf 13086752792) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094107669) (lf 1144026463994478638) (lf 4094107669) (lf 4094107669)) (node (lf 132505178579145) (lf 6567806579146423091212) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837136) (lf 8707908152260916215888) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3691192343) (lf 1116999922454822970) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 918844281589432392) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715)) (lf 9445854497302006923448)) (node (node (lf 57727112241161) (lf 102258474074136) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 1098994318964588586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1153055656032239652) (lf 6912794663) (lf 6912794663)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 954857684640202796) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 8560136001704948105224) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 9002866893062316474424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 819749701120606252) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1080963973643763766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 8560117989505461846028) (lf 134704738771141) (lf 134704738771141)) (lf 8121131093)) (node (node (lf 1220749) (lf 131954482479168) (lf 1220749) (lf 1220749)) (node (lf 4362575931) (lf 950352988990685192) (lf 4362575931) (lf 4362575931)) (node (lf 876645) (lf 7231952420594004721684) (lf 876645) (lf 876645)) (lf 17249034477)) (node (node (lf 128105521160357) (lf 6442975256) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 140751649882174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 8781496947082539794470) (lf 66527500509225) (lf 66527500509225)) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 532525) (lf 100059853537326) (lf 532525) (lf 532525)) (node (lf 131405666967695) (lf 9002947931467330224136) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 1153055657374416952) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5301723143) (lf 109964249595950) (lf 5301723143) (lf 5301723143)) (node (lf 7010591510958326464662) (lf 927843784262795322) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 8560226075896518934540) (lf 1777863) (lf 1777863)) (lf 17114800375)) (node (node (lf 1466531) (lf 1117004870861127756) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 1062965519932293132) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925283) (lf 6567806592340562624548) (lf 1925283) (lf 1925283)) (lf 14093884496544902529118)) (node (node (lf 129204227498123) (lf 954855485616799784) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035271) (lf 8559919828922833928200) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 7674692304856976687146) (lf 136905372803273) (lf 136905372803273)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 116553870213166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192783) (lf 8707529812508821061644) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 8781695117560772362300) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422740499) (lf 107214598307894) (lf 3422740499) (lf 3422740499)) (node (lf 4362543129) (lf 1144026463994478656) (lf 4362543129) (lf 4362543129)) (node (lf 8120967257) (lf 8560117990604973473806) (lf 8120967257) (lf 8120967257)) (lf 141303956300021)) (node (node (lf 100616656707719) (lf 1144046257687216240) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 950357388916310052) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 8560118002699601379364) (lf 15906709733) (lf 15906709733)) (lf 1153061708850118846)) (node (node (lf 59926403964941) (lf 7822338313941447966760) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 6936714436824497684488) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 1153049059365027882) (lf 16040960235) (lf 16040960235)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 8855256905078282829868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 6936804508817045258248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 9003074055346641010738) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109962438189190) (lf 116561319460888) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852204053) (lf 131948912312366) (lf 7852204053) (lf 7852204053)) (node (lf 131955422773448) (lf 7231889365801174908940) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852679219) (lf 1153052360450097232) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 109962102112320) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 1080973869248675912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 6567806583544469602324) (lf 6510321749) (lf 6510321749)) (lf 8523833451)) (node (node (lf 57728185999397) (lf 116553870065688) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 950362887816708152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1153014974235623462) (lf 15638257831) (lf 15638257831)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1144008871808335916) (lf 61026049810471) (lf 61026049810471)) (node (lf 936861435992506508) (lf 1153024867827154952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856700463) (lf 8560226100085774745656) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5167489035) (lf 107213926957100) (lf 5167489035) (lf 5167489035)) (node (lf 101717107957911) (lf 1144014369366736950) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 7231970430594467725324) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712114389)) (node (node (lf 12617678988) (lf 136352529055808) (lf 12617678988) (lf 12617678988)) (node (lf 12685107373) (lf 1098994316682887176) (lf 12685107373) (lf 12685107373)) (node (lf 106994141370981130044981282) (lf 8781478922788425629716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 16846266557)) (node (node (lf 1044936279962468516) (lf 1117002666804314136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 1071972723750453328) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 8781587019075087368230) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 7583834153) (lf 1144014369366392878) (lf 7583834153) (lf 7583834153)) (node (lf 1071971074416656582) (lf 1153055654153191432) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1144046262788374758) (lf 1153025970828460092) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13892706439) (lf 10939531310) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 918844280247222336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 1153049057351761932) (lf 2023635) (lf 2023635)) (lf 16577880247)) (node (node (lf 125905692598437) (lf 1117005970372755534) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 950352989393338382) (lf 12819325111) (lf 12819325111)) (node (lf 8929278100447367282850) (lf 8560054952304818077732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 115457101795695841518534718)) (node (node (lf 8633913990596238000266) (lf 1144006672784932904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 6789041405042750504968) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 9002857878166480322602) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326257))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 139646432968750) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 6567779557548658819084) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 1153051259596275772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 945853788350218387) (lf 102258876825635) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639513) (lf 1117005965339246656) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 8560136005003482988558) (lf 8120901657) (lf 8120901657)) (lf 141303956283625)) (node (node (lf 819747502366670982) (lf 92362064068632) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 1098994318561935396) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7010609514903689986084) (lf 16443613413) (lf 16443613413)) (lf 141304358969585)) (node (node (lf 4094009357) (lf 8855392010868080934952) (lf 4094009357) (lf 4094009357)) (node (lf 5302231115) (lf 6789149491433807593480) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 6936804531906789441586) (lf 16846282987) (lf 16846282987)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 7379535393577343860780) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114897932) (lf 8560117987306438590472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 7231970454783723536440) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812045835) (lf 136350381572120) (lf 1812045835) (lf 1812045835)) (node (lf 7852040213) (lf 1144046255204073518) (lf 7852040213) (lf 7852040213)) (node (lf 1728707) (lf 1153014972490792972) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1153052362060709992) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 113262784528448) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 1080976068271931468) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 9002776801278559600660) (lf 778319) (lf 778319)) (lf 2056427)) (node (node (lf 7046766601) (lf 139646432821272) (lf 7046766601) (lf 7046766601)) (node (lf 6912860231) (lf 950367286131720252) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 8560118003799113007142) (lf 16577781927) (lf 16577781927)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 385069) (lf 8855355984270085161004) (lf 385069) (lf 385069)) (node (lf 1695823) (lf 1153025967338799112) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 1153035866164822072) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13758472331) (lf 1116987276527599660) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 954865381221597242) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 8781496932788888633356) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 12751913102) (lf 927851487487967304) (lf 12751913102) (lf 12751913102)) (node (lf 1564735) (lf 950350790235832332) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 8707709960891962720276) (lf 1876163) (lf 1876163)) (lf 16443613373)) (node (node (lf 1400875) (lf 1117009263874179096) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 5239505895649074839560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 9002812842170206535722) (lf 132506789404841) (lf 132506789404841)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 954865381221548078) (lf 3959873587) (lf 3959873587)) (node (lf 1071970524325265550) (lf 7010402336126691033100) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1144045712696983758) (lf 8781532987974186729532) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 122889) (lf 136352529055790) (lf 122889) (lf 122889)) (node (lf 3825655849) (lf 1080973869248479296) (lf 3825655849) (lf 3825655849)) (node (lf 2023575) (lf 1153055654421626892) (lf 2023575) (lf 2023575)) (lf 9372063017957968363702)) (node (node (lf 8412490009117514285188) (lf 1080980471888609364) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796044470) (lf 950349691261059092) (lf 139650796044470) (lf 139650796044470)) (node (lf 7047258181) (lf 6789203550022498926628) (lf 7047258181) (lf 7047258181)) (lf 141304358953199)) (node (node (lf 4094009387) (lf 927833887450071080) (lf 4094009387) (lf 4094009387)) (node (lf 128106595131529) (lf 1152999579059339272) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 7674728333653995716650) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424567))) (node (node (node (lf 1122313) (lf 94568939094040) (lf 1122313) (lf 1122313)) (node (lf 7852204083) (lf 109957605818414) (lf 7852204083) (lf 7852204083)) (node (lf 7583965261) (lf 9002749775282748817420) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363537) (lf 8560172060188781084734) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677893637) (lf 900827140340645946) (lf 1677893637) (lf 1677893637)) (node (lf 136901614297257) (lf 1117009263874179136) (lf 136901614297257) (lf 136901614297257)) (node (lf 136354006204616) (lf 7674728318260832927758) (lf 136354006204616) (lf 136354006204616)) (lf 136905641238713)) (node (node (lf 1035927981061849222) (lf 94561087356952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 950360687853895722) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8781496945983028166692) (lf 16443547813) (lf 16443547813)) (lf 3219847)) (node (node (lf 59927477723173) (lf 94562295332908) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 6789167505832317108232) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 8560118010396182773810) (lf 15772246187) (lf 15772246187)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 9371783753541599313964) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 1153022668803866632) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 8781496956978144444472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 878304193193394216) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 9371783759039157452854) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 1153019370537369612) (lf 64327135043605) (lf 64327135043605)) (lf 66528306159701)) (node (node (lf 84628054252196339615170568) (lf 10939531328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004373065261234) (lf 9150666037728258162766) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585320401457348696) (lf 8707664924895688933396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114816699)) (node (node (lf 101716168335497) (lf 109955995140120) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 140750105501756) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 7231970444888118886438) (lf 66528037642343) (lf 66528037642343)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 532527) (lf 9371873825534146887724) (lf 532527) (lf 532527)) (node (lf 100949364644900102929432590) (lf 1153029265873731592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1153049060304551992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 102265520603182) (lf 1171471) (lf 1171471)) (node (lf 105015642841239) (lf 1144016568389730362) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 1153025967607234572) (lf 581655) (lf 581655)) (lf 7986896951)) (node (node (lf 417827) (lf 1117002671837872200) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 950363984375562252) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 9003074038853966594068) (lf 1892547) (lf 1892547)) (lf 137455329968316)) (node (node (lf 90068884478223274941366282) (lf 774711499179786280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 6789032397843495747592) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 8707691958588081111082) (lf 132506789388489) (lf 132506789388489)) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 102816619585683) (lf 1144016568389681198) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434573) (lf 6272559594774731063308) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211053) (lf 8781587031169715273788) (lf 7584211053) (lf 7584211053))) (node (node (lf 663561) (lf 100066497396790) (lf 663561) (lf 663561)) (node (lf 66524816023607) (lf 954875276826345536) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 6936741461720796839950) (lf 5973385289) (lf 5973385289)) (lf 13872496543863466033208)) (node (node (lf 88858040197222780681601030) (lf 136352529055840) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575929) (lf 950362885400789012) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 9002812838871671652388) (lf 7315693605) (lf 7315693605)) (lf 140204310388927)) (node (node (lf 24741897609229) (lf 1116985074618204200) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 1153002877594271752) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 8560226092389193351210) (lf 7315742763) (lf 7315742763)) (lf 3244349))) (node (node (node (lf 40134926082057) (lf 107214866432024) (lf 40134926082057) (lf 40134926082057)) (node (lf 3422855189) (lf 927853678659469358) (lf 3422855189) (lf 3422855189)) (node (lf 7584096337) (lf 6936723446222775697420) (lf 7584096337) (lf 7584096337)) (node (lf 141303419314385) (lf 8707800059272789360708) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408787) (lf 954870335869190202) (lf 14295408787) (lf 14295408787)) (node (lf 16644513960) (lf 139646433230912) (lf 16644513960) (lf 16644513960)) (node (lf 778315) (lf 6567779561946705330196) (lf 778315) (lf 778315)) (lf 9445854497302812360920)) (node (node (lf 57727112241189) (lf 1080958476085461016) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 950373881993625642) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 8781587017975575740452) (lf 7449944167) (lf 7449944167)) (lf 3293443)) (node (node (lf 95119232770189) (lf 1080958476085477420) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 8560054936911655288840) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144652) (lf 1153022671622438962) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375433))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 7379517379178834346028) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7674647250169005228040) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148748914294828) (lf 9002866889763781591090) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 109960357789828) (lf 109962102112280) (lf 109960357789828) (lf 109960357789828)) (node (lf 7852236857) (lf 113256140750894) (lf 7852236857) (lf 7852236857)) (node (lf 114912791199944) (lf 6789167508031340363788) (lf 114912791199944) (lf 114912791199944)) (node (lf 1153054011731804368) (lf 8781695128555888640080) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10256632912558071889926) (lf 1144016570873266234) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33539064487963) (lf 8855355999663247949896) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056403) (lf 1153011674492731412) (lf 2056403) (lf 2056403)) (lf 9445854496202495295672)) (node (node (lf 3825541157) (lf 4295344152) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 140751649718314) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 6567806593440074252326) (lf 16040927463) (lf 16040927463)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 7449468943) (lf 94564442964012) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323533) (lf 8707709954294892953608) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1153025970560024632) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 837764099630121004) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 1116992771199598646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 8707691942095406694412) (lf 134704738771093) (lf 134704738771093)) (lf 16712114419)) (node (node (lf 1548437) (lf 136347495432227) (lf 1548437) (lf 1548437)) (node (lf 4094124077) (lf 950360685572194312) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 7674674278363839266836) (lf 876647) (lf 876647)) (lf 17249034429)) (node (node (lf 128104447385737) (lf 131948912050200) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 950373883738456132) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 9002857875967457067046) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 7583834157) (lf 100062001020974) (lf 7583834157) (lf 7583834157)) (node (lf 113813078204559) (lf 1153035862943596552) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 8560145037491505184828) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5301985295) (lf 112163272884270) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 8855364999165921312826) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 8707800028486463782924) (lf 2023641) (lf 2023641)) (lf 16712130791)) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1098994316951322636) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 6789167521225479897124) (lf 1990851) (lf 1990851)) (lf 14093884496544902398014)) (node (node (lf 837764100167843978) (lf 92365419561000) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 8707493781512778776584) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 8560136020396645777450) (lf 136905372803241) (lf 136905372803241)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322978) (lf 6442975278) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510223439) (lf 9002677717688710758412) (lf 6510223439) (lf 6510223439)) (node (lf 7584194641) (lf 1153049060572987452) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 954876376337989696) (lf 8120705081) (lf 8120705081)) (node (lf 6510288921) (lf 8707691943194918322190) (lf 6510288921) (lf 6510288921)) (lf 141303956300009)) (node (node (lf 127005875314855) (lf 1144046259834699888) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 950362886474530852) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8707691955289546227748) (lf 16443580645) (lf 16443580645)) (lf 1148555360443678910)) (node (node (lf 4094009381) (lf 918826689403387944) (lf 4094009381) (lf 4094009381)) (node (lf 8560262142083443769480) (lf 7674584199774221926408) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 9003074050948594499626) (lf 16846266603) (lf 16846266603)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 9150404810258172526636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 7010591485112017682440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 1153051258925187122) (lf 15906726093) (lf 15906726093))) (node (node (lf 109962438189188) (lf 13087014936) (lf 109962438189188) (lf 109962438189188)) (node (lf 4093943829) (lf 136347495694382) (lf 4093943829) (lf 4093943829)) (node (lf 131955422757064) (lf 8560054939110678544396) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577896691) (lf 1153055658985029712) (lf 16577896691) (lf 16577896691))) (node (node (lf 1499287) (lf 109955995164736) (lf 1499287) (lf 1499287)) (node (lf 105016045559987) (lf 9372026963314640552008) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321741) (lf 6789167512429386874900) (lf 6510321741) (lf 6510321741)) (lf 8523833403)) (node (node (lf 57727112224777) (lf 6442827800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 936849883133509688) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 6936804525309719674918) (lf 16577847527) (lf 16577847527)) (lf 3293455))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810447) (lf 7527172396562072010796) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697804) (lf 7231979435594699227144) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438324303) (lf 8707800052675719594040) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167751181) (lf 900827139401121836) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669491) (lf 900822184887844922) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098997070630109332) (lf 7674692288364302270476) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 136905641205973)) (node (node (lf 1237135) (lf 139648916504640) (lf 1237135) (lf 1237135)) (node (lf 12685107373) (lf 140751649439752) (lf 12685107373) (lf 12685107373)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 17248985325)) (node (node (lf 1044928033423917192) (lf 1080976068271767576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 140751447679056) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205353373736) (lf 6789203553321033809962) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 925737) (lf 102258876825646) (lf 925737) (lf 925737)) (node (lf 936862535504150670) (lf 6567680478356856487948) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1080995317913796814) (lf 7674728343549600366652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113259295359110) (lf 13087014958) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653868811560468630) (lf 927851479636181056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 9003074034455920082956) (lf 1728663) (lf 1728663)) (lf 17114783975)) (node (node (lf 125905424130181) (lf 1144027568137027662) (lf 125905424130181) (lf 125905424130181)) (node (lf 140200551866551) (lf 950362884998135822) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 8707628904894762926116) (lf 1876069) (lf 1876069)) (lf 141304358985975)) (node (node (lf 1053944578863022218) (lf 819747495453573160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 6936615357632695353352) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 1153024870108856362) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 4094107699) (lf 918844280247222318) (lf 4094107699) (lf 4094107699)) (node (lf 5436448841) (lf 6936714439023520940044) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107217) (lf 1153052359107919932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 102265520652346) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 1144027563506122816) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 8707709957593427836942) (lf 14564368585) (lf 14564368585)) (lf 141303956283609)) (node (node (lf 1035927981128999074) (lf 819747494782369816) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 950352991003951142) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 7674692301558441803812) (lf 15906676933) (lf 15906676933)) (lf 17249018097)) (node (node (lf 7315365933) (lf 1080956277062631464) (lf 7315365933) (lf 7315365933)) (node (lf 7181279307) (lf 6936723444023752441864) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 7010591508201761865778) (lf 16040943819) (lf 16040943819)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 7527109346167288709164) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 8707691939896383438856) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 7674692312553558081592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 136352529055768) (lf 2885787659) (lf 2885787659)) (node (lf 11363716799950966112292) (lf 837769590544482358) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1990867) (lf 6789203536828359393292) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 1153052362329145452) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 116559171977280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 1117004865827766348) (lf 138001528610987) (lf 138001528610987)) (node (lf 1040479) (lf 1153014973027663892) (lf 1040479) (lf 1040479)) (lf 2056379)) (node (node (lf 101716168335525) (lf 100059853537304) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 950373883201585212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 8707691956389057855526) (lf 15503777959) (lf 15503777959)) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 7583686701) (lf 9150503889449974857772) (lf 7583686701) (lf 7583686701)) (node (lf 100949364644900102929465414) (lf 7674728314962298044424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 8707908139066776682552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988677) (lf 1116999921515298860) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 102261024358458) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 9002857861673805905932) (lf 729111) (lf 729111)) (lf 8523817079)) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 950352989259120652) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876131) (lf 9002857866071852417044) (lf 1876131) (lf 1876131)) (lf 140754267570412)) (node (node (lf 32438747504683) (lf 136347495694360) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 5460866824533992112136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 1153019372550635562) (lf 136904835915977) (lf 136904835915977)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 102261024309294) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 7674485122781442850828) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1153029269363392572) (lf 1974385) (lf 1974385))) (node (node (lf 663567) (lf 139651063988270) (lf 663567) (lf 663567)) (node (lf 3825655833) (lf 1117002666804314176) (lf 3825655833) (lf 3825655833)) (node (lf 1108004269683425430) (lf 6567707501054132387854) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2039929)) (node (node (lf 1026913085091496068) (lf 1117009268907638868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260921) (lf 950352989795991572) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258149) (lf 6936777502612443775012) (lf 7047258149) (lf 7047258149)) (lf 141304358953151)) (node (node (lf 3020251149) (lf 954855485616947240) (lf 3020251149) (lf 3020251149)) (node (lf 128107668971721) (lf 6789068426640514777096) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052578913616040) (lf 8560172049193664806954) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359035))) (node (node (node (lf 1677795335) (lf 13086605336) (lf 1677795335) (lf 1677795335)) (node (lf 4094058533) (lf 1080973869248479278) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192777) (lf 1153011673955860492) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 8560226103384309628990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46730922074117) (lf 918841538850160698) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416630952) (lf 1144030862041055296) (lf 12416630952) (lf 12416630952)) (node (lf 761931) (lf 8781587005880947834894) (lf 761931) (lf 761931)) (lf 141303956185305)) (node (node (lf 1384489) (lf 819749693805658136) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 950362886877184042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 9002857874867945439268) (lf 15369543845) (lf 15369543845)) (lf 3227907)) (node (node (lf 59926403915789) (lf 918828887084220460) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 6936741458422261956616) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 8707691962986127622194) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 3154436111) (lf 900814488306450476) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 7010609499510527197192) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 9002857885863061717048) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 92369916002344) (lf 11476770955) (lf 11476770955)) (node (lf 34638307680295) (lf 900819985864589366) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 6936804511016068513804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131123)) (node (node (lf 10330573028832560988168) (lf 6442999872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004373065261226) (lf 1117009263874277460) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1585320401457348688) (lf 9002812830075578630164) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16846315707)) (node (node (lf 128105521160359) (lf 112155286831128) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 140751649865788) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 7674692302657953431590) (lf 66528037642341) (lf 66528037642341)) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 7583834159) (lf 9372026947921477763116) (lf 7583834159) (lf 7583834159)) (node (lf 131405666967755) (lf 8560226073697495678984) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 8781713129760258621496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3154239499) (lf 107214866432046) (lf 3154239499) (lf 3154239499)) (node (lf 135802505322675) (lf 7600977394952135344186) (lf 135802505322675) (lf 135802505322675)) (node (lf 974871) (lf 7674728317161321299980) (lf 974871) (lf 974871)) (lf 8523800679)) (node (node (lf 1351843) (lf 1144024269602144328) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 950367282910494732) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 1153051256911921172) (lf 1892515) (lf 1892515)) (lf 140753864851644)) (node (node (lf 90068884532266470469812234) (lf 819747494782418984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455614661) (lf 6936606350433440595976) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388457) (lf 9002839863767970807850) (lf 132506789388457) (lf 132506789388457)) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 133603213631667) (lf 109955995140142) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 6567707499954620760076) (lf 5436465229) (lf 5436465229)) (node (lf 7584211049) (lf 9002947960054632546364) (lf 7584211049) (lf 7584211049))) (node (node (lf 1225023080049508360) (lf 107214598045750) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339772715033) (lf 112156629106752) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 1153019370671587342) (lf 8120901717) (lf 8120901717)) (lf 113643491687329514818043960)) (node (node (lf 88859811120685952419553314) (lf 139651063988320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 1062965520469164052) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1153019372147982372) (lf 7852564549) (lf 7852564549)) (lf 1153061709118619886)) (node (node (lf 59926403964965) (lf 1144006672785080360) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 6272631650169745866760) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 8781587021274110623786) (lf 8255299691) (lf 8255299691)) (lf 3277117))) (node (node (node (lf 79791760605869319544422404) (lf 4295254040) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852154917) (lf 954875276826345518) (lf 7852154917) (lf 7852154917)) (node (lf 114912858317001) (lf 8560036924712169029644) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464107210014928) (lf 8781587035567761784900) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408773) (lf 107214866743354) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1117024657037197376) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 6789140490831622602772) (lf 680011) (lf 680011)) (lf 9445854497302812360888)) (node (node (lf 3825541159) (lf 1116987273641295896) (lf 3825541159) (lf 3825541159)) (node (lf 125908377215173) (lf 1044951123436044330) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1153035864822644772) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 130303739125925) (lf 1116987273641312300) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 8707628889501600137224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144620) (lf 7010609522600271380530) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408201))))) (node (node (node (node (node (lf 548871) (lf 3359055) (lf 548871) (lf 548871)) (node (lf 846771849111306380) (lf 7527091331768779194412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 9002812823478508863496) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177963) (lf 1153025970157371442) (lf 16175177963) (lf 16175177963))) (node (node (lf 900812293645844612) (lf 112161125400600) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3825508373) (lf 116554675683374) (lf 3825508373) (lf 3825508373)) (node (lf 1080978823360118984) (lf 6936741460621285212172) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011597586640) (lf 1153049061915164752) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237139) (lf 1144021520219095098) (lf 1237139) (lf 1237139)) (node (lf 67624059232307) (lf 8855365006862502707272) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056395) (lf 6567788569145960087572) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 2751766537) (lf 109955994992664) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 950362887414054962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 6936741474914936373286) (lf 16577798375) (lf 16577798375)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 34637770743847) (lf 1080958476085624876) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886822541) (lf 8781496930589865377800) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 7674728341350577111096) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 909820592747806859) (lf 878304193461829676) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015777091763) (lf 1144014369366474806) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 9002839847275296391180) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 1548429) (lf 136350381572160) (lf 1548429) (lf 1548429)) (node (lf 4362575917) (lf 950362884595482632) (lf 4362575917) (lf 4362575917)) (node (lf 942187) (lf 8560117993903508357140) (lf 942187) (lf 942187)) (lf 16846332141)) (node (node (lf 128105521160329) (lf 136347495432216) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 1062965523690389572) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 1153024869840420902) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 925741) (lf 1080963973643681838) (lf 925741) (lf 925741)) (node (lf 131405532717199) (lf 8707908112678497615880) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 8707718990081450033212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9961593105863866925062) (lf 116559171977262) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925142) (lf 1116994970223116346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 1153035863212032012) (lf 1777815) (lf 1777815)) (lf 16712130743)) (node (node (lf 88255274378863047984037892) (lf 954876383787122766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 140751649472524) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 6936741473815424745508) (lf 1990819) (lf 1990819)) (lf 14093884496544365527102)) (node (node (lf 1053944578930204834) (lf 1080956277062221864) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147913) (lf 1152998479547695112) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 8707709972986590625834) (lf 132506789159081) (lf 132506789159081)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 1089971177395601554) (lf 131948912050222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965263) (lf 1153002877862707212) (lf 7583965263) (lf 7583965263)) (node (lf 7584161873) (lf 8781713131959281877052) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 1144014371850010678) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 113256140750912) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 7231970431693979353102) (lf 8120901705) (lf 8120901705)) (lf 141303956299961)) (node (node (lf 127004935774343) (lf 1144050655733727352) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 950373881590972452) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 9002839860469435924516) (lf 15638241477) (lf 15638241477)) (lf 17249067257)) (node (node (lf 3020201997) (lf 8855355982071061905448) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 8560027915313891016712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 1153051258388316202) (lf 15906726091) (lf 15906726091)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 9371765739143089799212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 7231952413996934955016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 1153055656971763762) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 131952334995480) (lf 1138699) (lf 1138699)) (node (lf 7852236837) (lf 139646433230894) (lf 7852236837) (lf 7852236837)) (node (lf 696403) (lf 8707628891700623392780) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 8781713156148537688168) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 109964249595968) (lf 12282159239) (lf 12282159239)) (node (lf 105016045559979) (lf 927853679867445324) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241820749) (lf 6936741465019331723284) (lf 6241820749) (lf 6241820749)) (lf 2089211)) (node (node (lf 3825541129) (lf 131948911902744) (lf 3825541129) (lf 3825541129)) (node (lf 5302198343) (lf 1062965522885083192) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 7231952430489609371686) (lf 16040911047) (lf 16040911047)) (lf 3375377))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 9150485875051465343020) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 7674701293364533772296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438291535) (lf 8781587028970692018232) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887797121270128132100) (lf 918828892922937388) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 918836583665762362) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 8560136003903971360780) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443547861)) (node (node (lf 1564823) (lf 139651063988288) (lf 1564823) (lf 1564823)) (node (lf 1548475) (lf 950340894631034892) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 1153022669609173012) (lf 1925349) (lf 1925349)) (lf 17248985277)) (node (node (lf 1044936279962468488) (lf 1117004865827602456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 140751650029648) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 8560090984400371990570) (lf 136905372803303) (lf 136905372803303)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 925761) (lf 900822184887795758) (lf 925761) (lf 925761)) (node (lf 1071971074416656526) (lf 6789041407241773760524) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1144046262788374734) (lf 8560172059089269456956) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1006739465) (lf 131952334995502) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 954873077803057216) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 1153051256375050252) (lf 2023623) (lf 2023623)) (lf 17114783927)) (node (node (lf 774711505958748292) (lf 116561319559252) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325179) (lf 950373880114577422) (lf 17114325179) (lf 17114325179)) (node (lf 7315726437) (lf 9002776810074652622884) (lf 7315726437) (lf 7315726437)) (lf 141304358985967)) (node (node (lf 1417261) (lf 900812289283194920) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7010402333927667777544) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 8707718980185845383210) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 3825623077) (lf 927851479636181038) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192781) (lf 7674584201973245181964) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1153055657642852412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46730922074131) (lf 107214866481210) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 116554675683392) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885013) (lf 1153024868229808142) (lf 16711885013) (lf 16711885013)) (lf 141303956283577)) (node (node (lf 1035920284480454790) (lf 92363272028184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336097181701) (lf 950362886608748582) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 8560136017098110894116) (lf 15906676901) (lf 15906676901)) (lf 141304291852528)) (node (node (lf 7315234829) (lf 819749693805674540) (lf 7315234829) (lf 7315234829)) (node (lf 5167996939) (lf 7674593206973476683784) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 7231952437086679138354) (lf 16040943787) (lf 16040943787)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 3154468879) (lf 8855274919476792344620) (lf 3154468879) (lf 3154468879)) (node (lf 130306155323595) (lf 8781478916191355863048) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177933) (lf 8560136028093227171896) (lf 16175177933) (lf 16175177933))) (node (node (lf 5033271307) (lf 139648916504600) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 837769592691966006) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 8707664920497642422284) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1153055660864077932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 116561319460928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 1080977167783559246) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 6789203541226405904404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816755)) (node (node (lf 92919941079177) (lf 1116992771199516696) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 1062965523153518652) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 9002839861568947552294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 4362461225) (lf 9371864818334892130348) (lf 4362461225) (lf 4362461225)) (node (lf 100948774286038799349235726) (lf 8707745983091911983112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332567638062) (lf 8781695115361749106744) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13758734477) (lf 1144021519279570988) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669479) (lf 1080966172667019322) (lf 135802102669479) (lf 135802102669479)) (node (lf 778263) (lf 1153024868095590412) (lf 778263) (lf 778263)) (lf 8121147447)) (node (node (lf 319523) (lf 109964249792584) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 950360685840629772) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925351) (lf 1153024868632461332) (lf 1925351) (lf 1925351)) (lf 140754267570364)) (node (node (lf 90067113590792198824411146) (lf 139646433230872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527523827993837576) (lf 6124949611188743929864) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915945) (lf 6936804527508742930474) (lf 136904835915945) (lf 136904835915945)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 7718002739) (lf 1080966172666970158) (lf 7718002739) (lf 7718002739)) (node (lf 44535523156041) (lf 1152999579327774732) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 8560226102284798001212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 106505) (lf 837769597188259894) (lf 106505) (lf 106505)) (node (lf 8120639543) (lf 1144024264971190336) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 6936714440123032567822) (lf 1777753) (lf 1777753)) (lf 66528306077753)) (node (node (lf 1026915284114751620) (lf 1144030866671910996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592317) (lf 950357387842568212) (lf 4362592317) (lf 4362592317)) (node (lf 7852630117) (lf 7010564478907416199204) (lf 7852630117) (lf 7852630117)) (lf 141304358887615)) (node (node (lf 7315234859) (lf 92365419708456) (lf 7315234859) (lf 7315234859)) (node (lf 119311039013001) (lf 6936642379230459625480) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 8707746001783609655338) (lf 1925227) (lf 1925227)) (lf 3178813))) (node (node (node (lf 2751668233) (lf 100066497314840) (lf 2751668233) (lf 2751668233)) (node (lf 4094058517) (lf 1117002666804314158) (lf 4094058517) (lf 4094058517)) (node (lf 6510223433) (lf 6272640659568023879692) (lf 6510223433) (lf 6510223433)) (node (lf 132507057856721) (lf 8707800055974254477374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704458261) (lf 927848738104918074) (lf 5704458261) (lf 5704458261)) (node (lf 16644513974) (lf 131948912312384) (lf 16644513974) (lf 16644513974)) (node (lf 1007709) (lf 1153035863346249742) (lf 1007709) (lf 1007709)) (lf 141303956185273)) (node (node (lf 2751782949) (lf 837764092583575576) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 950363986388828202) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 1153024869706203172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3252619)) (node (node (lf 59927477723149) (lf 954857684640055340) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772278987) (lf 7231889363602151653384) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 8781478939281100046386) (lf 1941613) (lf 1941613)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 918828887084367916) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 7231970428395444469768) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1153024871048380472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 107213658521640) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 954863182198341686) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 7231952416195958210572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306045013)) (node (node (lf 10330573028832560971784) (lf 13087014976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126003273486450858) (lf 1144050653250650208) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585320401457315920) (lf 1153019371074240532) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16846250171)) (node (node (lf 128104447402121) (lf 113254932676632) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 140750105600060) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 8560136018197622521894) (lf 66528037642313) (lf 66528037642313)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 925743) (lf 9372062976718496792620) (lf 925743) (lf 925743)) (node (lf 114912858300559) (lf 8707800026287440527368) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735783) (lf 9003074058645175894072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5301723147) (lf 10939269166) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 918836585008037946) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038938879508502) (lf 8707745985290935238668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800631)) (node (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 69823350956079) (lf 950373879980359692) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990891) (lf 1153055654958497812) (lf 1990891) (lf 1990891)) (lf 2089087)) (node (node (lf 102815948431499) (lf 92363272077352) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 7010393326728413020168) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 1153022671085568042) (lf 136904835899561) (lf 136904835899561)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 133602945163411) (lf 112155286831150) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 6789068428839538032652) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211025) (lf 1153035866433257532) (lf 7584211025) (lf 7584211025))) (node (node (lf 1204243) (lf 900819991971561526) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1080976068271767616) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 6936804512115580141582) (lf 5973385241) (lf 5973385241)) (lf 13872496543862660726840)) (node (node (lf 88859811084653856798556166) (lf 1117024659922944112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 1098994317488193556) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 6936804524210208047140) (lf 7852564517) (lf 7852564517)) (lf 1153061709118619838)) (node (node (lf 33538124898317) (lf 7527172394363048755240) (lf 33538124898317) (lf 33538124898317)) (node (lf 7969930299079227113608) (lf 6567779555349635563528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1153035865225297962) (lf 7449960491) (lf 7449960491)) (lf 3326269))) (node (node (node (lf 110512261111943) (lf 10939269144) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852154901) (lf 112156629106734) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595533) (lf 8707610877302113878028) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011731837160) (lf 1153035866970128452) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 116558232961156) (lf 1080966176089964602) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638710399027) (lf 1144046255204073536) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 6936714443421567451156) (lf 1007691) (lf 1007691)) (lf 9445854497302812229816)) (node (node (lf 2751782921) (lf 1144008871808172056) (lf 2751782921) (lf 2751782921)) (node (lf 117111478853765) (lf 1062965521945559082) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 9003074047650059616292) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 130303739125901) (lf 1144008871808188460) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1153014972222357512) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 8707709977384637136946) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p29940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f47b98bf91efa3dfc608819503463d8c5f785d5187a0a5c7ac857d1d361eec3de87bf0a7214fc344868f0e3a1dc43b98777188620bc3d988290aa2057c003852b0bbe176c6208c3f04060c747c08f858b4e1b5417b4f818caa192c3ab8c449eff3df47838bd9027a3dfc74d868f18860a147c04f7f9efe080c61082851ec93e0e2f285e70a113dfe7b98bf91ef63d643de87730f661eec3b887ef0f8a0a5c7be8f0717b23dfc7c0c32b18413dfe61f814b039e05d4142835b1886094432a86631d4a30f4622858503321bac5f78eb51dfa056c0ae83a50932129c00080070a420dd461a4f59839e3d627bdcf7b17f13df67b98bf9039e3c1c5ec80e7027a3c9c1318c43052e3d8c6088285184208041018bc1187e02542ed81bd0f761ef43b887730f8a1ecc7bc8f7b8baa085415c8c2e9ef33044073813d04d21a542a28263009605d47bc8199057230f4617866306b209427bcc29716522fbc0ad805300b200a47798bd09ec72fe40e781751ec53dce7838bd901ce04f40fc81fd1ee63c9c1348f778d2a1cea7b9c1fd187e07e4610814b039e039c0258175027a0c4c18b81bf038230bc1ab8f730a8a1a3c0148c4300a60a14608819503462fbc61e821b0afa198c0af8f7584a21ec442f87c49ee7308461783570e763dbe09e8e9b185e039c0258b291ede05a41b4850882d3152c01481690a9600a43688f71821e0b2a7b7c13d1d36039c0258b29032a0aac1568bef01fe086c25288c109aa152c1d080289e0f03b47838bf91ec207e40fd812a9ed3007c0df82689ec304f47b0852f0a6215cc621829118420c44134801f03953d8609e8157001e00447b082690a7e072a7b0c13d02ae011c076831102553d060238bc1001e04f40f581ef184230fc79dc3111e813c1e09e8f611e0e3c460ea81d7178230fc0238f3a9e0f3c4414b8f611ed2310c1458c11034630f40d981950baa2fbc0ba813d1ede14c42b78575029a3c1c1338c3f186a0ffc00f840901722f027b7cf69188615f41488c21027a055c008802b008e013c5e08c351e263db62048c3f0e6231127b4c13d0ae61a3c0ab801104cd3d860d981cf1ec230440ca81a30baa30f47b48c3f0bb6153c33181b91ed71eec3b888391d7d3da61018c211ecf0a447b2cc430e5a3112788c1b302ea3c440e78f6118223d8e0ca81a317de175461e857d02ba1ecc3b987bd1eb33d640dc8bc10bb6081461f4f6185060a2c7afcc2118863d763978c449e233d6c6088283051630847888c429eb706cc0ba813d032a068c5f785d5187a15f40ae87b30ee61ef47ac8bc1008e055c2b78c3f0bb6075c0dc4f59812a07540db4f1182ea04f42b9868f02ae004400a802b008e013c7938bc1186a0c3404a81d5185e08540db87bb0f7a1dc43b987b31e222fbc0ca8c1106b227ca788c15d0af215fc788854b188210242f18c3e9eaf1ecc7aac8610f793c967908c35027a0544792814e9ea717a40e44f518e6630fa7a7c13d001e055a7a6c13d02ad3d2e79e87849e930d940278575070d3d1e3ab876e9e8b0d94027857507113d0e18986509e8317a40e54f3f827a15a40a84f3d90be1eea79dc56f02ad3ce60918bc09e6f006407f4f35815e20fc799c8150f113cc627684ac9e5f06f4794cf290f753cb63c38f2b909e1fca794c7711e213c9e34782689e4b012c5ec8047178200ac0078361027a14bc2a6856f0ae630fc621840909360ddc3f987770f0e07245fc809503c602ba791c13d029d3c8609e804f0aea054a78fc83d1e3b213c3d448af915e09c413d8c1117ca05440ca89f49e3717cc05281ca9e330c446104f178ae61a3c134801102ad3c5605088af02ae14bc0e44f13812a3c443b887b10f7605740db829704a60bf41318c049e231e140574f0f8eee20a429549f597de22bc4fa8f0d8baa087410f8bd118823c2e0508f098bde0722783c54d0ade30fc2ed866303723c162ff87bb10be20e2781c26304ca004429881569e032f040688bd09dff04e402c822902bd3bf634786b09df70a9c17b4ef997ca30841468bd89def01542be815e93572b5417189aa9deb02942844ef381461422778c0a10bd20732777c85510ae1f9a2eacbef04262fe22e9c5d50a5a174a4c7c24f0476263a776c23f0466289a775c3cf077e1352774c5ef0c993b9e0a1831304d214fc0e34ee58be20722771ced70c911a4626a85090d22152c38c86d29dc30c7c76fc71f0e3a152a1f3c399073605ca1f0c3e709860f8276ec365094e15c41c54edb827a15d40ab4ed98eaa1dba76bc5ed0bd6142276ac3f70a1217ac2294ed3903216b6431880c8b5716b429085aa9da30fac2064ecf87f2114a3a6c4d50e9a14223acc4d50eb21422766c34b148912de25e84b70e893b2e1cb83f108fa1132764c39708a13b1e38d87609d8b1c5439d4ec387e210a2328c5ef0399193e32885370c9d3b060e485f10be6142275fc5db0bf93af600781c89d7715ec2ef86349d73041c0994eb7829617040d54eb58aca172a759c32306b93ac6307861d0a953abe12982a29d5b13ac16f86da9d57144426c850b0a353aa628684710a39265e4cb82e305aa2a924cbc9a705a2265a753c50d08e21032752cc410cb630fa751c51108f6139428f4ea18a1a1444238851789ca145a74fc09f0a11150e2a1852f1d3b012c0ab4e9b81ce099a74cc135028d) (ReplayFast.packedGroup 6 0x1df617e8301185e0a9c13282630d1e039c621829117b1149e3bb8c0504aa001c17e813d0a4e30fc1018c2105060a145ec8c430ee7039c7934527859e1ddc60286ef17f2073c12a800705fa04f42ed8527184208045e080950efa310c1458bd901ce098c7bd81bb0f761ef43b887730f8a1ecc7bc477d839e1ddc60285270ef91dde3778bf9039e09540038253060630841008203178230fc04a85db0eee30441398c4304aa1bbc0038bf906061df67ae8c208eef2fe40ba819503462fbc2ea8c3d0afa05747ab81ba8ddf05240e7817504aa001c0fe81f903f630fc6108bc10a4e301413b8f070fb209e41298bd91822310c0ca81a310522fbc61e857d02ba153c33187b90d131814294c77f1081149e12a8007064605d417e813d0a52039c5ec82910506310c608868f032a068c1328bef187a0a5c15385268a530954003832302ea0bf409e8f2704c6310c14b8285182206540d182a717de30f4293cc2f0afa198c10d87c904a10ace42f87b084ab04f409b813902762fbc5fc8c0504aa065460882b3029607e46108283050a0d6c5ec8c4301ce3c9c34781bf03820c4c18b8f6e856704dc5f78255032a304409d8c0502722fe409e8f6117b2012c07381570a6215cc1348c4306220a14610425582722fe409e8255037a15bc0fe815084ab04ec602813917f204f40e78f41029d06f60a682b304aa310a003c13d000e06f40e78151029e15bc0238c3f03de2f020dec007027a06f42b7815102aa080c0258c211ece2f620dec007089230d409e8c3f029a310c12c82b304aa2fe40de81550056011c5e0809508123cba0dec007029a310c159825517f2096461f8557089230d409e85310ad230f433181bd178208046108279052230145ec8ebf1d3620e47bd87710f763d620dec09508123c140de4449827a013c2ba8154856705346218c3f027a3c840a8814f186a14b4006804700962f042188bd9081209fc14589f5180a3044154817284b305346218c3f027a175c2ed8bf904aa3af40a74255987e04f40fc81fb18422f041428279052230446028bd90096055429885690aea3a6c61e8c3508620aa4153840917de0964617414d987e04f42b9815102aa004400a802b008e013c0258bc1186a10c45ec840904aa05342eb85d90bb631045fc81f918420a0c13b8c11180a1a3c79382670a960c4c1548585185e2fbc61e82598302086c4e04255987e19543318ea5187a31142c286eb0b99053661f855908120d842b985ff107a20fc3bb877d0fe61e241bb849901ee02bc04a8bf903f2308414182771822301477e86f30dde1a1c4d640078d1230140038c1104da09cc7af40079e1a1a246028175032a068c5f78c3d0afa3c440a68149105a07e40fe81fb184230fc13b82790a9e198c5ec8c4304aa096400383610a52057c61a87b11dba1dc41ff88390bfd0956293825502ba0ac63d88771107217f212cc1a3187a30fc331854f178230840ca8bef0afa05d45948f6302ba1ec43d987710ee61f147ad87cd104e094412c852b06ae034406f85d9185e2f4407f8c4105620acc2244f63852e3dca7adc82f1f0920b60a68f11034630f40ca8bef0afa3c343448c0502ea2fe47b18f5904aa1ef43b987b302be001c7ad8c3f0a9e20b27adc14d0d1230141018c2104f23d920a6cf110d1230147ad8047009e05340258bd904ee09fc6108f7f18853c4e78984091ea13dfe39988af986a2f0461f8431081222ba7adcf11034630f40ca8bef0afa3c343448c05027a055c2a6856f0aea15cc61f8c3518860d84345827904fe30845ec882d17f204a478a47c98f9205743dac7770f693c5609e81570aea30d42b78c3f178210c42048f151e0120b67ad85db0f8614ac3bf882c9e2304f40e78f7f1e222fe27bfc1cf034630f40ca8bef0afa3c343448c0502ea04f47be8f7f18823e040ab852f0a9a15bc2ba8573039630fc61a8c4303da17641b0868b184214ac1878827185e1dcc14e87b302b93e063448c05008e012c5e08bd903de07ac13f8c3f18421ccc6214f7f9efa073c09e8f089efb073c09e800f013a055c5e0856f03de30fa786c689180a04f47be81cf1dce30440ca8f0d17dd3b9e09e827104e62f647738c429efb1a24602813d0fb22fe42ea81950332304461e826d04e209cc6108bd91886012c2b981570402080c5e08c3f012a153c33185db037a1eec3b888390bfe20a61ff84091dba30d23ecc13d0fb230bc7838c11032a2fbc10f821d18822f442f780a1039a0c3c6108279188620a47b9cc450dde0bda783c13d04da09c41398c2117b2310c0fc8ee7809615cc0ab48298ae61f64617813d16520c3c1a68315184209b413b8c1117b206540d182f305620acc0258bef02ae087c10e81c118822f4422486b10a72194c22385088893129425384d507c20d9c03584490b1e0e8a3ecc13d0446086c1108c4117de2f442f78195014230440e4826d03f23082344c13d1e0e2f6402580e70d12150c0ab85310ad215bc74d8269187a30fc33188291ee61f647bd81c91dce0284617822117a13dce0eb81ed1e333c645fc47d982ea09443e287c70ee21dcc3dd87d91eb62fe4188832918413d6e2ed81b890533c1c5ec813d00961a240ab85311d360a5c2b98c4301ce09a44148c2106220c345fc8c2f1eb60d646084829850a0d5c60882a7185d1a267838bd902ea)) (q (ReplayFast.packedGroup 6 0x3d8607b84a09ebf1dac36186a50d521c3c3ae8f5d8c7618fc2a54f5b85aa0a8a406c4df091e20327acceab1eaf0d747a8c81f10421fa27a1c4f10b861c0a7a0c8171e77219c4324f398c2e1ce279ac5150d7e0cf43a24f2f8e8a3ca643288670fca0d72792c39707c93c6626f848f0a1603dc78c47fd90c61ff2790c48f09b23c662508ed31d55203625081190f33203443187989e2f1a94354854a9e2b207c410885a828f00ec0a34f1389da12aa788c37909553c3604e8f088b2b16542c984d49e0f17bc3254f058e363c0e367875e9df3216c410879e9dcf158c2e64edd894e1ac2414c5e9013a07fc0e547a990521ea2074c0e9182217560038be5050230840038be5050e175275ec5e9038d3a962c38693057a1d5437286d28ee7050c3b9422d8bbe08b404c81ba9887019c26a47dd90921f7261ec099045206ea61ac6c709e217243804bef814207225e8c36108120dda594c1430d1e099a457c1430d2a099a3fac8150fe91f8615987a48f77050c29882668f63107c284477d87320f922eac12517b1107620e850887171cac28443498cae1ec212ac6570ef906f61cd8028836f0d8424d837481d3001c5f280e902ee2fbc0ba82a9028606240de40e98692175417e82a90286001c5f280e9036e05ac0b9819d0b2230f462085550cba0e2c5fc83110626308461781e5044609521c5c143000e2f9409a81d10432177c0dc87bf109e1ea40a380371d362f620dbc2a90286006413340e985fa0aa40a185390d1e05cc621806917a203a45fc8311115d03a60038be50abe04d410b81d1013206dc3df884f0f5203a40a38c2105260e2a2eac3490552050c2ea85391d4a05ca2eac1430552099212ac0e906ae1e9c12a82508693050c5f78349043a175410f821b17a2310461780a11e850d260038be5026a0d2442f87a501d2308459487e10f76051a3f0c00717ca157c3f08c429653050c0038be5039e079c0e881e917822fe461f809d1e751f860038be50ab63d423ddc037071700cc5ec8129178103a60038be5026a0c840f2828f188603a461f855b028e3be40198f3881d3050c34780e9000e2f9409a8b290ad60e2c0a38ef90ac2155474d8c35187a0ab41b2804d094e3bac1c4438b8ad6001c5f2802b007600dc0198c3517b22f041b284a707150d265f783491db91ec62ec85fc86931f843dd87b10286001c5f28135052e3af4153815b0af21484292857f185e0004002805918822f44773814703761e9c5fc88610bde02843e381cd05fa0c44610835704a20d2432a873f0c953b9e0a1800717ca073c0f381e503a22f046108bf9013a0c440e24edd97de050c0038be51dba098c133868f18863c140038be505fa04d47738bf906220a3c6104ee78f761ec40dc81b70a4a00140af4edd8f76050c0038be501ce2f647738edd000e2f947818f0583ca074478c4f0385fa001c5f2813503723c12773c00717ca039c3dd87b117de04d4292815f000a3b9c17e8f031e0b2fe41888ef89e0704d40e881b69dcf001c5f280e717b2050c76ec2650d1e0a4c6214ebd800e2f9409a829705522fbc0bb815c9d4b006413140e9855603a41334e9d89da13524fac2a905e926b60268edc915f04fc0038be518423be413a828f180a310c154868f1d351bf637e84c50e0920ce427883290831efc3da8efe905b14fc3254829909e1f6a3ecc57b0f9b19742d347c98be214223dec84f10791e861b2838b884e0e2a3c4c13d1d391e1620d85088f0304743bfc7810f411df62ec857b0ef9055609e81548efb17f4295883910be20920aac56902a91dde2b78771827a05522a1c3650715149e09e80470402053a12cc06902dd095643087c6837b05b42c58c3c82af15cc0a6c13d02a1001e09e8255000e0bf40ab8527039e06f40aa801104b2310c0a68f2703fa080c6028bf90606308212cc157027a06f40aa804b17b2011c5e0802b0022149c0e78449186a095400382fd04fe0a446028c2104c607e41018f7b17f230fc12c809508123ca40dd41bd8a4e073c0ab8255000e04f42b78573037a310c5fc8543178208046108303050a30143be8c108a87149c0e781570ade06f45fc8569187a30fc33182590a9a112461a8035012a102479a85fe8a4f3c940abc255000e0bf409e852702ae30447738c0504ae310c145877684af04f478b41578a4e05d412a800705fa04f40ca81a317de30f42be82570ae6055c008802b008e013c0258f27178230d45ec8c0504ee30842a18bf90baa07547894543827a095400382fd0ae6055c0088f27180a012c5ec80471782013c00781cb0bd230fc0f788ae84af149c12a8007027a310c12b8c050ee230843be829117f2150c5ec4257834630f42a8819517de15f4293817504aa001c09e825704a609fc5ec804b02ae15bc2ba8c3f186a0d842a18bf90baa176c0ae852b0f66218441345438a86012c12a800705fa04f40e5809d1efa3c523b8c52704aa001c17e813d0dde1dc47b0877797b2012c07381570a6209a23b8c52704aa0a5c0d18c3d188615440ca8bef0afa05d409e8bf90baa05743d887710f0a20e43bb81570ade30fc0eb86631d7d1dde0158047009e2f0461a81d5012a3db405746ef827a3c0a293c255000e04f40e786ef17f21ddc6028527182206540d185d5187a1df4610820104062f0461f80950bb6153c3318f6b0375) (ReplayFast.packedGroup 6 0x7360a081cc838f05040e341cb8282072a0e4c14103912f960038be4980b03a46024269828609a2135c14304d5099e0a1826684c7050c131426582860992513c1431d3520a61a58fb490431c3c7e2481f8d923dea3f9c14110511c160a08f1a829f010c041407b80f61c140a744a989de12a2382c97913720b9c38247d186a23ed2382c979137201dc51287d10fe6306c04584f10b861c0c38286c71406040c2e986ab14451fce3b687d193720934513479b8fe604623c0c39909a901ee512807b029d145e2728511023a3e1428b45d389ca1e0475544a989221aac7e084a90df616bc07e85670a373fb47e4838680f7174c4bc89b90a36287403d82cf0fa216862728511022a16843cd47fd87e210b22e9c4ef144625e44dc82cf0ba51e063c088228fa303b407b8fde8f9f13c43b685c30df51e7627286990d56288c247850b1ec1146e27882cf12f2139428889b90ba6288c3558fc11ede03b450f850d0f9e146a2e9ceab01ee1f3a2e6c70f0ece1cda0a7c2fb029d168e7d286da876f00f4041414f944a053c26283b709e625e44dc8a1d1452168c17885d31fe61e742e68a2a8f3b22a4455870f0eba190c7ff8a210e6a117c334866d1c55174e4bc89b9143a01ec51485a305e2173451587690ba6022c60945cd8b460bc427285110d6a1b7c42a85a190ae206c23b851e876f28a451285a109da288c28589b912f20edc3ce8a2a8b4313b45118a25137225e451482f109ca3aac40f882110b60edc5158769144e16847fc43b7937225e417887fc829f25e451283b7029e26e451482f10b9a288c3e88a270b4212442728ea3103e206c410885710b61e6c7b647d18ed228ac17884e50a2212b407687d10a36147c2868455143e185c1bc842907e23b423e8c2f10f9f206c42b879b0dbb01dc08a45cd92f228941db814f1452173451489b9144e168428582f109ca14447fd851a8b9b1da451586b5144a26e44bc82f11f3905461c68fba829f26e451482f111523fdc511829502a2053c51385a11c7635a42e6858b02ee366214ac4910d5e3f1a0a7cff7144626e417884e511520a5451586b5095a03f407d8125029e387c3e78d690e2a1c4413a82691bf512b635a84910a223c4436e84ac8f9f144439b8f390dbb1a6450f8f9f0db50a5624882f109ca22a4455870f20061d743b086b30d9e0ccc5018103200a0c841978a111d5e094c3e88867024a1f3c4288797095a047434c8295031a1b72802c70f0e6e1ce43578ff4a0071c3c24888a911563ffc2569001824a1cda7ffc6af0d4e3d727fbcff713713ff635a86b71456280c3878f029ff7207c410885b1ff31a8c3704fd981ee3f627fbc50b05e21e7451587fd8d6a3e723cec70f01ee1a8c3fe8f0314050ede4dc89791452289450e85a30f3a0edc511479d943a28a44bc89b90f3a3aaa7fac6071f453fce51489b9143a168c2e98e3a9fab0e5c26a4ed188ca288242cc28b0526357a406c3c709a920061a5810d058d1ff616e810310191fce0818a028f7b1ef43f9479f871e3b441da87fd1005173e2b485ce8f3b207c40d882110ae216c3cd8fd4876f124403d84eb05e2216425e84b9023a1e743cf884d1042200442d83b70dc20dac34c84a89fab13ac178807b0b463f527f8c5110a35216624884eb05e2168c7f886df0976216442d884d104220043cf83b7022a0dac07684aa9fe313ac178807b0b46047477c86de9edb1b7c37084bd0d323db27e9c45f1fa53fbe0768f729fdb1c4c388854a8fff215c3ff4feb9f0a04527f3c6111fcd3fa63cd88570fce0d727eacfd502393f9e303854a9f5b14543868fac9fcb1b7c428886590ce145443287449fc70cdc4ff4fe18e1a14541a186bf0e893f7e7e08a229fbb1adc36f4f0386a23c0a24fc48f093d3f6e2548f6f06fa188a7ecc6a310193f5e28184d49fab12f436f4fd3871e0ee27e8c4ef1f813f3e36186fe9ea71d9c782477b801620543bd4f0982823c223f6c5630a951e4e3f68792900f219c403411f82823d4a08ac11f096a04527e6c1191f021f9a7e0c4911f813dbe2488f6e9f9712447884fc98c2e1cd22d7c6c50b5e1bea7e3c37d09513f163b38fc38d861d7a785c6cf1e163de27e0c6ab09593efe30886071efd3ef63b68f389f7701cc1f24fb989023b227dbc6170e753c2e38d834d1e163ed2162c4eb05893eae7d586da9e5f14547974fb5821a04ca7d9c3f10a113ec605d80a901b93ebe1f485089f3b138c7ce42c582323be436d42c38586134c1624f919f221b62782c34d1e093eb635a83391e5d3eae2d688529e6312447984fa9807a02e27d3c8670fa13e9679d8850901f219c40784be9f471b24366854a9f430cbc18d4f9f90aa143442b881b0a351fae3f687ea9f3b3aac40f882110b63e6e35186da9f3321ac404c84d10113abe35b82d71d5d3c2e785831c9f2f167c36f4f95892a14227c9c7110e6d3e4625c83b89f1f12ec08b4f8d80f2045a7c5c4e108ee14627c4c28f1ab91f4e42b87d29f0f04647c2c81b1f03215c3cd4f7f8d8a1b042a54f298e2a0cbc39b49bb867a3ca479a49b9937226ea7bec64308951c6638c87170a953dee24a87170d2d3de638d834f0ec93dce24884ac9edf0de42544f6d895a03b408c4f6b892212a27b3c821103d3d960738262811b0e6c26a408b8116003404649b9847626e27b1c0790769))) (q (q (ReplayFast.packedGroup 6 0x1e6e0a8845500f622a445585c90f3a1bf437d879b0d8a288c14a8fd11fda40023cec15108aa1aac3ce8a22a073109405c503789ca03dc7e050358c521d1a819c2eb023240c625e86daa05f010c01e8430a057201c79d902aa05b0fcc214502b886a40a627f8742a04f3a7c05c50258a96408e1fb863d089540862ec854f0b5217fc80fc813106140764048438a02f0c5c2844ef9a0263be47ee442b816610aa7c8c0a11e1117568098ef91d5905464bc8a2509ca054450e807908ee1d147c88a1f0a1a20ac40b881b1e761ffc7c0901714461754248885f0cfa28a48098a031422017c042800f007e010c09584af0e521cbc399850920361a0a80bc50d1056206c7c087ff103216b423b897900f213941b68b8d07760ed424e8a29200f12ec36b811c9f231d145128151143a11dc4bc84e50c2e3e445118fef1452128450e847712f201e427288171036208c79d8f810f2617548098a03142202ec02f80dd010a02a402184309fdf1db47e886ab024a1cf27c8c61708ee25e403c84e50a1620ac40b881b10463cec3ff8f810f262e3451490131406284405d900701ba16640548fef07752e3603d876d0b8a1e7242fc4ef1fa21aac0768f6b022e0dac42cc4bb076919f601e80b9002e02120a8c979144a139403d867d14521d142e38859143e11c42868519102e206c4038f81202e288c24884ed05d63e440a8885f07ca135403986cf022a28ac07684ac82a325e451482eb09ca144450182f702061adc80a8b8d02a2203a80bca2510b2287c286897909ca11c428c88190b5a19f451480f71d512846086813310520ccc1a88a111456402e3868fc78d6a145242fc39720163f1a42cc07b0e8a19f45148a25115222ac42f8a23202e142c30b897909ca119451083f108523fc440c85ad10b1405e285861700f6171c4bc84e50a3220642d6901700e6401c05d8ecb2015401e285897909ca1464411879301ba02a48038fef86d610c27ddc6991fdd3e462688fbb1f21406e76b844707f93f7616f8fdca03318ac0628cf4a02f21641f0467d944a01ec45488ab0b921d143b6901714461e742388465143e288430b83f10cfa10b42148641024e0dec7f68fbca02f1db427882951fa21aac09285af1fda1cda3cec97909ca142c3cd85190dfa20642d6879ca02b040c16a811c9f8f0e341cb8fc690bf171c1bc84ed10be0f82215c3f50855404e08182df023917564bc8c0517ca175413d811490bf3f2c040807f0246217a808c38f086d403e2d3877910613f1e7e38a20a01b010c1c24f918202043408e82d5140527ce2cf8f908e8b1d144f9500b944203144f9500987e61422426c10f1099401e28584e50c2e1a0434386250ed23aac515881710321ad479d85ad0e861274383870d0d322844197873a9da73b4c24e50059e823fc2801cf9908693fee7578a109f83142c7e04ff988763e643a34ff7893e16b440c85189fe7041c0144fdf89ca12827edc571070d3f261f8844a9f8f0fac21b4fc58aaa3a627e0c519103216b47544f9f8a323b4c2474f8b820e03aa7bdced70c991e6e4bc84e50a1603dc28c8f850f350c1e18385009ee31dec3ca4f6f8ace0e1a7b6c799022d3da60b18f708dc3167c1dd43b390220ecc370836b0d3212ba7b0cf6102393b6e0278eda9ec33e047b04f659e2a1282370c59f0dc13d8640d84a09e43205c2504ef78e2a3e821d9c7ff1022167c1d984b90dbd3bb6387875c9d833ffc3ae4ebd87d610d2754c6a3091d1e6e03d8979059e0bcc3cd4c3d809a0e1a5e8c629068e1d22433c4170a11218e2e483e090c31aac7b5485986d6216242fc42b01f60fd4014485981ee127a42bc39707b9215601f80430955213e03284d4909b0424014484b89223f6a424c5111d51210e0a08ec09077142c790483785222162415c5111f15051e2b081468693153c1a4482782823af2412c137187920562ac8bd0804300847b4474584763bb228fc1831ded056e09b815a8943144428f415f826e057a0aec13702b906ee09c81ba837304e40dc437386c20dca1bac36106e90dde1b08376886f144c21b448f891e128224ec48f09391476288851c8a2b14543a247478a2a1d1a3a1c5150e851d2e28a874a8877144c21d44358a2610d221cc51308711dd642787748ef321843bc47f190c21fc23d3c8610f4d204e430883a900b21344024791909a1e4225fc857097d204642b88549007218c401450190ce14023eac8670fa91f8e3f1884a8ff31f8c41b47f78fc61fda1cac81507291e3640a878c8f0720543c1410590920412295c85f0a551e8e42f88428a5720942954795905614aa3bcc8270a5514064098500897f204425f43958ff20e52090c7a3024104163ca810480171de400547758eea002a793c57d02c304dc0b04f1b89ca146628885189e27007c1344f1189da3dba3a4c5150e913ab635b8eac9e1b050c7b24efd89223c4a116c13904592fbe0a08bee986b0bcc61a4259827e0962778c1411e193b960a08ef09da315cc77e4e9b82863c9a1f3c13f07cd38ee2c88ee89b3305047724651828219421c1c36507050e261b283888d2f125434b40eb892e03aa0a9c13d02a505c609f817082e704fc0b941c5828207120b7c13f02dd05b609f816c82d704fc0b544af892212ba255c49109550ff61b483fc870b0d941c2438786ca0e1a1d1c3670745) (ReplayFast.packedGroup 6 0x7c66588d7103b6371a0efd13303be07c46a65133991e076463851318cd23b9a897c70f0e7144b64ad859f126d44ae2b78152a2530c0c6e84f9f89b23e7a893cd6d03ce32b2892c1f51a8d373e0f78dce9a9f353c0eb8d7ea24731cc0f78d7ea24331d40f78d809e2b3c5436f511f8bde071a6a1cd43223e07740ed8c96a23f35640f18c6a9a8736c46a181f5190544762b78788a237446c88e8d5b051633ea88ec289050e347288dcdf91a2e0a4c6a951198ade053288bc3dd034e0f7a88ac4e31fe113f627e8738a22718443578734a223131c7b5510b89a2041c085910b0899443e2868518a21b032c885c0c900514426272847700f212847c290129d43206c7505107890a441634384430cfd440e025804f0955440629d85410c993f2e297864c9f771ce427e87369f2f20447c08fba9ecb138c23a8f651f2d0b162768f111f961a6407682c4a14713b485150ff89d6046277cc4eb1df13eee2758fbb1d5913fe27f84349f773eec08c42c58d6e0b1287eceb10e713e9636d8fa50e8543ee2ca8172a1f3122c8018488a1ef3ae409984d10216113485ec3f90051400e2768fca9feb179c1fe4f7189da0f92760c0eb00511e56318838f07d6400c3a544fd8e1e3fd4760439387263dc21f6c04721790e5604d80cc80af13f41f583ed101e1e5402b8394a1eb035c66350f38ff21eba878c70d10c943be2838428a1db155474c87e102bd43ae29f86b0a1d3418c1b950e78c421ce2872c4430911438e22c90e187d610e286fc6190e713fce0858ff2a1bb18943ae50db8a7e188a86cc3fd0a11435e1038ee50421435630c821099b30884111821b19b1434686881d103ce079464350d1a1a231a40f58d46a1a707440f481e51b8d43460ea81d318d9433e29c86b09e6f003479b50cd8096432e2b98f4ca193003c00f80fea133426408c49b189c626c2863c619041143160268542a18713dc7f850c18e923d0428c49b189ba13ac4d84b1d8a1e123a2c4c3d5078613522c3c5890b0e13524d9c9b309ca2c72847c565211d429e09c81d1028d3e2685390c11f12380a860c27904fa35da853cd83214e39ba85fc6170c3202e2432c8650a3142f62b782051e993abe0818eaea1773e1c75050b98206046285bc6a30a1e1d1285ac6db1e2b3c5428c50b389d620447c086df097a0462858c693144d42be3478a26a15b1c5439c831f215707fc08f50a98e2a0c7a853c2751c1d42960e0854a858b040c162508186861afc84050a3872e12041f25069a0d23fc2850c37f01fa3bf284fc5290bfd427630b8ec290cb219440b42f185e21b7284dc617085142667c0881b1d55425e27885c307b942562c58172a12718a43a45091814200a2847c5630e794236221848aa11726e461a8a129f3b0bac7ce50898e1a0d1428a508782b206ba842c0f721070b5408c508184a604641518fa70f2d41fe03183b6a0fb289c133812b003e004405c507b8a16146283cc4d302653be603c859f1df140d61a29034a0ef142418e90758be602940e45073808e3d32838c2eb20df1ad436d506d8b7217042a5506b8ad6178c2a550699e2a3ab2833c71b063541962e48702a0c71fdc3d750618b8a1bf282fc6470c8a152a82ec56d070d416e25f8868a0b30fd4217505790b641567b38ff0a0a7185c3088386a0a31c6c3b2504f8b4204aa826c2d70db5412e26783e4a0930e5c22550479ece14727fac6111fe941060248384a03b15c41c45007871e3af27ffc50b09b211a41b68ff69ffb12b439d4ec388fe3b0a7fdc34d0ec93efe3b3870f1f571b0c3ae4f8f84ba1a5a2dfc5bf0a953db634c8f28971b15d42a14a2b8d6e3e72514c8091039289622c8ebc94470e5c2444a218bc6188a50ec617090610a44bcc5070e7522ae1b5840c9153161432647459f56123a2d0c049070d12a680e886a8777026c05c42959eda123a0a8c3bb0772126c7c7407b944a25e414a8a1d09d2054422a84a100f612a45148ffd0b42288c4bc8295143a13a403c815108aa206c40887ff1f020bac08a80ed14061b6a2d0ca250952168451444a9852a01ec3a288a9115628845118fef1f7e12a2510c74502a211545c68a24858f04343678351058d287e1b580ed0955284607682eb0229280e2748699095e0dac1dd900707691e7625d811c8b4325e43ce8150895b141c217429580f61d140a8845512f212042418a251442287c27283eb0a1a146440b881b1f4e201c79d8f810b4228a414a8a2305d612b407681190976040c21b8a0301762842256c2eb09da139445488ab1ee612b4515870f1ffe3c0c3b08a0306660d3c0818ffa852b168414a8a288f37059436885968b43289403d84f10f350a560a88a250f3a25e203dc74502a211544bc8a2509ca128440b881b10463cec7c087932082288c3b68a2900f6287403c90131406284405d80dd01520a5407682eb0b410a56248812b0e4a1cbc28484af087e1054242407b8e8a1db4514876914561ad40a890411446124422a8979144a1394250881b1f02204433d867900f622a445584ed052a0bac36d84ad0d3203b409280fd1ed61cec08c8f4d077a0f347f6810109aa164c0d6504580860212820c151144a11544bc87450eda4102821c6cf06a21d92820d037145140fe2e485bf070d40f602f8084a0770d3c38d875e811b019c04650019fda14223cec455206d)) (q (ReplayFast.packedGroup 6 0x2e32915c04b0ee148a60738268a09f12bc7989207209d489e36886cb1d6121561e68855070d489632d8e2ea44702940e6522187363a7286dc53121b5487e0f28d80a43b17a40e5521b827a0504103441384ea359a0b4c14304b605a2207c40f09ea104a90cc59f1d0d485e26284c705913dbe1e58f6e9c7b1c6c18e4e2d9c7a197c71652158bd20732909c04b01fd48461cd807f07c5483e02f8082a41b38741468d66a4170b0c165810904d1482671a865d1c7947be0d591ef03610aee15e82bb09a91d8e3678762a40f15ac2b684ae961313742738b0889630fac22c863109621d22870c631018a4382902c39b07c9480e22c910ea40315bc7a651ff813a02e28fec1bf063947b62968770a38715cc3b850b79d3e42fa834cf3123d93f666e681e51aa13b961cf84529423138c28691fc90cb0d14432451788e221920a8caf7134a3b94271850d15a611a428c881b1f0201e45088ad30a1a11a403c815115e2138c28c881b1f021ffc40882eb0a2e280c818415189c61434234851910363e043ff8ed306da05441da86d70976145a772caf709c626947728aa305be3f6407691fa9fb30b7c35b84e30a1a42dc5788f310d3241a2772caf709c614344d283ff0daa3fc440b8f3b23fe0bac7ec80ed15e240cc34c91c3024a3b928e1c7151e520d2c8e1876f236f1b3c7bc4ee5956e043457b850d07fe11c48db813314ce3b9457f86b521113b96367870f0eca1cec87291bf1dca2dec5d08301172947fe175810d09c61434491892107fe3fc47ec881b15e220447988efd0d3215c436d86b30d6a3a7457f839906a23fb48e18764a36f138c1998351236e2bfa8fec6a31da547ee08190baa067138c7f8881b10223e048194a2387c6288c1f051f98ada4312826c6b7209947de1b68e7ea3eb018c0434ed388d20db47698518a3e71c6c77a831c93c301e44f051f185d63f628f7c06302e547b67a484aea3d711c4887484b89da212a8f4ca27165214c429f86230e75479e0b181ae9f5b0c8c7d64fd9a16e12f47ec50dd8d6643728f2c249048626e27ecc50f1fb1478e07d80fd0051478670c8dbb060637d28efc6b70d6a2a9a8eec1cb0a5e3d328edc3670926135286cc01f092e4362028c1a3079601426a7cd4f03d207446f251d983de07546eb51d787f2029a8eacc6303d231628e9c4cb092a09a41644dcf83aa373a8e8c39b00e1473e02f91cd807a021a8e5cddf1c120c0c72f4f9b89ba3e6a8e4c7491f324382875c52f21d5471e36786c904cd42de27580f7216d45e609f9178a2a707d48a945d589d617528a6c1d522992f4635f8bd09f3f142c7cf51578516455a4d9c9b113653f762758fdca02713ac80951a18ae24682898c585226145061fc9140828f02840e24135826a051a40ac03510294716349853f0a72193434a87649fef13642858ff6a17b1c3419c8fc689ff189c27f8746889f1144227839f21793d7636686c90e323d743b04e9d89223a728e1c10d0266470624891bf8a12406e051901aa37b01941e083a2a2930fac8a444358e1a10d24a7c4e509be253a8ddc0b7085d46e6741865b1d093f062718fc0a36f1ad487851b5a23634b41378d02a25b44b44ac51b380ee145a0f9c14503e207cc0ef51b183a207a46dd51afa27608228d6c369092646ae38a8508927f11fc84d493388aa425c84d893f08b211a4499493f927e117c498509b86ca0da484d51a98e1e469e1b484930a112016402881c990b32940eb8c849efb0da41b38f7ca12f0d941b39096a34b13bc25551a3821a0b2a4a2c945127a0db44ab4f9d8d6a3e727d5c76b1f55215e2408856a343129c1c445bf8d563ca22dbc5b70b7d467e006801701711e86024856d0f41467656e846d15a1466e580863115d546660a18141063d42ae04e90aa8a3f04dc28f519780c6020a8cac14103961504014512b808e44aa8c9c52f02a5464604e81c4a31f15a48c6c04702a5462e2ef81b8a31315a40d291878082054a8c1c19f23053b9e2c586751dcd46161ec8086a307162c0318170a303176c0dd416d8b2205b20b5c06902d545fe2ec85fea2f3162c8bc517d80c605ba8bdc0630b1605ba183c65d04a10c161828306a2f305bc00e854aa2ef01548b3517580c645ce2c8816ea2e30a6c0ae516f80aa0582815c6b5205545b62ef81baa2d719748b4c57b0b5108be02c822f22cf15fc0af51658afa057a8b0c5ef22c1458e0508650a0f7136483d51618b22194a8afc5a922bb1fe43dc515b8caa193a8acc59104b1455e14182871ae902262788088a2ab00bc74c51538ab6454478f85fea2a300cc74c514f879a3d22290c5210a4a17fa8a6c095042606ea68bd14d1a2e0a346a9514d84ee09d467e514b8c621d1a8a4c38f08be10da8a3c62b08c610e2430c4ef10c14516320839d0895450e1f8847f0c260e0421451418192029a1e9c3d30ace010c1c4513f89c2128212ac54f04a940ae270838f08be18c4250902b102d40d63869034a27b02dc095443588c6189c2588743096612e428c8a29086912c6435886d10123d9c21a84b10a3144ee0e381cd013a084289cc0430ace0f4c1c351378bd215bc0fe86229f4b1ad47d251358ada15c439e5133a26635dc0f38cb6a26707940f58c749a97352c6e281d11add352e0e981e51a9544961d2837283e307c48928c8703ba31b2892c1e32249) (ReplayFast.packedGroup 6 0x1ee43e1931782be00140dd50b985b242e298ac8171e7640d2989c05f07291d7638791bf0eb94c4615382629a3f347c143827b1bf5347e697826f1a3d4c16982930f94461232986d30d261e341413b8d5ca61f0a3413a8d1ea61b35dc69b827b1c054c2e61583af1ca94c261cc83e2a60f15c42d0530589e21232981c3f708a54c06124824d14cd4bfe00c801f01993a5632e86631d294bf6104873b1d8a1c4c0e64f1589c63c5297dc4490ee215a41f152f98eee083479152f78cbe197474352f58d1e0992932c3f108fe4992979c70f0ed23c0a978c5530a3e0dcc3f887b2a5c702840e64a47849e291a636d2e318d945c61a78a8b8e362a2a83cd1bf20f1044627484bb02220ee270ec17d22e137e62f881ca8827104c6ad8e01050237e2209c4131aea09bc70e441384da104a583c465160d4bbe8238b88a5db4bac7a090bca5d7138c2504439900e3cec21c46db89d60bbc36d4fab8c861c3c7d552e983f20c4496c8269003e4772973c04102a945460c49150a5cb016410e815e99fb33f413f8d66a5c707a40f281e7196131b697181ed18d94b8e63881eb1ae14b861728996a5bf17c40e352dd8e2a0cbc39c52db8e1e1cd269fcd3f1c860a1c6c15093867e424a814c6cf0ec910e621d8439097240a296cc011001e0c440fc81cb0a7e09a296bc3af06e54b561898650a5a707f490052d184c6099400c853902e53fee7fd8bd0a54f4a9c568847915ed34b66908d2d051e33f283bc32f20ed4b3e18e92cd8bd22fba965c24f13f548e6081923906b941de38a9076a4470cbc18e4f39927e3ce27c7c62106621cea24ec4d909392c263658f8e8be7138c58444fb8be6488a02bc4fb00ad3e5e16f8f968f2b115c3ca429589be0a523cfc4570f3d2c1e23d8477160d46ce17391b2a52316d437d4fc986f22182304c3f10e2a466430b847f1f92182439d857125214b2630d842ea58f11dc89f52c5865644f27cfc0f71f3d3e1e7c384a0a587430c25b52c185e61c0295fc20d0eee081a636c1ef18d94af640b851ca577009c00a80fea427039c90952b98b6e06c295bc5690f114ad62da8702a23b433488e873aa4f70a1c69b526781ee3e1a927c30d0595437e1b48365085d05a612e816898ab035c62a5047892e125413344ff8e9212e427f4fcf8ed61b0c7e786fb0b8a0bd2772c3f11dc90b7603b82dc9ff7411c43642dd85ba04727e4c71f0c7a0fc423f92671f9113f6197870f233246b43b484fd21bd3aa62718ea8869b1c3c2488509065e46648d6834d0d9e3fec18e91f3249e49ec82f923b10850b5e17582d713293d467a884a0a4d7138c935440f8152103a370c36d0dc14ace023925ca56309fc15152af8c42083a956c23b14ad4aae1d0879aa553119456652a788ee11ec56952a58b1e1932951cb9503b22dea0f1cd511b02078c63a4dcb9cd2075c6e552a18c2e120c2145249892a1ac24bcc12512f142ce310873a858b0bac1624ec388f61282754c50b1d5125e6218842d094e25e224ec50b0939282e12782431415184e924881a8c130fc423f91451d86184c30488049ec34a54544447588ee01e47b043b389c6167c9478475103642cc1d9529f8832142294ec7f1106127ce03c89f28c3f02dc30f82110aea10ba94dc3f108fa412279cc61707e211fc7619145085a049c79c91351fd94a468a288049f2b141c21684830a0e4a4409548058a963b7c7ca440d900a103286fcf29235a466486f87392536184429c84950d1e48f4770529b8e721cdc30886b0a533096c07552978c62299a889c39d09a912c628684b09fcb1c347f24f5d8e1e1da48898f5d0ebd4a5628580f70d4640ca949c56d0a850ba617582e912dd3fee3678ffaa52310bc8d0c04d234147a607391e8a51f11d4250526b90a249ac42d528d8fc61ee2945c4ab1fb63dca944d0550fd1415e35a8fe50dbe13dc82b4fe58d6a3f92943c04b1e454a162fe928390262112940cf511d5549ae79d8f6724d549fe0a1813f0599168e35a85a3217949f62e3876ea4f71a9c7c7517782fe45da93cd1e31e6149de0b191d0a4eb050c0a08318a4e7012c8e152718ada15ac7b548ab87d622aa937c5f703de3212621c06b188549b602f8028a4d7430c7e35041884641028c9c047013a07ec8c981c8a16703b485952699d3e0ff2803c457200d499e2648508a4430de4801842b214248848f152658c3602dc21650b58fc61eba818c4e3216912d625a9030a4c70fa42084a8ba49e1422542ca8b0c862a12930c6d10f01497e1278a8aa4bb07ec8ff49c5847609244e2525b839e409a92cc9ad1e51495e195812a870715b41c152558662437a929c32f02553eb61728faca4a30cbc762524f8e3647cc926c31d249717cc1fe524990220b9436d5247855613520dec3670379491612189fe881f17dc20752379fda48da921c0b110994906367875ca47f07446bb523d9dea210a4f6c6b705b61b6a125c9ed1516092c4e249ed846e08f44f644fd8e2a0cbc3b484fd1e5148ee357861d0e7548e635b84eb0fca1f9c7d388111f020a8c756827f0231437e387876921bd48de39c87370d4e3ac291ad2230a11482e3b28717241548ce02391c2a44321349104d179a2e357c6f5827b1a4148c6281845282e316540b845cb8a6614ec2e5474589ba1d12917c4530ce61132916c2cb05861b2c1344b8d809e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c34c843506623d340f982cf02320454081807711ba0bcc44f4435804e0bf42a28269002a14cc0958d1d1e9a0fb489e873d12221db41f58435124507ce8da911b04e609f467e41df83e6077a28ac4130a2a354c99b451588260a1499b44b78a2a12dc446462f8672252a28ad1a9096e22241b288611132222c38683390a2a41ec40b8f3b229621d228ac88908c624cc44844b786ca21844a383390e1a22244a784b710de208c8a58fe11296145431788e3126e13c48ed462f86ca21847558949094114561b28861129e2224466845f094112de3bf888906ca21844a383390e1a25343ca84b7126a3aac40b8f3b2296230a25bc36510c222244a783390e1a1b541af845f0942205c40d8f3b0ffe1d1c8a58515129612dc317862d0d7221c403c838f08be3f4c08e83b50aa60bb48074795928e2534444893700f23d0c25e88cd06721c341b2836904621e5445889410c4246ea7a1c77f06ca21844a79354929b1dfc1b28861129e0ce427891db129a4e5c471494d86ca218419c870d111225347a1886d1ece3aac250846312a53d0e7f0894b148d2536278836506ce1db449985c309420f8c40b80731e76145425b86b3023a0b3c7a14947a3520d941b3894709be2574755881b1f02093c4b2876d126625342e184f107c6476c03988e902060b6408e494d86d2124c284893d002a00741218079010a22dc62283310c3212147ca873c92971c343138746929324cc4a9494786ca21844ab491386a2208247bc3510046007408693a4911346a44a68889122625248d688f71296251c9d3c2e32501252e48991a9129a46b447b836510c23eb44a553a5819a04ca8dad11b236a09c413d8d66a5cf069497353a389b2426607b810305aa42628edc6c7021a476a9d0c50509a93f4e2708fd29e3f17642ad85fd1e3e45529cfca8f066e2b2231ccaed0c5629aa31bc6370a4a18e29cec6c70d9e1dba01cc551075e00e29cdc1f9062247729ccc1a1238545362ed914ca22b034467750838206420a87fc10305be43fc7c29114a72b1c347e38f4122293d6e3cb8fa71eb54b0e5f1817f1a8142560d4909503611f4e272835d0fca1f9c3f48f3b1f023d9c961811889630d1c25843439fc221a43e983432729146e3b6851aa72f3f8443487d3272b1afc7ad497d85b20b6c4be539385f645641654f5b8206094c7ad539180e640527b1c36d1ec513fe79d88070c4e119c27f533d85ca4cf29c7c33714354e3611d89f8a7171afc3a44fa58c4e3e927c6c4e91f191d8e1a88762a713440c8655387899e1b04812538587b212329c1c19f22f54b5e5f5817717c11b263648264a2bb00c496b4f5f9ebe13f23cfc36d0f3d0abe157816c8b5f00fc07f451b89de21843558fd10b5e1bec2b387cf01fa146a16ec4e502060b727ddc4812091046e3cc811a9edf1c3c7dd42b788463dba089c44d0ca501f62b385a0805b044c016807c82e3135415b81709dff15f42d4915d1dfd409e024841d204d4e060e79376a6ff1e8c31a45f9830617e29bec01904d117e62be83af00621564978851f0bf2457a9bdc047036f073c7914039807206da9bcc1cf1db5058602a857d030605829bbc56920e54dd60e780411e454dce0308082a6e30f34042536f8f7a17ea9b6c049070e3cc42a1536b808641729b4c56f0f1241a29b3c3a501094d9631187131d3d4d8e34a8268a4cf137c08182d924ce3aaa9b0c61926414d7e5418ae29f2f040c7cb4a8384762a0a832c4f10d8e0bcc832535d8ac20dd4831d06302694d6e03480cca6b33fcc26a443b871e118421d4ff98c623fe29abc70d0e8d4cbe02f83b6a1bb1b1c16450938d6a424a551c6212641280e2488fd10d56218439a804d0f0a4172288c511144a437425f41178d8640ea088ca0301da045408b86d70221291e5238aa2a5034a04191932ea6ab0b8c08e45ed8bda0ff27eac4f11fa94d4e1a286310e1a1d2a7fec6211ff94d460a1813f05854b5e2a992d6a62f1c6c1a7831c9ba715fc2ef822b262d20961598f3d1dfe14944124bf99ba60ebc5fc534f8c321db4990534d869e20829a5c37908514d267368dcd0456369a9a3c651039a17c48144f95816e3e527f5cfeb1fe11d1635182eb0e894d162448f11091526ee16d89baa687176c4205341892a09a2523c23b148d4cfe8f2807b0482091c4ec4f2d8e9e3a7c99f850894833cb4057429d878a01941d142278612089c14e8a40a54b135476b92a4a67f3b5c21e83fca67b1ad47cd533b862a48f2906d0d31ae2075c6a34d2d9cde1b5c73248379a5a20dc9064d53851e354a99cc27908254cde99b82730512355299bcd5f04fa37aa99ad1fd00514cce31e9048a663087c31a44a98c6203142548742a0ab12cc82a532f86720d72804d0090a9505be037816ea65b067c043532b892a13527afcf5f1e514ca608182df02314c9e16c89baa64b1ad41778f2e9ea30b8c2728f5106b94c8e07280fea6431c5419687389fcb0d147f2484190822092903d207095e3dcc21384ed0b4138062c582589ab7073c311480d87b6203268ecd5b1c024c8414782751a39356e9918d5b1aea09fc6aa4d5b84ee0a446ad532399f633fc13c8d02a643380468c827d1a693806149828d04f638020f8c017001e020a0efc1f103be07dc0f08c68a63f196c8bf46598cb245fa98ec2b723054c6e3c687c0a633) (ReplayFast.packedGroup 6 0x1ec1ab8b7712922dcc24b8275051e2dc45c182a71651252e1d283af07622de48208b7a92930a041438b75024a2d524a3c03d0926125c04d926c9287130428449418afe08bc9468634927f074c6584939839e075c3c48c5a926f49bc64281d51b7524d649a81e703de07546a64935926631c40e88c8e9267075c0f48c689263079c0f78b68920f10245d24609865e1822480c52d0a5e192a46ac407174d234e23b847b160923362488508919311cc23d8b02888b13242228508906f048c28ac8371192455c67f82891a69104e28a93370825145699c8514919320dc8ab8281050a340a462c3a520b906e62ef822b0371230e1378dfe862b0c5428448c18ede1bac39d48bd85724b4244fc23b24bd21d61d48794886b233421a88c110ea234c22a91a9235a235497688bc90eb002c46884350902230c23f88c506ca2184464836d0eda005400e8875010a172e03c8c3a886b10d446888cd213611c4462443591a2227c46a88cd1182426c462850d086a234c2718519102e3cec85e85ca886b234484d88c506ca21843b69097119210d473f48fd875e30fa468c8d1124608fc46048d1849e08ec46848fb875e0dd247bc09b08864d6a47ac54f0af60d2480f85a889bb00c4978446b88d61372479c4e320ad11d627484748f2b00ec3ca48e989d64ca2471c03b26b923660f39150896f143425b4889892e22221bbc56106ed19260eb864891634b649cd486587ee4cca087c10f10c922b6281901a914f01049cc48a1840a44aa052c0a52495227e7be800a913724fc0054363847608cc03d405786c6015a44cc4e713e5217e274885e8dc317bc91a44dd89ba1b82304c93f0c11223627290ba911713948fd4051834e0142444c4cd23a521ee270928e90e30cc489e42e985ca0ba2432c07f24ed0dde01d837688773e6421d4815833e45f23e9c71d16111ef62a98409102a198c3de86048f2b158487481348ec301243d084271ee241723a4c55b1d31192610b8099230118be31786490322063c5f846498c5e2fac0c98d928c5f05f40bf8181182517ce62f8c6504e631722cfc55b22a9117e2ac936f06ed0e3e086922c86df0e941d1400b8016167c8d6800b11de21ec444836f071e138c177845f1fe2205c79d91a90be6241a22fc4e306ca0da427b850d0a1623d447d8f11254246a434c89011f4a241a1c7c8ef10f60bbc479845f227e206c7c087ff10220e3c271807908ea0ed408a84b50936044447d45f38d6a22f4318833f0e91172e8d688bc86df0dbc005859fa35a23f229dc43925791446411879301b910d61b688c286df0dbc21a91ad0a21144e2a9900e8a2346a400588ef001623d4286888908ca21ec78d88171e76241c288876d06ca218447d851311b2476c27888f3090a47da289cf350e0e469a288c00b06ca00541b3801d0912144447984f107be0f742e4808288c713c41f1443586de46b4005888908ca118c28888f3086a206c7c0887b09ca13c41b2836723b6236416e889b0b924e441f14511911211941d2848b001624044448023003a22f406691012031118e00588ef0f2a090c453443586ca41ec43088fa86df002c8d6890286bf1ad4271870d10c904166e181e51a91002e445800b10e22224082800b10e2222423292ed06be144c438823d11ee23521afc87100160d7c9798fad047623521afc87106be238c446833523524e5c4ae435f801621c44448105820a119497691a911d10416232833505b61adc27184a125da205c40d8fa710223e044f6853b02064ac485c400b886a21c44ad8889001604144aa8eab102e3cec8d489690e1a0ce48a588d2820b256c44a810501da0c8c17191a912d20c1619c87d2820b0d9477e400b90e210d4444800b06be0c144ad893b09c20414947430590e2002c182836f111210d41af84e308c61284444843506be205c79d90bd0a2214ee8d488988a230bbc1d985f286bf24e44b0895908be4bb4289430590e2002c18284350b9622242a0853b0a2224d44a9859f235219243b7835f12ad1446438800b060a222428889371272118c83d88171e7642f42f9d1a912791446438800b060a17cc21a888906de142c22f8519102e3cec85e85108a2746a44b245118b96122c8d4876f243225921b7c4350016172c89691a90a8214ec4ac888912ba19243b7835f8c4e3a4a182c4351112256c4b0895508c641ec082c8171e7618bc8d4896881c7360466781db1bcd002e43884351112002c49d893709c646a449e90bd10da3d9c90189310f2a090c456400b9116227c44483ff10e210d424284e12406205c403914900160314469400b89c2480c40b8f3b217a201c8a4836506be151401380c511aa13849018817100e452406180bf08be0e3c1f590070c4a208c3f5881b0a1a0bf4289870f0ed22eb473f8761248214441b7833304d6382409d830501c60d7400582db05de041244fc8891116117c4388435113e250c97691a91505227e4388795048608ec45048919b9a075c735488b90e208ec4664871886a24ac444891f235224bc23292eb102e3cec460870d0d6a18c43a1486f8d3a09523cac36506d202dc96447479e36206c7c084e5202910d68d48434896f13647694435886a12dc48f4435896e24bc25b8883004e00541b2886101fe222425b891708ca41ec40d8f810a16139401382fd0a8a09a400a853301ee)) (q (ReplayFast.packedGroup 6 0x1ce278dc09d03953c4e00791c29a8b35146af81d11b6d35160e981e51a893c4634185850d0d31f638886a70e6d2f0e935906e976f2edc0c0817f17852ede5db819318f9321e0ea81d3196d24fe6438f1103aa24fa788cc871b8e07ac6474c8783da07bc0eb8c868a8f151c365802904be1a5a6dec041240136ce27185189b033b6c6c04d138082065c7914d0d9a2634346de827f1b59344e7888d1304e236ca788c28b04e6342a62dcd1103de316a648cc9103de3792769c28b195138760eb8ccc98c707540eb8c629b271e242989228838f071c0e2852f1e9d35266a492d91e9936069c48f6a9acb07440f38c929a3f46c46a281d71ac9341663481d71a012d8668f8b611a09358e63a81d51aa134fe69f8d539aa60a241458d049aa734bc1498d689a9314bc2988f13039534d62b990729a071c140e388cd21d533f672083ed195133e60cc8f3e990b43d46224c699a2207a467c4c6587da34f262ac0db01a6315262fd12103d2079c6674c5d9e822f42416c539105922be18c88af063930fe38a90b293cf11ec23889e697e3012c91485310ee12eb60c781871ac52ea60628ff8974f1c3c3b387388a23144483d497d84de09cc6c1495392a625f45064ba5838e47cc0e44b85899641e25c1d1bf02651e7627487ff1f021e741da4b81869e419a5bfc05f08862dda5bec65722fd2dee2ac803506e52de632b902096ef0284066418d8aaa063474c4b758d4a1a5a4dac4ef09a926ce2388a80936326cc4d884d909be26d25b9cc1d17ea0c246014b718a2a48a42094b6d9c96380c1848dcc96c335a41388d5c96472c8c5f64b5582ca0b2a2b3c4ef0ace1ab437d49f385aa27ca2b3c5670aca3daa591cb231b3d27ee4fd8337142d2d2e03490fa966b15bc2b58514964706346a04b05892e4d024f9c2531bd5241e386833906ba3cbc82a87e8880b10144838ba893d30ce44e54703843e1c0a4f1c3cd201925960f78b9692a70bbc4be897482fb087c0be494b8ab2252632d85d9081217fa3f6c141092a124c2f487ec91ab06044b246d783f21b5a3e6c21b1c391b5e187911e8707124426484c125260e0c02183e4880b101446a45518af615440c886d70f991dde24a849320d50a660cb917c82fb05f414c87038afe0572293c5df040619742bd87c30fc618ca183c191060d080e10c916c828b05145b0852725ce05145b085270082252428184950922125c5be820316f2252c59a8703170627a44a981a116aa1ddc24d8b7f085e10244f1818104fe2db45b882a904cd27a64f9814516c22524293870317062df45b986d703221304265870112962cd41018b790a0615bc5bf842f03de10244f4814b146927ce0a28b611292149c3818b8316e601043b8819713e609cc5b84703892a124426584c10ae6229c358872f0e05255602081a10105252e0938948840705145b089490aea2554248814516c23d1429383cd171a2524281842d04063b6a293c14516c225245a58b731646252c0d185271609252e5918b7d12962c12290c7f5107e20d429085a892972c8c0c9814516c225245a58b73008e08044a5852707da04a47a690cb1db606545bf8b550a9a2e0c5bc8b6d0cc600e42be929d0b512d2e4a4814516c204945aa8b4b166a011c10090cb05162e0a4f9c495092e132c2668269249e099a4aac04704023d324a4cb75028a2d842828495092e252418e831f04ce0a9c4aa8b3513e6157c5a5c0d7164527ce5ba8497092a14144a4831f04ce0c74153812b12ab05145b0804716e6124424b80ff05062d524a7d15f1e4d252624a849704d22dc45ba814516c212444a48b35008e09dc07f8b54929b068c0aa4949892a125c1348b7116ea05145b080a901ae2c8c02092f9034209b45b9455f80820e26248849701fd0516248849712aa05142d78b54828b25245b9895507122d2c1498b83006e253c5be894d028a27cc0c4803d0abe1e94159896516da066c8cb49658afa4b921c4c293170600dc4a78b7d0aaa25544a6894916e6051426484c100be0e240c4855f0f5e1fe44f9803d128e0edc81e813f074a445c5b6916b12ca25645c089618caa43921c4c95505262e0c01b8491008640741d2894f16fa15544aa894916e606242af87af07121fe45b6916b033625824f9c2070e66082a29ac04325250e264a78b7d0afa05ec4aa80430f5e1fe43d282b3129a051424892e5169614d41c483a5079a25643338b7a8a6b14d42b68947041525662aa817b0afa16a24a7c94916e625645aa894f05262e0a4acc95312a9255e1d2808a92ab2c8c4ac8b2312aa034c5a54955964627cc4aa8b7d12ae19c4584c3a52119255e59189f312aa034c4ab8b4a93e72c8c4f98b0581ae2cd24f9cb23030e034c5a589f316fa25944ab8b038ce243924abcb7d164600bc0c3855f0f4a0acc4a48b73170225744ab4965929a073c4b249f3830e00bc2af80d316961ebc3fc87a5056615548b58b8111ee2db42be851f047e16a24aac94d028a252c4aa820a92cb0ffc211879516f125868ac8b8092bb087c8bb495981b62dea4abcb6d033a38024aac491074a0ebc5bc84210705157e4a681cf12922dcc74c855f0aaa2e0c4a78b7c929712444a549538922125c2d744dd875e13724a7c4950922159437986b0929b25344a78b830e5e2e124a7c94d092a125c13e8b71065e09a24a6cb7503ca) (ReplayFast.packedGroup 6 0x35dc09a886502ea06140bb8e651c3e369c2b191830b16174415486f31f110e4665b8a8f1586397c7748391090a44544a4c04100be44140d2808687233ba45618cb7151e01cc2c18d77042239ac20481ef145a138432a8e5f0ab2121406892c7086633bc40d8443220a1ffc73685990bb225241dc915310720e4411c937e9dd32b0c8e94af7832e45d22e7c5850b9d2b0e06c8cb68b9f06942e74a9981ae32da547d1c9196d01f672f8e6b0d0e100c03e45a18ada168203ec07d1ca92a1e31185e91e85101e20384091cbe2a161e68e54948b39b45bf8cee93c32e74735889103de210c04e8cb6935744ac4c7808b1856093c4f049419b4e17644a0489f85ca26aa321c3a50909160e44f86430b0629949b083628b07227c321936121e901762c1805d02bd1d8e46a8da68eb3110c774424b84962bdc12689d68e2f073c05c46438c86227c3b187170ec62bec3ac8a648ec747ec0868cef02660ccc3b1823b138a2954547898d0e1a034c0689325185632dc546803d024641948308fdb234a2a1c72a476394ca087406a8239018a034c0688da71cbe275c5738c2b196e058c24090188e2f42ec38b4759956a0d1438bc1311c95190e44f86550eb204341a887d10ec63c0c3678e4b0c86458c38b927f1b9a18ec5228a851cbe19b444889c5047627e40a58208950b2a1419b8abf08ba2b0a542ca7f08ba2a12522c21514c91d6644f92350eb204c4725915122da29123acd23519de1d6411d80d314aa29cc522898d09d20cd408182d91fd204723acd23519de2a640058243138a2e7411d80d501a6034452a88cb148a26344fc8e5f185632dc19a82d900fe02041eb83c50162392c70f8ff312aa1d647fa91baa46b299455a8aa10682392c0988cef018a2b9c32182251cd92a1e53f8a7306da2a1a906d30b1cc917c62f892e2913f480c44f823f14c947ee1a98e4b152f42ec8fd8a9714c9480e44f8af6a3f72b245558341151d47de07b84df163947ce27d8508a3a7123472f51c981ae30aa8ddc209235e3d2e27d87c89a0b3d2c1014c699a0a0744634485980f213a43ff8f8110b137e60e78ec50e7637e46a651b58ada1e148da4c7198e209f464b48c3918635c28dacf830c4546c68d886278c52189c53051b1a52e2ba28d1c3f126953d7e76f8f5e952f0d141a38a9690b321647c646cb8d960974400517f8196043a8bbc63108ba03148e44457818a115a8b6d151066e2a5a5aac6d116a9457e0b181ac8457177c02a857f0456455e0af928d0c65454619a833b14a9452e82e8210a2934e3c4ff51478c1e3ac48369308a27f08ec4e3512d865a4c8493a8eb0a25708dc9804f5fa14a0c72777c35d1dde1b6a47ac65711e93d063b48f5e96fb15fc998444f9e82113a3adc58d0eb52dee2a78b7c926707bc49948fb8aa623ea0c6c02f03192dd62048b7a91b31b045ba48658aaa236215bc049056d18fe24088648c7718fc31d86430016152a273cfbf0c7618fc7d5800b1e2d04462738110a24302c49b2511b85ca48e284bd0972571226623c8898a22f1b149c347bd83de1ef285dd0bb273d1d1607b874496f315ec5bc50258da24092889c1bd07c9296e11d8a5aa04b133c365902497a703445e951018e3620a48df91b699e3034467850e38c7a070481050b18da2444a808c63108b1115e1f584569edf1da47b74f7b9f663dea22bc45720214026127823b15113d5e7ab884894533b7c804445988b228a48714fcd9e5e0d7425e84b31f9928a6514851c953711340054991847626420b7c16f0595292e8588a9b066e292a4e5c2490476272a858c33b216143d6121938ca1d308ec92250d38b8613c442b506185e6418285dc33f217542f60b782c88b1f163c7714487a606121a56dc2d915b505be26a859502dd42ee19c8a54a1630cd452d509ba162135284bc13f027a06a24c0c33f067a260254cc6431f7129265248a990676296283cce4b06b2387a4fec23b048627f2524c337066a2922835c6cf06a2468a833c6cf06a2418e38787649ddb3bb43078fa29d8f0d3c76349cd841227341065057841248cc10650418a72410282ac0c5228d410629f864ca0430fdc2fa46dd85ce1b72258c6bf0961407e283831aa03b141c39b501ba6a610ee31880c50875406601e8084a02b0d149ca4c3f865a30fa806d133200f42ac7a14ff985060a448374feb88f63fea7ecc42304212b6e19e84e506ba2b6c9934fd3a62a3a8a79ac4e51e6a0b64081886910da3e047b3811d01b6128256dc4f7251129f653e8ada9f4b1c6c1a7903b170a3b1a53ec23b14f93e6630c92509f2b029418a4f71a32231b27a7c53923dd3c56831837684cf099c68e49cd808e05524b7cf170e7925b64b782e305a225b24b7c9cd05aa25ba4b8c2e905c60b844b84e0f89ca3faa6bac2e9132d32d635b8f1498e731cc0f281e7196931ce6ba81eb18e504160828e0f03b23d3a707cf711ad91d6e3ad8d5d8d1a1b4a4bec97d1bf635741448e0e96d72d4c5b1827f16d531ae63581ef1ab125f64be8d6904fa390a3e7c6110c2e21847bf804d0f9e41727becccd04fe325a62dcc6318b5374690090cb0e79321e6438dcd03d6324a6d4cdd11b5208546c54dd18426086c6e84f7183a604127a7c1d11b853d0e7ec81d3247d3d061b383690896002a6a6d20d21a6074c0f68d4c9e4f02743f98f239bf2))) (q (q (ReplayFast.packedGroup 6 0x154c75d8eff078f10cc32141bb833a06ec72f803d078e02e404d88d2878f06740dd8e5f1aee073c0ff80b11b9a0f1c732866703120f6c2f183ef074a12fc72a83650f4215b42bc8da7027e018c2c892790d4e152a2bcc189042613862aa857d12b220bc41882b30f4e057c0008e9887df00f485f878a87b739942aa81891cbe39b4342878b074a45ac41788311e7a1e9c10180031d310f1e0ff8dcd039e00f45ce91391caa0fbc73686690f160f1c1ed857902ea06148988e1f0dd213822bcc78b074a44e425f8e5487df00f45ce83ef074a0f1c1ed84bf02ea06140bb8e1f1b4e4c74270d37309a912fe238879487df00f4116817502ee021c0318da6845b429c3d282b31e7a374c1168da719de067c8e741bb9aee00f42fb80a908aa0fbc732818909c247fc05c8dcd1e86023c04d84bf19de39b410b866d1442123489a83a5037513861f78e65031211542fb80a9039e07fc6e684bf1cda19b4872848d19de0e941e68217013206ee72a90a711c61e543d2850b20f63cf440c81bb1006178420844bf87de39942aa8189097e0e941e6916b1caa20c43d390a6897f08641f78e650cba0624242936b0866395475d90b5214d0fbe33b9384833b0fb40ce42b58cda28820cecc2b0bba30ac6bb819d1cca0ad41d283ef200e06321f7c555030e1ebc3fc80d309c10ad66bb85551856061c246866d1cda168472a930b22d620c43d381350533034c0e78f43259a33ba0cecd770ac619dc0ce81cf150d067615b8e550ac219dc24683a508aa061c2fb80a922aa238c3ca87a50a1641ec79e881901a6200c6778411097e0fbc7368203215637320aac8131d7d01f604881550b06067403e92e71cca06040c88da71c3e018c4aa4171a6e6021c1e283d702e101f673582991cbe199401e925d1b9a22442ed807d074a0ad473286870a9e2c0c4f381971b4d0ad672f8e6b2272069472a89e708061a0c1bb89c080fb0a6472f878b0d0e01f40d2847713bd0a6601e8e6b229e39542ac925d1b9a224415a83a507b23ba47328cef0cc6192477f87bf1b4e20cc2d4857905310ad601e925d1b9a39ac24684850866252467782b50c92399433f87bf0c821ed414c8762856b19540d291890a4a19c40fd80631cda4d244a0419d82aa02445ce8d77033a05d40c2818902ee387c7328da700c6460c98e82b5101a4732292c03d230906767358d7703d205540488583033a0e942928e5f0cca1a2472a91390d0e1fdc2388a328fef39ac6bb81e9033a0e9472f86891caa44e434389e700fe0d9401e82090162050401487f711a7035467747f783d2397c3448e55227239945ce847116f239b40919163237e0c5c7c5468988061e52292c3a503d2156c1e683d91caa399409a86630f5e14a43fc85a90a4a17f20cece6b1aee07a40ce8e5f0cca1a24343878b88e2234a344c55b2272395409a84030c6f1a243d7419d8cfa12342428e6b007a35dc219819d0cfe18f421e8641151e08248d786371caa0e147ed88cd062e3e2231bccef1cca39ac6bb81e9026a1e9415988d51b4e45f40cd8636833b19540f491390ce2395473681350bb21e943d18b7d1b4e018c9964155812206740238c2b0f1605d40c981551cc91e2e3c581cf11224b74793478b985628b42ee8c2b0fee0e943c58ee99cd639942a78663008e026c05c81fb1b9a176c5818da711ee39b433f916b0af60864244882f08664dfa581c2130afa16a43fc93188fef1fdc6154a8fa20e1232516cc2b1cd61774615878b18560adc72a8559160639b451685d90cb62906158895c945b369c2c5819904b120fe4ae928d16f906766158e6b012235dc2ad818703d2167c3d787f9033a0e940698cef107e3994331916b12b239b46d388f70bb920fe2ee80d319de2c0c736865b03d2061c78f419d985617740ce87f7891a1214882878b81a633ba31bce1f0c6e35da0cecd771cd6177404881e9030e167c3d282b3091a19c4736895d1b4e034c6778e01033a387c31bc12324f5177606d8e5e8a4f195c8b44377842e084c6778da7032e4562049c715247902460488e55012632dc54783cd06ed101e0ba87708123024c65b8a8f012201040708e6b0242024c54783a5012232dc0708e6b080e0f64732855308aa00d41b085830a02373409c8095072214340688cef097e39b432e82190bbe15ec10185270f7e20cc7958f0f22d616941ba86b903221a6c818450180824b4a203c377196d03861d284070ab22dd40f787f501b20e44068883f1cbe025467780e11b9902465478cb701260e946bb8561012239ac06c8e5f07b2399443281890f5e1fe406884e1a2d633bc73684bf8cda4392200c8250f4a04d21c8c03514820dca048cd77006a0e942038b7503ea1fd43fb883f0f1602bc04a80911b9a33bc070837781b2397a070c3d916fe39945bd8e6c815709646774093996e2a3c0498e55008602aa049ca8f196e03840494121839e4802070c0410157034404bd03d19dd024e7748655072232dc54785831aee44cc2b085d10f4a1eb43d787a71e3a1e8c79987f50ff21f1c06c8e5f0cee19b42428e651cda10cc0c4857b22d6169c1d384e101a233bc5cd8b9f258e205c40d80930a1a100405581311c96088c31b825125da1ad43a084bf0a0203840904093806a03446778b9b173e02bc1bb8093012e142c28081310bba392c11186348ba3) (ReplayFast.packedGroup 6 0x178c01a807d0b0a19a404b81cf22663d0c7c8841f0fe6050438a864d0e6e3b2c2268eb506ce3c5a04bc07d0156000c02d80351cbe03846e68ac3015e369c0bb83ff084e00f472a81350f2a1e941d28825012d038601a8e5f000642ac56140af8b0a205202dc0030156016c0e78dbd2019021e94e916a80b700d472f8e6d0cbe000c055807d00b6056c73280871b9a177c5618427114239540ba81970752154c5818da6810f016c00185010155016e01a8e5f000601f41ff8d7700b639940c4805d81b232dc21388751ca9016e6bb80351cbe234c01a8e5f1cda000c055807d07fe016c6d3817701b232dc21390ab1caa37343ca83a50459016e02d80aa806b000c03e8425196e44540018035039e01f421282b4806b000c02e80ab008201f42128cb70842395401a83ff010e39b40198e650aa603846e68095015e0e443c383a50f6a2bdc6d388d5012d038605580871cda000c03e842501c232da043c00300ba15bc055804100fa109465b84211caa00d420b83ff173a021c6e681fd02a606842bc8315028e4452043c0951a0a02ba02ec00300fa109465b84211caa00d405583ff1aee44cc2b0805d0f0e3c7479591250ba1017602e8e6d000601f42129133196e108472a803501560ffc06880af19de02545bf8dcc80bb000c03e8425226635dc65b84211caa00d405583ff00ba39940c4865d10ca15ec3ca87a50f5a1e9c1d282b31e661f1c06880af19de001404a8dcd026217a4725822302be09446d3907917de066c30d89aa80bb000c03e8425226635dc65b84211caa00d405583ff07b217443d287ad05663ccc06880af19de00140988e4b0446016c6d3817722cd016e0cf8e008007016c72f8ac300b6397c735819d1cca153c3318003015601f41ff805d15ee369c0c0857d097e03541508cef1b9a07ec7c8405d874e39ac73685d900b6067472f8e650cc602ac001807d07fe01745bd88390f46021c6d3818116fa11845bc40878082065c907405b9cd60674732854f0cc6000c055807d07fe016c65b81ef010e39b457b8da7030215f41508dcd01c32dfc88a40879cd601f40558003033a016c65b80e103de399433183ff0bb215ec5bd883905663cf43d180871b4e060410f88d51ba62df40af8cef1b9a10cc0298b76810f01040318197010d038605580e11509016e7358e6507fe108c02d83ef097f073c778889087df153c33183ff15ee369c0c0857d054237341d6c1fb1de1016e72a8e6b1cca2e6c5cf8e6d07b6369c02d83a7839e278202dc21f030204dc2bd85d906c2153c3318b7916f60eb41d38839107a14a415987a30a5620cc3e5870302be18cc35d87090b4e094419e805b20b63f1a1edc04100c60a7e0cb8082833b000c0add2e70155023e02f808680670f640ce40038066397c5618d77000639940c480331cd6397c33281e90ab601f41ff815b1b4e15f404780d51cda33bc14f8dcd0543176c109909f26310a7e05b8f9082b735dc0018e65031200cc3438e6b1cbe02ac03e902f03d2018c0ad829f041226e40cd80d50af204c4677429f8b2217bc77891af02e63c14325415b8156018c73281891cbe19940f4855b00fa0ffc736865916f215ec41e83a50752021c78e88331caa066c3a485a71c3e00dc69691a11a6d000e0198e5f158639ac0198e5f0cca01f46bb81e90ab60ffc14f8da702ee023c73680d519de056c6e685db042617fc41c883d1e7a3c748c080030e91056e1f78f90811f05dc0f4855b0cb2087c41c883d05663c748b380010e9101764698e5e806739ac6bb81e900fa0ffc02e8cb7042200cc0ad8da7053e3994331818910ca454c3d685d90bb63ccc7368dcd015e023c784415b806607a42ad80ab00fa0ffc0bb87490f4a1ebc79e8529229a056a14fd3830155056e068931f148a373202ece6b1aee07a42ad80ab00fa0ffc2118e55007601747328663031218dc3a4405d9aee00ec73581e90ab6166414c8da702ee1d243ca8f150f4a1ebc26d82b30a524c7c736805d07b6373202ec45500e62e6c5cf809d16fe33bc10e805925ca01740ad858107721fec40782a1053e392c96a8e028533018c0cf8524815702ac61585dd00fa109454c40ab98562a6473582990156073c4488ef11cda3b6c72a8559185601f41ff93771cca064c985915d253a149a055cc2b0bba39ac14c8c2b00fa0ffc2118e550ab202ac732866303264c2c290915c815739ac0558e6d027a15a43388585097d15e683c807a897f10645ce80d319de110c00585090e323b8a1edc5db0ab21ebc29486028157108c72a855907fe4c7c41c883d05663cf4795895d22ba369c732858b0332463c0fd8dcd0c9202aa14ccc2b00fa0f6c54c8d77030e0ffc21284271cbe39541d582990f290f6e6158a9900fa0ffc7358d770ab607a4615802f030e1d243d78529263e39b41ed8e5f0cca17fc2ed8dcd016e3bc21edc07d07fe39ac6bb855b03d230ac01781870e921ebc294931f1cda1eb43fa87a51e7a108c72a837322ba0e9473283db07de423467786491de237321f7c0b700f90f6e32a86710bfe176473642b5a59a321a0ddc3cb1e91067633885ce812301a45bb407d8b06024403e819d037608148c48e651142065c6d381750ade00f45ce925d0172373404d9121042633bc32a88d50f721f8c15a80d51cbd0ad68c48e650ade453c15a8e551cda)) (q (ReplayFast.packedGroup 6 0x1ec43188b300f51a7e23b869f258d22ce1718d6090c70ce4386823713ee27e417188b3116a3cd41918f51141a3cbc7ab845508ee1acc51a9221145d103e929840f1d8908de7448e8f1cda27e426c850b1fe2206c7c088190b5a01ec11b926714020b8c07b8f9d022a20ec24f8a0d00e601e434c836b065e3b14794876d140a13c42e4886307c6288c20b84c9235508de73689f909b2142c7f8881b1f0201ec4dc8237137227e416e89ee9d1f39b44fc84d90a163fc440b8f3b1fc201ec9d389749cdb39b474489f909b2142c7f8881b1f0201ec17180f71f3a4a0441d811514321a6403c86dd211539b67368e8986c625ca736c829069627e407b883b0d320cbc38a92cf24a1392e38a8b2923d21db479449f986c627e26b0c3390e1a0c8c7e684f981da03dc7e889f689ef35841478e22861713e427b830a9c73119427284391e4113d6232833f0a7613dc27a8ba9097212a2205c079258e11dc20541bda14206f474e4e0798a23fc24fbc07b047627da670cce11b99224644881d303da379a701c0b7255d374e0a090a48ccf4bdc74986671d1537368dc865f0cca3a3a670c65d0cce3a22627cc4f01a203546504c4f99c203646274dbd8a6e42c41fe4d979ee235320facd831d2e07d46694d679b2e05dc0bf81811ace30649738e3899f706fc85444539fae114a2eed2f51f260992136cd170bba0a0c1368cfa9b4b02dc31090e7227a12b439e8711226a3b726b2c5050b0e3fb262ecfed21f92c2e0a5814902d11e2e62e8ec28eeb11f48d146378f1618dc585846d1625144e05a924287730f1c31a43b5868e45da07ac3b90a260ed2077c0f501de1dd247dc8fb01a6035c62b4d639e9607326aac4131e1a1452696c07f240922be4578d199dbe00a418d82611ebd341668284d10265341676785208f331e647c6478189e21e02681c6c509e24ad267fd06b236e45644144cef88e233a6286903098a314342858a7c989703dc7074c3b8c1e3ac47bf9290951f14bc0a58a8e9867415c0e68f1322752fbe8948e0697b730cc06b8cba97a7312c61d849b17b52f362108fd8915f007c4574bb389be123a5cfc56922f12e6e93a93348d3f216440d437186e21a7c24e4b23849a2c8a5ccc34b24e92dee1238a6696f329747f58a9c8a77031429d4b23847e26fa57bc46515d11e06362878095b33ae41344ac39e863c9c8994a9ba4ea041c7f988af837e22ba4b7c4911f6514ee23286310a7518f6320863d12dd2a667a4914a951f18548d746398caa18e2116c17f045908760c0821c8ba305d42e84171833605c2270c17b09c1278e0219370926707bc499485590aa278a1b3c36721ed0b5e17282d690eb4b8443a4a87892e14222eec2810bb9156e0e7855a8a4f153c293471f8e3e438a4a5c1ef12952a168d68f408b43109c2d048d98e2223623e7c7cf1fa129fe96f8d02927314348084933927224ca22cc50d08b1151e2a2854694f713b47cb49c188222702205c79d1035015e02b840a948b40147f04a2d88ca2b624f0cd651ac5277e64981f51aa126d60938934935705048488132932f01e408842db866a0b6c1ae495988ee11c4565494983aa379a44cc47900f220443ff8f81022222624a0cca903de39023cfc52d219d136e26d879e91f72f4c5e347458d6a1d12469c6b5203523261758ae0915326a416a8aa690eb0b5c4cb4639a36218e23cfc50f0f3d219606a80d91765213e8cd8a68902b1e8c06684330c691f1e2f184431151099e008804504cd180e30187c6901f07f4966480d8162048c76047fb884a1232018c03111f51fde22e847115cd1fd60ff87a48f8f395c61083af1c991a5e7f686971d611eb63d687c68f9301043b8436786ce0da454d47c798a2035465647bf887e02923d6c0d901a233a23d2c09d1f511e1e5b281e716711d8e102809b20711d2617e82688027004c01280fe8e07187477646e988e2274232cc19907b201048fa4605868a2bea0e4c1cf0391180633886588a47180429186048d7733b40eb8cda8d131c3c8734683874a1232336c1311c8d19662c287588c9b0184427421d843a3dd446a415f8082470a000c00102bd0e561cd83948c6f11e4464461b85fa4bd2301c6031c9e0ec460f460387520eac61145e18bba35541388cfe8bbb09bc1438d188ba30ba44b882e7134d05e6591817902f6060c5f145cf811a0e520bccd6f184605e46cf45a7892226d22c1ca7b08ca29fa2c0c5ef115115e62c28f068ac3158411c93008ac344fc4ec455ba3ca0d8c12089be8a433fcc0994501a4d2142202ec05d184203545e6426b862e1a5413544bf8afe455a226c047009e10ba20fc6c705e90fbe1218922875b36946cd849b1a110e9e1d38bbd01a22f321d3c0d301ae31421bbc0d719610dce5cc8b9309362d6a15acf3d1ba508b64ae821f1ee905c6031803d02e106760ce8be3032635ba0cec189030e308a0add2c3030e05dc5f64153843e459a070c7e30f9502ae2bd857f1b3d025e879813481271f245f7407d874a0e1a02ec0db01a633a202dc093104d00d604e8842800700d472f80971cca017402d8003015601f4561866707fe109c4508e5502ea065c2a983a91b4e0eb42be8dcd0b520ddc057c82f10620acc3f8815f00020dca04bc15b00bb000c8068d77012e39940c480351cbe000c03e83ff00b9025e6bb800300b6) (q (ReplayFast.packedGroup 6 0xfbc16d8a46846310d419a824504620c8c1f784a105ca0e2c09e814305ee21dc1d988df09da13e47b98b610e5e0d9227cc141027a050c09281231c3e104c39681de89430c8c172838b09c60c2a21ac3350716091439f8493046e0b9421a86b709c63b0c7b2881b11e229ec43c4335848a0cd439f838b046e23e41728a2b0869124e11b88fe866b091419182e50716138c1f7833509260c2c4704335866a0cdc45c449385ca3d641c542458462093c4af4231848a08c411b823d11fd08c612282310646124a118c331046201ea013c767004d0916467823711760c8c2498331048a01ea249c767000510d648283ef11ad08de197823687df1b3c09f814306a20ed608682cc8717246c11d88ca86cb04f40a183651a2d0cae092812306550d9609e814304db09b42f0432b828204f490d90d100f508261048d4d00f508de38a919883eb30fc03d41bd8d7e0ed205cc52d1f95009e38784910b9a1aac96d8a031f060cc4425402380160504848401d8ee63ddc9144015865601ea005c01d0a36138c250801506ca46b400591a911de220c49782eb116610d44878fe51fa613b42cc88571245007627c895b002a13e40138549004646b4481889509ca24ac19182e3061623948d491a7021a25a438383391e5e3d443598477037a24ea00ac01507de10d411d91a70e0e46b48d484f9125e24ac477891f12221ad41a284e318a2145a00ad1a7235a00540138023003a465411b80b903ea0da63928723041907d601180150172007401391ad232a01ec1b4849303ea0e2c64341f5803a009c8d68023002a465403d91a70a8a14cc95d812b0e5209a47a68d4303c609f40fa423780f60d94005909d046d13e627c851b8942247a27cc51b11a2226c00a801d0a82021427c800b06ca21847d5876d128a172c49e451b8942146a2a0c00b06ca434a28dc4f909ca23441b285410046218444d8435122e24448d6847123d6469c47781cd102e206c38383451e761ffc28d86250e9612e435f88dd23b613c47b1890e8a37002c1b2801506d200747dd8085121e01e41b68bf7043230e227cc883094308ec21a43ef8c420fba20dc3a918610fbe05b90de86c71c8c28442c5866201ea106c93f041a01ea11bc24707dd083e628851c83bf083c0ef807b858a0c8411b89f909f2106c03d8e8909ca0b8c1b184a10616286c4528a19252a446c4fb83331eba2232250c2c5064201ec744851b06c60b8c20d823713f2283c50688a3252a27dc25088230fd60d741998f5d141512864fc8e890a36106c506929513ee124411b8a0f0e1e13947f884a10a1a281c7d9846514110c2e19a825306160d7228dc9f91d12139428d84a10ace1c3c4fc8eab13ee124416292f306a2043482188cd024a2e0c1f89003160d159e4fc8e8909ca3fc42868eab13ee128411b8a371d861dd228dc07b1d120b8c16284f9064208dc41187eb06ba452403d8e8905c60b1419088230fd60d7419984f90e1e1b3c3af876913f6093c03d42db89c60cd416d825306171f943f487d51ece0c2c7f8441b80f613e411b851b05c6106c2b38a1a88371d9c20d45678a3608dc7f182e3058a0c8411b89f91ea23d647ab847713ee28dc7e48a3088370b1419089f90e1e1b0c4108fbf06663d644fb84910d563f4443084ef0ace1cd407e86fb0716106c51085c320a5146e16284f906c60c8411b89f912fe21cc4bb870f0ece1b0c4108fbf12260ccc4ba82d104a63d6497789f71dae1aac28d8a0310961cd227cc32f05890d8e11b91a9116d0b1627c807b058a25cc431887300f62a1497984e70ed2254c17b83631c3d25ce27c870f00f60b1439b876910c7093c4bd44f9858a08dc4bf4363864625da162c2c506c60d2c27c886300f608dc4fc850b1d56206c7c082e3252a03dc7078a3f10761b7403c8699137230d451844f986c60b1417e84f91e150d8e03d8363046e43a23bad2c708ca28f4518877514750d8e1b1897313de208c3f582e31d6527be16289f909ca3aac2508ea3109227dc232870f25e628e44b78a328b9b1aac2e6497386c60cdc11b89ff058a4bcc19b92ca911b040c4fc8a17143211d475192951426206c53d89f6858b01ec44682d912e60b144f789f1066a3aca162c2c50e1e01ec44682d913f213943f387e91f023d9c85c8eab01da27dc09584911fa2409c2578d3505ee4bd468b49ef80f60cec16c835d06460d8a4b9c88d058a27e4272871b262e41d44668972911b01ec11d89ee89f3050c0a088a50e360c7a162c237141e08dc1628a3f00f60b6408189f913fa28dc27c888c93fb08dc1628a3f00f60b6411b89f9020611d451884e51f9225ca162c07b13f20b1494a89f6858b08dc4fc9109146213b41628f971d422a0a4b9d09913ed23ce0819084916b0b5444548b389ca044603c8477258e206c40887ff1f020444837423780f608dc11d897290c727dc24890768eeb185c3ba423790c608dc03d8fad06c70d8c4f8423780f6218c17786b50daa08dc4fb84910e7e27e4197871520ee4cec199834b215249ac47982f70db61664124869913724944794876f1f6e41f49b48f4e90c7218c45989fd00f522ce03d823713ee27e443086ab1fa20dac07688b50d3e0b8c4598a1313720de403b8a150a1a383a45ac6ab10c212442df92510e2a1db48da48b393f2284c1718c3506f228044458a1490c7) (ReplayFast.packedGroup 6 0x24569a7807a92273ff403d4911954601ea0abc1cf02ad243e0e79072920f4c8403d4905839e4b7a481d26500f523fe97e807a91f34afc03d48ef839e41d2473c1cf223923960e790ca91c33e3c03d48dfa58a01ea46ed25700f521c6438807a8c3f187c03d48db839e48f246bc1cf21b5172e2e5807a91a3073c8ee48cf839e4622465c1cf231d231e0e7911e917744f403d48b9839e3e4245bc1cf1e1122ce0e79118828f073c0a348af839e4332452d0d500f519f60e7867c9147073c7854789839e1e2244ec1cf1de10086010807a8e0b073c3824257839e095a377c1cf0ddd226e0e78d9883c7078c03d460f8c1e01ea102c20500f505260a4807a912f073c7a64201840201ea0fdc1fb00f507fe0ff807a816f02dc03d40b5816a01ea0fec1fd00f507e60fc807a8383070403d41c3838601ea058c0b100f505360e7814c838b073c0e2460b8c1601ea0e5c1cf03950846108807a8417082c03d461d8c3a01ea0a5c14b00f5225675b807a8c2b185403d4207840e01ea421c1cf108506fe0df807a912742cc03d46218c4201ea410c7110e4e2082447c10d24c120de41b807a90431874410488d892a14fc3888500910f1c743e748859c0601ea441c45d22ee12e45d4487b8e3a1c020e8c14503a607445b248799bf202741044877843617e2439d21d1e45218e0e981ed1bc1209e26184d1099e42f239ac82725be1cd215ac2b3056908c624d8e6883cf079c11845138d8e16dc165400b8016144a42bc00b1ac921360058b0a9097002c91b483780163172416c00b1ba520860058c3a901b002c68c4805801622ba3f5c00b1a091fa6005910c8fcf002c5cd463d801618f23f2c00b13551f56005880c8d2f002c34b47cf80164d62290c00b0a411e16005912c8eeb002c7af475f8016451a3aec00b14511d2e00590248e07002c381472b80161f3a38ec00b1efd1c660058fe68dff002c88b46c380163dba348c00b1fe5188e00592788c33002c84b45e1801620120b4c00b02d1172e00592268b87002c8f145b7801621322b3c00b0b6d152e00590008a93002c8854545801641b22a0c00b20bd14ce0058fec8a5b002c78b451b80163e8a250c00b0e310cb6005869085a7002c77041e380163ac20eec00b0a9500a6005802881c7038c0f181dd13bd0a060e98bdc845308a48914173850205cc398872b099a25f469f8d6901ce098c1888a27065a36fc86d807b0f621282140c17309a6131c39886ff10e905ce296817305021d9c43a428189a635540b98f79069e14542098a270a7e145c007804505c214b4299871d0a72133414091ab237e146c6274281899a3dea0b9cd550a2a104c513853f0a2e003c170852d009a4444299803f001a04bc09685150826289c29c8173212a20b416982810496336498089c3137a25ac93389be8a671344266866b0cf246ac30b83fd025a1142296c4d3098e1bfc43a8e1f1ad20a3c72142818502384228dc765087a471228bc51705c349446aa42d392da0b4c17082e71329145e28a8413144e355438e80e701fe233426684c71ed61e1482e801309ee31f428b8837040e002c20985151aaa039c07f8a270e3a233400984f7099a131c7b5878520ba31f428b83131535145e513853f0a62039c03d86231c9619ac43a8fb9014a351227bc00b099a019c7798028850313dc14282811af1029e00584d526b204b405342e985d225c44ed44f999a6330424d8c66896705140ea8b4683b7360c0ed8cd28943076c654449383ae10d41388932886b07bc64143b383de2f1a1c5c937071609c41b2435d86ba0ecc6fa827f1c7d0ece1ae828b04e2382a1c5cc9703aa36c21b2cc631a210d7669d8d1b04e634a219ac4ef234a4a2c1e085a686630a2c6a742db83ce4752114c1e704510b565b3850884a724c45984231845207a4638422983d233320dac229036a11742328b128453119c239847b161d06d658b8471162104660f78c76804f476464540138232009c48a82db11b608dc47682530462249c0a0813d027e050c43f801301ee342c6838b5705aa1b0c3b388bf045206d466a807b0eba0cc470142d591b623b41a1892c804f04641c5823711da0b6c46d8231124e3f4443f802705aa24b2190c61900f5009e08c8231124e13bc35582db1f9e009a16ac10305aa1394076908085b7046411889270d8e04fc0a1810d05920bcc44e8239117d08c608c838b10fe08c494a89148463046443f86d5071604f411b8231066a0fbc17b82db0642355219ac2eb125a22cc485832b1e610b6e118811910fe0bac36a813d02860bdc27c81f28463046411b88ed0d3208c408c887f05d60e2c27183ef125a1ad483788511e76422445f42318d32046443f82eb0716138c36a81410286236c17b904d04a636b44288dfb1f4e1cbc75783011bd5046608c8141027a08c412190c700f508c61988230848b495403d4231848601ea08cc119046e124c11e88ba8233091408c82cf05a20b8c09f8143112621dc08690dc82330914191823107160b6c386833906ba3cbc08c87e90966257c7b38ec282330ce43868323120e3d641ae8f2f0a1a1f9c3f484bd09663e047b383351fa203b408c888f110e21ec7e48884866b254411e88c685b7258c4b388970646139418588e7021a1b1c93f833308f63d42122c2311f5a093c4b142318716091421a82310646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f43e18b57051a2d8a3e1c27704ea2d4a3c3ca9903d61e1a3afc5ef0bc60822395c0b7085d17f65c38b6504f62d6a2fac05f005115363958fee880b2cac06b8b448807101459e8b4308062cfa1c4c04b07110146028854d26f20b122afc54f0afa0a822a6c49100a2013c24b80ff00a24de424888bb171915162a28b3903da2d0a2a2c1eb12c912ce058802884030804124824d15e108064ea824f13d50146100854500a201042a688e5024217b4432855f03de2cbc1458b4485930b245af828317210b26142829116b1014626084c907c615a41ef854504022a3c26584cd0256153444b892312a201442e385c90966219443a82c9111112ce89b87310965157e4328b5d05162ec22a6c2010a8a0b140954545827a141424a849109921304025855f07c64bec2b485c9112e1ac4092875f0e75080609183ed008e2a3c09e85050a06125426484c104020f8c1ef92fb0b8e15a42a28199121e07ec2fa90e5016228aa100ca8f0992130497383dd0fca08049598145027a251c03983ed008e02a424b80b10052014c90892330ee215342fe8b9716ba0a445d845fd89222a8c32a85fd16922d341488b508bfb176c32487c30a5217f2551c4550912092c2198c510a3a208c3c980dd042e192404c931b018d1f9695981270fc92a3e09e849709822a8c57b804726f6243c2b49211151d2bde551813d0a06125426484c1085e0484459804107c618342a24ac3828a07540e98b3895470b1445d804b071222ea54cca990f0d2a6e09b81390276361254cc1e516610a060f282808da73e0c6ad87230f610af615e86d2951f02cc0144a21988e308c0f08bfa940b0ec45108e2691df23bc4bd8a04950b14bc4874a8393ce480c23989e48c9b19340414a2b899a132424b8a2a94ff130c2638070946323bc18a890591de241428447bb803e004438b414d836e053400887ba8a7f14fc7a1497b823e003c96947298c6238e238ccf290e7a0c8430887288a7f22441f68c868a6f14dc29f87188ed702947fa82088e5325ec487872889cf1dac38784e70e6d1f960e883ed1461171619085c50eda19fa18ec7670d110c6e086834b10520c7418d805f04b61f9253dc977076d28a609f8a288a274d44289487b802621ea51fc5031b79099e0238266947b4be451c4a1ba276082219dc33b143523ce26f88f2910b0b144424a3b83322e7a395c6070e5527de009853291470fbc4514119827e046238fc60b0e3d07e64fb81f893e300544f84763808e1d8a49ac19b20fd082e49a820a947343441034a3782861a3c0ee42a183ae0a8251ac181160528ce1778eee91ff37e447f47d5816a1f5234bc61d0d2d1dd693a87748e571aac39543b38c820eca38cc7190a661ce2108cc6d042128c60a281d303ae2e5a517c25b05ed10ae1bc842b200528ae038802894534bfc08c494992922da40f68b64929307940f48b969283112c2288131203d22c602f802290ef02d40a482108e531e24095449381aa2f2a1d9c39d071716cc3cd430d83da331212bc6210861046604d80690051001e08c8c55000d055e399830d02ae0b3c472800f12b622bc1978257038a0e2a186c3b302ae256c2b9849304ae0c3450043b38e5e239400788b102ae256c45781ef193609c4633430f8a3e1ee43fc857d0aa60ebc12385a882af1cbc399895b11ca01040ab8941032a068c3948a29061e0ecc624430fa6f22524187887701ae333a43bc87711b517e62fc8c8090ef07bc5a08b3d166621dc59d4a2991ca003c39781c50e66256c4a4ca2703de2522513cc9303ae333a4a0c72f12b61ccc4a04865966e07bc5c7411998aa2192013c1d70232009c6448c8d10ee2ee22f6c1a126e90c2e191830a882710f42f642e98ba20ba20f9c1f3082528861d783a91821286e1a08347157520864108872885710ac2e1429d88820a741cc8484859b1b3c1664a1983262eb2507ca17141e4a9a50bc47108e6480a507ca0f14264a6c50ac47b15bd284e5068af6941f480c56e929b141b11ec2338ae692630cbc49841f3824a07ca505c733024e038a164d24f0591282602088e4940f1dac7e14a05a6f210ba501c0eb0051280638a92228ea30d3c3a891f293ff153c2be81830b5127f6854831d06962ca24fdcce10cc637324d2c71d0b4d263e64d8c6704fe334a439c98f1349208617389d88d831b04362853303c61cea0a8cadf02a22bf203dc82100f5073e0e7887293f3073c78d4735839e1cd201ac1cf006927de0e78d4893e333ec03d49ef839e365a4efd23b00f5002e005807a939b30cc03d484d909a01ea425c84b00f520b6416807a9387369403d480d901a01ea402c80500f526f6547807a9373435c03d49ab979a01ea4bfd1fd00f51f9e3f3807a92fb2a6403d43bb839e0eea4bdc1cf15851f563ea807a8d2f1a5c03d4977839e467a02dc1cf00b51e960e787a492eb073c8c34973839e4632344c68900f5024e0e780928e3f1c7c03d47858f0a01ea3bac77500f51d7e3af807a92e33e6403d496da6c201ea381c70300f5047e0e7811e92d7273403d4969a1ce01ea4b3c1cf1ba1258e0e78f2692bf073c95b495b839e34d24a9c1cf1b25071e0e781c692a3073c67c4945839e344a49fc1cf1b0124f60e78a7e9277073c5d24931839e4642497c1cf267d24ae0e792869247073c79f491f839e4b3248bc1cf26d1) (ReplayFast.packedGroup 6 0x9ce00a860d0c0e17942f38637172a1422137c0151afa397c0ec8dde8453005435d41db802a4e041f68e6103ae37140e2c09d008e23440c1c95b24a102be2be80af0b51058600a889082af00549b18d1c829b00544f74129a4a20712093c0150e75049600a86c882430054104809d1625022660c80d7194d00e6248804f0946105426a83bd251500ae50c8228804f3054607840917750056162801500561cd40138a0b002a00ac09381da8057049c39a802702ae37a40ea8cd2802b009c00a82c5005604946a98039051607540eb8cfc8073009c6a9802b03aa075c632889280570cbc39a80271b7e0a2c14482731a2a35444a98db4802b0b140938027002a1cd44f04015824e04a449193790d320cbc00a8735004e022409086ef029a00ac14b8039030609bc1ba855d02c207546f14375802a1cd401381d517fd05861d7816109f21ecc3f8837484df1cd401381d51b15060e39a802703aa376201ccbc718ce33046658c81030600e2094c12900960482071c3a51879022639a80270f8500560938879112e02240138ca90e6a31d4144828704de334c6338c9b01ce3a6c39980e3002902260938088883f00f404d85f48113049444b80271256241402092e70bda1f244538531131e0bec20f801526fa0222482c735004e2412495c735004e0684482c9e10589225e44b82c483b71cd401381da912f009c44b87350152278244bc0a910f301041628121824221e2449c0271da6319a3e4c1a10f9121e601380308f871f0c0ea898e89f32f4c06b84f88e6b1cd416247ef9d2a3a4c32d8e908e6b1cd4399873502ae24c43f74735804e21e439a47058832104a226c70526f21134217809d11a121e60138f28883f009c20f463b8c76150471d45398a7214c429988928fef131482545158a2a009c69f47ef804e317a1d1c3a309a9106e20d8c2f1ce20ebc73a441b883630b41d88e7288370eac20d47e58d4e1abc0ee47318a5e25ca397c1d317f91ca60e98d108e4b398432e8e668daf372c0f681d31bc91b2643c82108d170a441498d7084f709ec1ae4661959e195e07b899a8c270104090460589de4b022fcc6610cae38ba220c2351302292a21ac4e51f0d0c461888bd901b22ed2188c0db01ae3182187c5db14690c2e3fb8adc85b70314394427181a2328a129ca13141a480a013c027058908a6609818917c10856363886109de4b0422441e789ca0c2a056cc512729009e398872f03ce08a41978125024e26d462d82530dde009c49b828b0881009e9bc85ed054e053405681ef004d02b69bc80ad176e17e46478cc9197e2f1463f8215061d094e62d8253015a3df2129cc5b03ae324413f84348453049413887310e4a1cbc114831104a607a45b588da84531c1409382290a120b6c5828b6a8be742ec532860515690d9655b834315fd09ee0eb8d0c84e30cbc0e3425384a609c4705827b1a7509c6149827d1a35094e6bf8d0104fe3562110c4e30c264b1a0fcc4912491079e162812703f2079c491815712be08840f7873106b9079e398872f0416094c0fc81e7160e08a2129c1f90e5e079c392832f0e0a094a0fcc32f058a2c1448282c504e2248c1b281f884e31cc42f941f9858a1cbc093832f04e21cc40fc8441992202b470e4365824a049c162872f065e09c4398856903f224dc145893306c909c65828731120a09c21d1c06b0b1211041d14547814601ac2a345f99b9e32e40eb8c8885b70a4c16d45f3824e082a138c20b025209c209dc351027509c61388d1e8aaf172493e43318eca40a436442cd9c52348c13f8dee84e30cc4634422184e217ca0dbc82915b104ee08682cc8063317c09d8a27199e00c40f68cd1196e22e436b815718ae32ec9bc8cd3036e24ac1108cc1112e14c42b492e91996326c1398ca90bda06542fc8bc6827707bc0f581d51cd6379c0ab8e970276012c96c87e4827707bc0f58e6b02ae3a5c0ea8de7112e14c49748e0d04e639042f680d7189100c662f8a27199e196c2ec81ed196e055c9bc8cd31982155c1b081b702ea24ac44b85310ad24ba46658c9b0af604ec139868b1952403c29581a10d461fbc0188bc69257012c58b41b7836e24ac58bd2d9131d25be248896f22012c4e4a4884296172524104803504212c1e635827f23aa07bc6804271960e32641388ca6960f0a2c13f8c949247068c491414d855206540a640ad83aa07bc0564b0394d22ae41a28b00846b26144cc8345135102b66f280ad024a3442056d3791bae1574145827f1b7636c42f68bfd015a248c0a68de1052e0aa401c8d8903071fbc2be8183056645ba056c175034606546f08d89075e15f418780ad046a16a257bc0a10136082a551c15712b608321fdc3fb1199094e09482530a112a660ca927280f71cf403d873692d325a431084ac951f2a3c6bc82791aad2a3e14782751c0927ae4f58be317d209e45ef49eb93d6301c1478c0293d709d413e8c2893ab3b1400e4965827a05041044951a49a14220edc1db1bd1152e248847f07e2450c8a2854a8d130b143444947808e0eea45dcf830f621402457cb2904d9073e96e81ce9113494445792528dfb142c62546fb92b2467220fc6fb083e1bf2432c47725511ba637489d68fcb383413f8d3c8f8736d468a827f1bd11b7607b86dc815b20c43f880ad22b9137673084dd1ca109b61368d168bfb)) (q (ReplayFast.packedGroup 6 0x48c2848e611ca234cc0c488e30e4208c2047c015010e33b406880b71961021e00a803b1cce025c73586730886439424583ff074a02bc6b882090422021c3008b7f1172108c0bc808e815f005404b803b1cce02bc5bf88b9184a07ec1bb40af802a00ec73380971cd619cc872844301762e5c10680b7048e090c9018ae910e64a7c71c874f15fd025e00a8e5901b232c404b8247049e11ec23980b715b9025e00a803b1cce396406c8cb101aa33b406d8c250262391c02f803d012e24d44aa903d265e36846b88209074a069c10d88b909c2398204bc0151c32396406c8cb11cd60354676896501b6309401d8e67172e391c1ac80972626005476b812312ca107c02f803d0136111c32085090a923e2c1628695207a4cbc10481dd032e15d444a84290e2d025e76b805f04a64a9c50b844715be10a4284842b07a60f441bd874f0ede1c8443d408f8f2a3942043c0150b2223dc3ac81de8077005404780871cb200ec31280db048630944678681141d023e00a80871cb2023c06c8cb0811f00540438e59011e0354676408f802a00ec0fd8dc70432177c0438e590cbe011c04b808f184a02bc730857b241e06840cb8e191b420ad498c87c5105e1f8c1838ebb05ca11842d540afa5ce00ea047c01502a6021e00a803b0c4a023c61280d701a632c4676809b015e05646d08195033204c40348e191cc21c9472383590af6088c04381fb060e371c3e285df1029021e00a803b015e05646d081991cc2023c61280d319da035c6588097128e0a641ff8e5122ba154c1d7808682b300540478c2501ae32c40698ced0076087c0ac894705320ffc9c084dc82b300540478c2501a633b40988015011e30944ae87b31eaa00ec06b8cb103f6371c0dc80971c8e056412783390455056600a808f184a25747238e6b02b2189401d80d7196207ec3d98f551b8e06e417e80af043e034c676809b008e08b432a87250346386414d8a430a264e74905876e815f00540478c25015e36844ae87b31eaa087c0698ced01ae32c404b803b137e156c8c9824f1b8e08ac0dc83390cd902be00a803b011e309406b8cb1008e034c67691ed04b1023e01d817d008240f400a86250076023c0d287251cc2062c6d0817d02e2371c10c85df041a025c1d283cd015d023e00a818b1b4205f402f81711b8e08642ef820d0076010404b8625011e14941d283cd1cc21c94057ce510aa602bc51a83ff128d05f600a81711b8e00ec020809719da02640be8da1032e47d432c83a5079a3984728855322d620bc79e8945040505f600a8ced1b8e177c04b803b0afe4b9442087b90ab6233c3fc81a11cc238642a88aa31cd105c600a803b02e207ec658818b1b4205f40bf805f12a9062e1ed803a82fb005401d817103f632c40be817f81a233b20bec015007605c40be82b30f8a087c70c8041012e189402f81311c8e0d641288725034a46120bec0150afe386404b87cd045e391c0988cec82e3005401d8041119e39842bd81710342065c70c8da102fe33b40c58e690aa220bc15987cd02fa391c6ff8313028d062e504803a82ff005401d88d50f721fe42a888e51cd105c69ba803a812f00540ba803b02e2025c6128193065e39840fd896a812f005401d809719da05d41ed808b1b42060473083d9033d05c600a809719da03446584097802a05d404b817f1849025e0ba803b0082483a01dc0151ae200ec1438097030e309402f8211002a05d45cb85251cc205ec0c581711b41025e00a82d51b4200ec57b8211041225941438b97025a210c05b80970f7e309402f82c485ab005401d8af7042208244b28287172e01a4048812d087e0b16284889b0be20c5c3ea4097802a08441438d7112ba1f8404b4299884601241dd4287802a00ec14c8c25050e084499782d5002a00ec72c8299184a0a1c108865f04120b146b88e61007a2bdc5cb821f207a0e9442184e0858b069c9974287802a00ec14c8c251c32005402f8d7111860a1c0098d33007e039c011841f03bd0a6600a815381b6396201dc01519da00ec0698c24812f00540c681351cc20adc728403b802a13e46b882990076014c0318da102ee054c3d987a7024204d47288423079a4c1c0918e690d1634ca01dc015053200ec27c803d041235c41628e61010a00540c48555074a120c1e6916b0f4a025c728417182e2386214cc015033e33b201dc01519da00ec0cfc0d51cb100ee00a84f91ae200ec0ba8299033e018c7308555024202dc4f18e51026a1ebc3fc868322d50a6600a803b02ea13e4104809d19da35c46d0805902a61ecc3d38b13002a04d47288423079a123201dc01519da35c401d8da100b205dc0a987b30f4e0a6409a8e51079a022a14cc015161500ee00a84f9007a35c414c91f51cc20e941e68555031245ac728883100761e9c5858e9889f300541084487874a46821bac565146d0cbe00a8193030e39844658d7085ab066c6d042c5802a19ec735417f802a05fc0c98da11c0239820f2c01503ca449a145c015226507960f281eb18dd0a2600a8f42808b011485b426f802607720ecc1d90c1a183c2f486071f0609bc139c01503a109be26485e30ec6014424341d98c1a179c30785e30c0e14bc0ec9049121e06d42f385e90bca0b547c18015254507661f682730c1a181c2f285e70a5e183c2f4863704de1b4c16a81d90289) (ReplayFast.packedGroup 6 0x223c4fb888d24660fb4086813d17064d7c42587e50aae1dbc31f868108aa13d458a8fad157d13d627a92ed06720c8c7a889ae89eb294427a8abc868b21c4112857303f213b444789f7111a4d7c0fd92230d3204f406e8add133a2abc27182eb20de216c935884b0fca3d9c1a2876f0c7e160c975488da08647043e84225a46604342b9813d1da21ac43ea917f111903762b981f90d3204f457c89a709ca3c64579812b0152256c02380b1016e2b8423891eb102e20644118f3b10061e4c06e8ad509da3bf4447836b13ee3ebc75340dd80f2037405d852110521f441998a6915722c0411293569587004c2a648278992209a545c2fb19fd28b633a8677145910263ca840908552a1601e804109f1230e057818910f10a0608288c307620a043014a4b89f227e40ad4945928a0a3c14881eb18b1086e06b821a945b1e940fb83ab042d0c2e1858471145928f600984e694731d9c51c48ef8eda43aa145c8ef05161cb427c48ef91de0744396820c94733efc38789f30e6e15ac35280130a81289e864812a94430fac82a4a1d896e0a447ff411b82362eca50dc0c703bd19b6855815883bf286c0ef866c943707b490f453989ae12ac4d841c9813a2a140e4418b8912062a00ac0150a71180e00a86029433005458946d7802a1b5a509c0151585259600a89648bfb00542fe41cf802a073a4f5c01513d51e1e00a8786929300544a449d5802a27524a8c01512a122be00a88ae80f7005403d4969802a25a23afc0150ebd0c6e00a831a90ef005443b431d802a0c72273c01509cd283e00a8a208ed700543b54941802a250229bc0150a6d1c6600a871891cf005447349c3802a270a4b3c01512cd258e00a8962941b005490648a5802a2292360c0150d81282e00a8b7292270054489401d802a007228bc0150a2d0b8600a82e0881f005420749fd802a2e622e6c0150b9927ce00a912e93bf00544ef45dd802a17724e6c015139927be00a8b70909700544254837802a20da4f1c0151f6d26f600a8e3c901b00544064805802a20124dcc015137926d600a89b8935700544d5497f802a25fa3f3c0150fcd25f600a897c8c7b005431e4267802a099a4c7c01520391eb600a87ac833b00540ce43a7802a0e9a4c0c015151502ae00a80aa80bb005402e43ad802a0eb21b9c01506e51dd600a877492e7005480f496b802a321a4afc01512d5255600a90a892a7005463e4945802a31ca49dc015127524de00a8ba6926b005451e4933802a2db2498c0151669083600a820c925700544f94905802a2e02460c0151181041600a81048d87005436148ff802a4c5a47cc0151a3923de00a930c91cb00548b848e3802a23fa46ac01511f1187e00a861e91a3005493a426d802a09b2467c015209d232e00a91e0918f00548e548c3802a352a45cc0151435229e00a908e9147005451c4897802a42b244ac0151439224e00a88a2912300547de42d3802a0b4a442c01518f521e600a8d409083005459c4815802a2dba3f8c015195d1f3600a8d9e8f8b00546b747c3802a397239bc0150e6d1ee600a8e448f6f005472447b5802a32aa3d8c01519cd1e9e00a8e128f4b005472a4795802a307a3c6c0151b811d8e00a8e4e8e7b00546cd473b802a393239cc01517251cd600a873c8e67005439c4731802a394a397c0151cb51ca600a8c268e4b005473146f3802a32ca364c0151c351aee00a8da28d1700545b2466d802a35da32cc0151ae518de00a8d468c1b00546b54607802a2f8a300c0151abd17d600a8b948bcf005469045df802a2f5a2d5c0151bd5157600a8dfc8ab700546984555802a2c9a2a8c0151715152600a8b9c825700540954207802a081a2a2c015183914fe00a8e568a4b00546114513802a385a26ec0151b3912fe00a8cac885700545de4429802a35b21edc01518410f4e00a8d8c874300545f64377802a34221acc0151c290cbe00a8cea863f005466b4319802a0c7a186c01506310c1e00a8dc885ab00546e142c5802a336a14dc0151b0d0a4e00a8dc4850f00546db4259802a2fd2129c01519bd08c600a8c9c845f0054605422b802a384210dc015196d085e00a8e5e842300547324209802a369a101c0151c3d07de00a8c2a83bf07a401941d1802a14fa0d1c015064a39bc6bb8f89052648a469b4193802a064c01981d71a1d067e0f6872e832707b4394418b836a062c00a819303de32b20c9c1f70619062e01981eb1989060639889f882ff00542a2417d802a07bc6574179802a445465b417797f2376a0b8c4f10b6a1df20acc01502b20054442815b0e4628e40e887b082b7005410441599e862212036c3a109aa01b42cb4153802a1c544fe40d5802a1bcc37b873c800315f478e87b500023f12063c0152019000e00a8002815f00540c081771add00ee2ec803a812f00540ad408f8bb215fc2ff92830c65021e1a785208077087c25f4033802a021c67680d1196202bc05b8015010e33b40688cb1011e02bc0fd8dc70132085c04b80d3184a00ec73380331cc239ac339848908660f6c6d0805911aa1edc3c680c6815f005401d8e67012e39ac339823304862dea047c015010e33b40688cb1012e00ec7338b9704120274382808f2356231a047c0150076399c0438ced01a232c404b8209013a1c146b880d3184a39ac3398b97011e12341d283d9079a))) (q (q (ReplayFast.packedGroup 6 0xeb204bc0af0036025c0c3818f084a074426084f10ede3cb483390ab1aea0be4143418f80ba180c04d842700921c5c54181ff05a902be0578679030e216c02e87f7084e1d841c184c3072e173a057c03d03e242fa00dc8a10366063c01e80af09824cbc1db81f10116006c27883d70a4242fc7a381591d920d8a057c18f0116063c03988a1041e02bc0d981230152067422a84250cf20f3477e83ad102a1ce4139868b049608042008510875b00f47c1864d072b1cb4391801324b6187436082138a361dba0cec18f007a06741ee84cf099219320cec18f0246109c0ce8534831f061c0c781d100ba0f947928394831f061c450820f015e048c27687a10c06115433c818f0402084c39683ac83a3048c212867903a2288a107c1b320fe04fc09181870a9a115406d805d0c06155404d8069084e0124107454d830e025c09188a10a9a19e40c7823f0ac1153609f805d020a180c2fa809b00d202d405b820f8ec21e842b68f83005213441cc854d119d063e09184250cf2092c0c781d18f42067639688ce831f109433c81230bee02a477e930f041e314439184c11032142440183e91381061e02285a103a21fec30140979142025c0ce8ee70dee061c0c781850c0d061e11781870c0107660ec8d5a815f02bc46187cc90b713640e8ca2d03a11f4e3948731075e1c9239ec3a10e7a0ebc3e6460387c2180c022436382b61dac1b147878e2a236a3bcc3af0089016e451878700b51da6755881910063ffc076840e896f02d43f444699e5225c43b7440f88d212dc1b68699081d1c661a887d120861fa424b8b828dbf1a4428d8b830ec91b6e0a28ba1060217d236ac0b70c4213e2361c07f00891a8605b820c8d0b0e5c02246619faa0112151c103102e206c7d38f81054609dc84141e785b2079a32bca17142a2b720b4c1c1037e05a2316cab51fee2aca006c13f001a005c03485208c13281471543fd87fa46aa2c1cbe507b609d4602455785fa22e22a6ca3701d5152e48f88a28a934de427c441d8c2e4de427c9379083914765248b02883b1074282803502b11076213841d1292014624880511e8913f6282889103f113d63b683210e6a004c35486ab02564b748648537039a0832273c6ab0e6d0a0614084d987c20112259c6810e5a1a12254c5070e650cfe1ed8c2f05fe3012178c13104a5074650686790c05068e00986c2821f11e490c404585e2043c0d1804511e21c3c3b4824509ce1cdc49e81d0808b043c1788a3d008a227c1918a3d0ed24bcc17b820285e30bc419f410f808a043c28e41a385e2043c254834f03462c32254c715008a08ec178810f14f229d427a8a0714ed123e85789d4844b1c547d0825d05e62d542968224821f0114087823b130d043e022810f049e0cfe022823b14e9043e0228013021e153419f823b14e10cfe087876d09523c6434c871885e3093c022422583c649420d1c5490089043e02282250965011627e84a9067e242c2478acf0a9a266c26c8fdf103620440d18ad509ca2b5c175906f0d32043c565850d008a49442ab4045892219e41908723119e245c02281e4821f242c2478acf0a9a2b5419f8ad70952266c27282eb09b23f7c40d881120de1a7435086990d6a1b7c7c088171e761954486890907fe152c30b89e3021e1c1c3a1857b0c5a3c3c3bc883d106217ec2d480331ff20bc226cc8650a9625620d1c4a9067e242c2478acf0a9a2b544cd84e515ae0bac0d1869920de216c7b392eb10ca3ce44ac41a3891e2b3c4a987351e520c8430b8aad122e068a247c4a909b2142c24c8eab103216b42c186990cc2123a2c1c60915aa12a4285833f15ae195c5568f290eda2b4c5bc860915aa195c556890b09523aac4cd92510e2a206c7c0810d069620a42c187d301421b744e782f316aa047c0f146578c122b542548eab10363e0440b8f3b09b2142c19f8ad7148a2a7452e903515a61db4830899b0dba273a304c4a91d5620642d686571d51155e556901514b90cfe19f84fd95a608fc52e433f848a08cc52e423d8d321cda112cfad0daa1cfc25482250caa1dbc19f823d149d0cfe19f86b51d46206c4088f6d0db50cfe2718ec3102e3cec8498986844b1b5419f8fad04490cfe39f84fd0ede13f425484e31e5221cc34c82ef20de49ac19f8a748a931c5427e84b30eda2454193854911b6074227ec4f509fa147611d8a7889fb12a427182e5048625c434c906f10b649ac7b3833f25d621242328a6d0c12043a27ac6d509f912ce11d8a76895329cc11d8ad0881b141c09343f7816a12ca1a2c3571cf1089611d8a4e821f043c566415390363e04479410f847629ba06ec1531d3500e6438857303f2043434c813d01520fb40239233016207ec11284ed1dfa223c1b589f70a1222341f48583068a043c0998b8310961f942ab876f07ee1a0497f8a29007248b435982cf01ba1154254850d081a1472254c4f5158e2c6458f8a8d0e1a12a227ac5f309ea3eb431fc23b14a913d64db8ac9064628ca06ec69901ba0c2c67485f315ce29948bb8afa821f0434087434583f615cc0fc8871044a13b444789f70b06223434c935f09ea037456e899d068a0bac27183331785160e1a5922289eb21c41128efd09da02c491980470ae607e4086813d09ea043e098810f140622f415d8efb077e0f040d744f590e208942b981f909da) (ReplayFast.packedGroup 6 0x7846ea422da0c61dba092c45500360f84026812521460c9c185422b997a2f0466183e10ef108a654787b70c1a09f42ae41298b6616f41908128843f13a43cc849e84373e043ce8a1f0229083e831876f0ccd0806573862b14c907be53e8af515de2a7c57284b114c507a657d8ab503bf268c1a18aa083ab25ec0fe40d59812035c64d40c78eda075c35486a50026031c0ef84f503d20354343867f0c7a02dc3998837090a14140ea41e983be13d4063876d03ae004c35286a9016e4b7429b8837139a3c4468185c50c7a12120efc0c70eda075c018895b03bd031e06381d70e4e0c843b686ab0256289c473811f13c1031e190876d018d075e3b687350642075c063c3ed018d075e3b687350642075c50d41db87da075e4bd896a83ab02d405880130d221e020c8cc4d01ae2f220c2c8d1101900ae0158191175a06145f341d3875e074c0f68dd683972fe40f088fd1cf506e662383ab1d0106ce1d883a9186e07845fb418f8836136208dc4df02350626231804482fb1b2469582771bed05ae3b786ab24a1033e6728c15019e32920aece23045609e46f6414789de04de62185c281570ae40b5409f8462035c1174093813e1c1201ac2fd245100be04e889a805b25e4095401b805e00d401684270ada07642d087a109da124400983ed018e19d400d86790e461cb46968e9f0c4501761f1804480770bdc457402d805a180c01a85630076000c01a802f00ba00d401785550da5017606d85f50da500ee01a8675042e036c0fb402d806a00bc01684250ac619dc0ec4035806a01740178051015500d601a80330126017401d802f01a608a414c80aba70200b201ac035005d0176090802e807700bc02e809b00762524055403b805e4e0401d41298a66049a055c84302b5024e0eb825880774de4301402f805e086c0c3803b012600bc02a872310cd024e01d83a7041a0284145812880770e9c01d820d011f051c44484f880770e9c2a5802f0076015606b8840807715bc01d8f831ab500ee01781870cf2086a017c3a7030e155421581ef03aa00cc12c85e90142072c01787bf235500be20b91aa805b091c119824314ce180c016855503ee19e401981d7006a0962016c2410c06034c00180010cf200cc0f481d7005e00b44a3815b12921efc049402d88fe120c048802d008900be3d8832f04520c7c1d792b30013120c0224005849e2c8a000c08f031219e40028123000221c420c814d129246aa000c189000a023c33c815b013a28640c486730cf2001404781ad0066195400483a10a4a181c394857d0bb2087c00084e1108e0ee2004c03300121f3439287c512ba1f842cf40098066002435d8f1f10f100260ad809d00660024017818d0f5e14a43fc89ff11c60e941d78349260e1cc2017c21f0cb1002602a815d005e1962002c1890ce6023c0028423090601143e9873d07fe19e432a80090076155412c803503f500ee01985d912ba1ecc409802d03f6076c2a785fa805b0a4c1d7878c8013023c0c484230906011439e86730fa6087c05583ff0cf200cc32a81b303ae0a840c7815d0ab21d8a002c08f008e062433c80330ce619549598137074a05f401d86bb0f9a0a6c2ec80ab0a4e153c09c81d70432048c41788350ff20ddc79e87a30f061f2c8c0918b0c66094400480050e1a0ce4295802d0d723cba01dc0d30372176c01d41b981a60a4c18382c5043e0eec0ae403b80aa075c0ce8725065e257401d822d0f663d540dc833902621ee20cec1d7033905f61d0852504b2153c0eb830e826f01147a484850e7a1f4c21985d9015620fc12c821f16fa1f8c0eb9318811f062433c80330ce6195427c817d040204dc047415d8bb2153c158851e826f035c3f886f30a9e1764520408f874e19542928729043e153c2be85d9026e013c047897d074a45ac098882f0ff2151415987a30f960574319833d04a1023e2ec857d0a9e087c32a83ff011e17fc0988839107a14a42a282b310661f2c3a0824a826f1ca42ec857d0a9e087c09b87950812083c1b0808f107220f4294852b056620cc3e58709049705743ec89bb04a105f60c48679006619cc125804502fa07be0f7842a82fb19e4019817d075e035c2a487b4849700cc0be854f0caa0e942a482010afa16a441788310566204c10782330a3d083e3ca842b12961ca2100c3a101ae22120f8c0a30a6623320e8c44909f106762a78a348313180c02e81870092026c0c4813d033a3d245c690a309da4bfc889419d8c06061c1f680330caa0ffc20e81fb031e036c26e853f0abe0b520c7c3a10a4a157c12c418980ba061c04d81ad00361a040ad8189116e02da0c4c1ad030e006c0ad805d22c622b40c485552355062606d85f52355061e0c380db01ae12fa0c3c3db01b210aa092cb8d2526150c2b8812482f728c449d414585ce01dc17d822e806f27744df863113a500be0a2802f006e048c2ef866312ae13820a2c57d02f643b2057c76f012f1c3c093401b803619d409180970ff60adc77e892f040202d405880af0e5a0dca057c6750ff610947c183950b12004c3484097803619d42b18123114224bc12580b7012e279c2ad872d240e4db43e1820109361cea04bc24d0492195c0a884290dee06141ac401b803602bc04b8145030e24bc05b418791421fd416a82930c6e06245414145884a1fec1eb87f5028a)) (q (ReplayFast.packedGroup 6 0x29a044cf490aea2e3409e802f00f6212c1cc804f09da014401889ad089206bc2c9813d024901ee09e8575171a3d24276808f006200bc03d89ad089206bc04483e5025600e41f34089806201ec2248b8d135a04f42ba804f1e9201441de8089027a13b4092c02f025602c43e74089835e13b40444121a412047e32d86631c6d02262c987e509a61c8404783fb011235740b182bf140502261fd859309a600bc3a98755011220341988a028113068c034930321f101ee09e8575171a013c7a484ed011e00c403d8089024e14cc2c981af0ee1022609e802f0c1e0c84109407b8062013c5c68f490aea41a402880890e4601ec04ec02f040a13b409e877d07ca1a5c1cd80e700522334051800680f72e340279069027a3d241de8e9d01ca0274033807b005102765c68f49077a3a7401781fd040a0c84027813d01234d148eb8690811341a409e84ed011e00bc09392510e1e1c44299922907321df474e80e501121dbc339806d07ed022610684ed0efa0e643b790a30ce6165c04883a7111e21d404482790322034c600408f805e1aac360870080ff1b3426a407b81462332018c07b008601fc2a185710062049c9288505011e4324091809c820b1a04328815a811f01ec021807f0a8615c41c283c107a200c4093850524a214c447c8265011627ba03fc07b006244e40218105011e26b42b88fdb0d56128c42a83c100fe053c17d801904da3a6c5948715063501fe01780b100fe004c01486ab092200bc0838f8b0f9e047c483884b24c2177208fc013005e1c8408f876f273a3b64366880525e9047e340815b25aa2e12047c07b0062049c928811f1e62023c822411f8246041603d803109f102766b1820a811f00640ab408b855a491a03dd36b0782010c01785350c1e00c4009807b0e5a26b435587e50116027443a808e813b13b4248888e811f080c6b4828d1a5d022e017860f00261f9435584ed0922223c17b407b811e004c017808b09da3dcc0098491005e187430782f705ea01ec03f8723134a039401483f70139023e2768f730922023c059c1f30a2e426a04ecef5040d023e009803d805e022a018d139008600bc09e857500a22e347a4914f09da0f04018860f040a07f446a87c900fe00f404288750117172c0868e9c810b1aac43d403d805e0814627803d025a3a7201ec02f040a313c190860f09da04f426985cb0e3a04ac2e180a30a120cb4391858d089606d4719403180623d241e08043229e2e34028813d227200bc01e89ad08921aac03f80850e2a00e41fb92f51f150216355802f027a1ccc74f83f703f613b409e80390f9e3e2c97a922311fe05ac3ad8680807b00c45c6812320d100c61068f49171a13b42ba914f00a204f489c802f08921f2403f812b135a170c09380a1038614cc627887b111e21d2017c03d038e00f4090803d01160214093802f24a2023c542803126f21c5c33e8a7b10c230d40d086ef219209ea042ca09011d00c601e8085024e00c49bd4085807a2a8a018c08f007a048c04589650062060c54280b30d221c4439081a1150a259404e8085003209a413d409d80fe30d43778a028117022c04e803d14320724045c031007a023c08f87210116056c2f6812304f5022e018811f0e42023c01e815b01161c440c1810526f22a1404288950f7609a2045c031023e1c843888105007a056c9bc8183011e00644bb889504d2056c0458123034209ea08fc03d023e056a082c03d02b60414387811f9546049a082c76f006300f439987150062258c0b04031806200f604786130079016e523887305b20b7c57e403d80b642ac047803d0c26056201ec08f007a1c5c1258613011f023c50d811f011e0414092814d0cda42ac0ec856d0ac60a0498288ff0edd0536047815b12921e1c092c08f024a1c4c3918a4a824b047c0478105029a1fcc09281590ac60762092c11f011e041439687f302b209cc92d88d700920a04982876f1e5a410c133411f811e016c27c408f824a023c0bf8125023e1c8c0bd417f841a2224226417b91ce04aa047c125020a023c2b791371ab6284c7c1408f824a08340478125023e0414003817b0ad215d42b99305015d05ee0928007020a12340c5839702fe083476a817b024a001c082811f091a04f43b7827d26f24c12092c1c907da256c36b801b0522048c0c9411f824a067c04e811f039d067e0928105033e44dc399829b1135067e092828b11f61cdc050889a824b25ac0238966820b0414092819f0e661c4c38a89f902c1067e09281050242041409281c50306006c0cf876d03b615a42ba886303a615cc36b85750ad2006c02283e104b21154192832705222ad455c8fc11565076e4878124838b049408281c4824b071c082c01b064e076c30b8a1b0cea19e409281e5215604120f2c6fb06160f8485187a0824b185c0ed801b143619e433a872d0c2225140f581e5009a04941c341db8c2e0a641f6822b0cf2076a115d37903d7006c1f0824303d61bec115429b814223ea14cc6770c22006c1f688b326f2248c3c485c7008a0c440f582831942327c1d58bba85272fe41d483b117ed0a266ed8dd507562fea13ec8c10ede16d429941c789f2083444481c684b313b449f424b84e63a7c391828884673a1c1d78e7e8397072c00d41e18846150a0dccddb1d06078429f41b3803606cc50781b90756) (q (ReplayFast.packedGroup 6 0xfbc3e8802f0e1e410c8b182e10196111c3238a870a120fdc24a812b03c60e2410542e1826e054c3e8870f2086458c01782e109120a6c35042e182a61f4497f81370e1e410c8b186250176480c170831f15821164562431f82a61f443879043026e458c97f82e1237e0c7c50b86da863f04dc0a987d10e1e410c8b19203022e4bfc1708b11150246fc232833717410b86017815910e202dc025831f01fd09264d9920282a7054c08b81372559054e08b887302a6291a0f3c873022e054e0f3920282a33e147ef41378e3623fc4828873022e480c09b810d0d9e1f44821889304ba0084124823b138e05445489295151212441a682e103ea21c425292a482a323fc38d90430bde241412d825d11261b3c179906b109a3da430c832d004600fc4988a8480eb15f403a8079129d04de523934d022e21cc901823b15223d8401792030206045c16c847503223e5c40d88491fbe2a0422a80b70456095a08bc15315fe480c08b8ab710e60d9452381510d8e0d8c57880f71d563c6440b881b0d323cec7c086dd13b20bcc5339089097a3e3409b4363822e054c4398365148e0544363810d24062bfc4308fd10b4e0dac0768a6705b62ba434f868482a3054c3b7832102a1054e490815315e21244017870f0b9a23340a883f107e60fd405b82bd10e2170c01684a50fca042c140818300fd054e90188730e1e4a5478c8afd0d321d9c39b413782fe04943804117822e0d8c08b887324061c5416284e71e522b7c5788699142e3e7a08bc13715fe045c4399203105204341a58921273a1dbc01787151402299c0e082db044a2ba44ec8821088a01dc2d386fd15e104de08b8f050ece045c41488ff01421b3c44988732406248457e8151252a07d446f8af1094a124409b4117822e054c3b78a4706e62bc443993a324050dce4398a470e2a3f4435580ed24060af445a8ade82a70b1456f8363148e054c2df8af082a721cc901815310910d8e1628150822f1c6c1b1903b022e3b1c265858d1ef605421b1c71b120a1d9c0a8802f057a42bc46f4169862605a21a1c60909b10ade15b8896810b13bc0424339805e11a20cec66303390b8638d896e82e705cc170432f805e1e12053c347014d00b614d802c865b050431d43278d8e1812190c02f13850c7e14d897883c301240f0431d805e1b520c0c18103f500560178014862300bc4b44257805e095a187c02f12e10c1e017896c85f300bc45242f5805e244a173c29b08590b56017887083c700bc0f141f5805e07d2162c02f12210b0e14d8732857b00bc4704245805e091215bc02f13e10ace01789de856300bc34442a1805e183a14dc02f0c410a660178320851700bc30e4281874a122a13ec3a509e509ee1d28384808b0f94022427987ba0112139c3df008909a61bf804484cf11f4022425989020112125c3cb008908ce1e6804484570de40224227879e011210ac3c50089084e1e08044840f0efc02241eb877a01120f2c5c700890206040804483b716e402241d98b6201120e9c37d0089073e1bd8044839316ec02241c78b8201120e2c5b50089070e1ea804483770f0c02241a387b201120cfc3c9008906661eb804483270f44022419189da01120c5c39b0089060e1cc804482ff13c4022417b805e1b020b8c02f106d0586017870313e5055e1198c44829f042494c414d899248c2092c5c9008903ae8e38f78814f18c49c5409d88ba438204bc02f0c42025a046c02f063901ee4458ac0807b43140954039806200bc09e804f0aea01445c68f4909da01ec1678449129a065401c86ab0b9a3f44360821501da00f478688d9011205c41cc859708aa02348b181fb03fa049c9d08101025e0244047c08f01a6035c6294091888210d454b408f977e03445e7408d832a25341cc859702e21aac7e88ac3027a00bc3c0808d040a4394048408d82460832044c02f0a66022201ec02f009e15d45c680390d5649440fe82050e2a01ec4a6813d0d822b0c7e88f49006202741de8e9d01ca13dc048403980f60bdc5c6804f0aea25347a48051006200e404683bd05ee04f401e408d805e081430784ed027a1df41f280070a66078c3f285470a1100e603d802f05ee2e340278575129a3d242768051027a00c4047808d0efa3c942998509024e02944d680390419023e5c68f4909da15d4028813d005e212c39a808f24c102367a483bd00f600bc17b8b8d027a02349ce80af1d3a023e4d6800b025502367a483bd00f600bc17b8575089204f4339838b0a66049c4d68039025502260f1812680f700c409e8f4900f6022422485c7033216e40178b8d0d4e078c2ba81dd0d5627dc425808d03f606ec1df808f09da014426a80a71d3e26b476b902101d604949ce8264824b00bc0fd82c310ea06d41618d911b7237c41138e2081d72e347a484ed077e014426a804f027a1d5415e80eb005204c48e840a792aa3a94911408f8aea27dc0288e9f009e04f4348408d971a02247a4807b089215d409e802f0b7227dc35381e300a2083477a882d1ac5022603d81bb009e15d47a48b8d027a00c40178449207e171c2dc884b0a66049c3078205000e084c02784491e9215d45c6813d0b7214cc83484ed00a23bac04680e51de600a203dcb8d0aea04f4018802f00f6212c0448735131e08140fe8b8d1e920e642768051009e04f422481af0b26) (ReplayFast.packedGroup 6 0xbf40c0823b039609c467141cb8396363c63c87bd1b29072e8b287b31026148c67280d11949060619487df0a52148c6728e35043a36520acc0130fca09bc79b868d06de135205cc2f101a208c204bc02f016e0c4414d80850e5601fc00e8013001300241f8828107e6140c27d8973120a04bc3b782630dc60b1c296408580fe021418e81f50302112417a408585361cd415e87130a0a07d420680970026005403f801d005e02dc16a872b06d6013405c80850ede11fc33d861f0112015c6b192e3002e4d9c1d3832302b205940d782cf03962b9c57d8a6511a62be20e5c40b134e26a44cf902b1309056617b887506a607a40ae840b0881021605c82d505361034017872b009a03b405b82bd0e26025c0fa8013002a11540eb856702b20e04042832701120b3c0e589a5020204b4085812f01224d9c04741cb873a0a020acc2bd005e02dc28281f500fe289c6b140b985aa0a6c206802f0e56013439a82bd012e004c0048263045607ac0e780af264605ec9d0408d9a4e37cc13b851280ff0a6c01786a08043004c38885330d62060c36293232741007600e802f05360b1200ec01d0012099c0e5868f005e01fc26084c504c605fc0c886b11da205640108d6301720c4c828407f805e02dc03f829b09f101fe08882c3022201440e58573003a0024133868f002610541f983f503ba060c03f808d0dc61bac327805d0b2e01b4020829e80ff1dbc768807f220612ac2db90ae858701440e587210a11014614d850300a210ba00ec29b005e0b0c38a801c8587072c01782c306c7121c43842c3853600bc161872b07e20a02161c1cb005e0b0c281861f09f90b0e16186730cf622440e5868f053600bc00980b710e20c7482c8773215e3b442b992730b864aac3ae434d8ce62c22162c2c5003b007443841cb8536072a131c17f00121dba0e5c9d505a906e62b7897481b7016c233845508f2036c0d9c24f047e29820bbc4d9031e11e418f817682af06cc0e581b8811711e40ab406b884200e2033cb05003201ac0338263011648b219ec7ef0cfe016a19dc4c709a209e2197c46d08ee2b72196ca0100ad0c7e1998301060b26f402b42e18602015a16fc23f14bd0b660f2805a848711b423b89d7048602dc4f2419d8bb6067212ed1630895054e4fd868100b501ee6b1820c80af015c02d82d900f6015e0638056822300bc05b405780ae0b8403d4057822223b402b802f0e1e097405b80b500162abc3e890670e32054c05d862508b22ac212ec111048a016c387805711da0d443e89067027604340958153017618945c191c1155e03b423d8459092a18b4558836b0a82110c145840280af097455c8a9505be1adc275811105c2016c0a98f650e1e015c55981911f2e206c761405784ba0b7c35b8f65020613ac4758eab0a16174c40b8819103643fc40188111fba3ab42ce859b0d321a6c24d82bd024e2abc2fb846f00ad0b86122811184ba044455c8abb09d61ad4017815305c2016c14c8a4d05b62ac44818aaf0a1a2124238881b1f020c1454a835305ba442416f833b196a096486088f51ced0c160a9825d02222ae4182929515650c16086815304ba0444170805b005e2aec52682db1562240c557884910363e043ff881108e22ae427588ed05de265c83842ef8922064412c868509aa0a8c0e4874a85c3044416cc23f149904460888152854709e401880448223296c088823b14b10446127825d05de08ec35a802f09ca016c16c8a5302220a640c882a314a211c46748699024e3dac389803911710b6694a825c854702dc151427b808609ea163c18309a9029e21d80a6825304a402d425d84ba266209dc7d1005e1c3c04b887120861dcc8b182c702762a640ac40ef81de1f6a168c1e30d5e1cd2158c0c700b50a8e11580090861097611d8982849302dc03e4225848a016a0f3c2590d0a09e20a9c63f1569045e3b3870f0e6d036e342845080f7093c02dc0db148e480c439811700f6016c08b823b1525036e017805b021a036c1a587151dee28044bf825d0382054c3b7833906420cbc96e856b0f3e07fc0fc812b07fa1294858415381b600bc1a58a01038227f408682250ac1051e2488146826f05fc08ec6850089036e08b823b01b603b402d8873022e0b8c9018a9314ae0c8c18240db805e21c408b823b00b6480c06d8a8115262a4452b8a1725d9036e08b823b00b621cc9018fd1152640249d38a5680f70cf435f82d109ca2b6c79a82a32185016e02d813706a2291c08b920310e6139408182d900f604ac0768153217210d404b808d0efe119434c885d209a2c6a03dc07b0a061c3c017887300b6480c45d80b7024e24dc34c80db10923f7c2328b1081b704dc1a88a47022e206c4088ead04762a4203dc70f005e045c09b8351148e21cc16c810324061394098805b119a142403d80b7091231447f8881b1f02047406d80d3169d01ee08b813706a2291c43982d90206480c09580ed02a610d422a82e680b728e403d805a82a704dc1a88a47022e480c08182d9086a08ec124405b826e0d445238333022e480c439805b0262139408184750d0a114422a8fdf086a205c40d823b1f4e204454886b7256227b203dca390e1e00bc09b8f470c8e191439982b10e6e0a2c51b807b0256081447b407b81da04dc1a88a47069e480c439805b03ce01ea09bc13702a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5040bc88fb003a008401f82ff00461f3a012c003099a002405285090e420092028c59704dd0096028800301ca04342668009014a142413581410246042c26984d10202131c0768053007e1f3c041936703ca00943d6833b00aa13e40f9866b005e15b4167819b0b2e06fc250805704520c8c185809080ab0684627870110e90096001810b007e4d9c26382330049014e028800301ca04342668009014a1424135812309a2131c02986430cf219ec02e803909f1014e0918c55000e27aa028c003099a002405285090246042c0da848918aa1c84780803f0106014439184f880a3134c26391370342069438080ae805b494404840259ed64c8a011c057005e06fa010ccf11975007666e80d11935000e09981230006005401f805f241e4d9c00e81a1114613e401080230cf219ac07380850d0a250402940218266005401f920f003a0684016805f26ce000c09188a30046125c073802102fe1b9c26a8213042a0092010c0a10ede0bdc77b9346803b00b4010801c805b04cc00a805f007e4d9c90780030246079409281c7034a076c3b7832b114613e414d8533014217a43f686de804304cc00a805f007e483c0918197114613e40508023242a039c77b401d8266005402f803f26ce0084091801d010a032412c806c803b00840288015026600fc907805f26ce000c2d78497005a007402a868525fd007602d84c502fe1dbc107801d0e1e2e0a02ac27900122e32016c03f042a066409e801f092e1f3c016843f005e14243a6814b0ede1c840bd40518266005401f81ab241d00960128133002a017c01f93670006048c0738497003e4bfc342805104f2082c0bf8f830ede0074391828b0dbd01460288fa100a5006e26c818f0c060c0417f82931b5d005603d801b00423cdc8648003024604cc00a80cd09f2228c02a872d080a0a3c59080d71661015690a85e900b6004c02884451f423ecc0738b8301d61dbc145871d09aa1bd437c81b10009005601090c924260e2403f8133010a0e2401092130096048c001801b00f60834186893500ae007439184450a1210fc00a805480f7006c01081230266022c03d805681173bdc90982f880f7432417e8325136a0e2414c807a80db0a6417c820d0d02484c77b865080a713ec12e401580360074500805700a6000c01091f90029014e029805a802b1cb45008057003a016c00986db170600540368693066213543b786f50df205fc0c7834300f20d5411a406d91b2207c3b74015854228040f1806d09b200540c7879b00f21102042c0211e6e43249d2405580b60cfc029ca1708f60c8c56e40518e2a358a00dc0510246061c2aa80211e6e432409980cd087e142438a85550036015c6b189b52426282a028c0211e6e432400181230266061c02a80cd087e142438a8d6306d100b600e8488801f1bd437285870745000e091802d007e000c5a380d71659000e099802d001e004401f8085000601340108053060e3bdc01781c100b60c5c80b87bf00a21cdc1ba879f0de228fc8574053805a003c0088a010005014604584d88007025c001805100a61dcc39b409780ae14149b180531ac624ca029c0571ac6014c5f74085805a0134091831080a3015c582805080a70c0417f8db4805b008401680fe80a32e2417f8ba2805b02140168021024603b4073830d00ae24cc02888a3032e06846d4805306b60a14531883b14c90146186805700a224ca042c02d024624d2016c133005a03240658023092e039c03fcef71ac501b62b381db04fa161a029ce25060236fa028cbdb05fe0352016c13325fe03fc010c123026602ec07d80fd00261fa4010800900a212240da802d114622c4642402d836a122402d8217190a0d140d9823f25ce297c53292f708b1008601087670059008607d8133002603f43f4805100b61dbc00e870f091223348e0888d014621d417b8ff50041014607d8133002603f43f484910246002414c820d0142358c38a8950809f0a64106402d8266048c56184ef002603f400e88610d5600e4016817b00fa169c0a3818303e100b693882b3041605ac2f8401582ee180a004c00902220074063801505360b9c206802d0f3d0056004829b0026013c00a81f5057a022438990ef0aea22e2027c009005e013c088836304ad013e00e802f00a2079405b804e80a300741228009053600bc0a9868700a2240c3294051803a002414d88ef045640b2027c0090536074412b40219c5a1994912401d801200bc05b802d053621c4216840d04ae121c0278f37003a0c843b78193044e1e7c1f98571146e1ac41fa87fd0041013e017829b001202dc438842d07ea103412b84870a06007401685710d621a34190804d264613540c5879f0ffa46f410383f3146e1dbc010c905027621d417b805b019a410406d80cf0bf238aa00ec009053600bc00980b7085a095c016850307e612a420688710a5a1bb4371804d090e060c99184d48013021401780b7063a15cc0288009082a013c00e819f045621c40108508803b0024042802f06c5002601780b706220a6c438872b010a01fc00e801300a61294376827d0011014e04b831d010a0a6c017887124e605d405b831100961cac1f983f120b212b4028857300fe004c1ff82810caa224433d86730d2205642ca879f093203ec2e1805300da1b4417b8875035e22c429080b909f6) (ReplayFast.packedGroup 6 0x540954049803609a402a825900b615b412581eb0466067c010804900a610fc031811901f623343938f7280a702c4248805b1daa254c009826f00a6018e0d6800480a71244029404980361084119802111f601244da405588420a6424440538b261f3a01ec4910079012692c88dc80871a0c14080cb1dc9006e00d8053008601540248571061d015601084f911ba15b407140438036008402180490a5e185445c404380a6006c01084f9114615b4305867900fa010c97188fa80a700844d5404980920922026c1231ee5012e02f80cc808f029418a8980805b03ec0954015825a04c400a402b82ca20b416982b90ee9009e12c805a804b0d3c02b4023920a015a010c009007100768d5805680370024341400f8042007460b80231822003c60a865b0036016a007c021003a008c60886771836158c5928013001e1dbc150829b0e46146c3418765038606ec09784d4801f00840118c110cee016c00784250d060494002400f8042008c6088c1b164a2eec0688bcb025a003a011c021003a305c32f805b0046124c0108025004e05d470092d6804f008400e8c170cbe016c24980270056380409881e5181a11dc1118a648057009c012822f182a07b406c8bbb035202dc3744027845e124c1ab8054804b008400e8c17182a176411781ed0cbe03645dd8493008e07ec5f98219004a2fac2bf8027056a4c6441c87e30c6a11742914027804215a4203402583f62fcc2b48047013608bc2c58069026206141708c0c8043009c60880d909262eec0108175048200ac317820522b2054a010c027005a304406c8bbb0926304c1178b25004230540a981ed009600940ad80b70246458c456901704d9009611781ed0092026c0fd857517e606745f5859100d204c40c2802500ad012e0f68049048606c40a58248805b30446098c0f07521362010c027182203645dd822f005a00845f0402d804e304406c83ed1775009e609804d004e012c02d81d5048e19745f98205182e306c5dd806b01a202546078bcb0aa6110c1a6848907fe0e42013c04d1826009c0ba8c150cc6016c2a7822f03da306c3398c170af600b41a4883d10663cac2d28449181e0d845ba8bbb03f648cc5f98c19027221ba016cc150cc6016c60d8673182e17642bd82390a9e08bc0f680090c8610cc9428634804f304c60a866300b608bc0f680270476306c3398c170af6176447a834910721e8c31a84330012190a013cc13182a08bc0f6804d00a606bc0a58149182a198c02d8c1b0ce6305c11781ed11ea3054331805b183619cc60b806317760834016822f182a07b403480a1019a240c098807d181a009c1118a5e80c7198c02d8c1b0ce6305c11781ed03f602dc5f98643043210cc12880e11d75014e609804d182a198c02d8c1b0ce6305c029806317e608644df40638cc6016c60d8673182e08bc0f681fb177603445e589bf044601560988c0c80a730541178357181a014c5dd80d102622f2a029c23b0cc6016c60d8673182e153c11781ed03f602dc5f98155106221148b583c71d7501361178be10362013401084f8809b001402d804b8cf2306a012c22f05fa0c041818c0d117a3002011c67518350076011801d17c208bc010c123051a2f5200ec01d004608bc1f68c1503da07ec5f98569027a024c2c28b250a6646ac543812700ae3a6c1818c00803b304400e805b0cca30540108c1a80472eec0128c15041a012c0118c10809716143388759005b03445e54025805a00945e5402d81a22eea012c6690f8e2eec06c8c1080431cb406c8bbb00420fb460a80238cca007402d4021983208bc1478be0803b19bc60d401b8cf6306a003c4490036007400380230036001c00e8449005a006c00e820d0ade04fc2f2812b0d2a012c8f681dc8037013426184491142054c8ac805303f6006c0b684d90042164430182b9031e009418f85070bd6044a00dc4491142054c02981fb22b21644023804d0036001402d86870eae1dc4002805b098614bc2b98653081a48ba029c05509b1013622484d9009a22840a9805300ab22740ab405380aa15cc02688a102a6011c2248603027e07ec058812302da002c02980630036280c157806f05921352031c0530c0627d415c82c902dd015602680470ee1014e16082bf0035013600e812b009624d2016c0ab004b13640108603031e488c17040238262006e186801b00ad00861498288803b0074003806322e645ec0a981b903f900768ac880f1c02054a001c021009e007402b805302460094001810b021a039426984d1099a131c0178ef723561c540df90af07e21f9c187804d009600fc02d80230d06104c02e822d0dee05ca011cc5504e611e40744021803a015c001810d1e5242bc77b401d800604b417e81230006043401082fd1e1a0072010c02500061344266802100a6048c08684d30202131c0a080ed09f2012c3e783670fd63bd422a86730e9e1c843b789010af21c04167922b005a068404740218006014c0918022803b05e400e82ff0041008e2f492e3021a039426984d1099a131c8f9826b0e46008a029c0250006004c09191410d22012c451404f825a000a012c123004a0024001810b09a2131c451804b009e122409688a3000e020c9b381a50545013e02780258006042c5bb812300120294001810d01ca134c26884cd098e142413580250047)) (q (ReplayFast.packedGroup 6 0xfdc051826d01ba014c052804d001a0b2c3f484cb0a01019605180ba808300ac15882250082063c91992730175010603482b100560bec1718149064600cc032895702be4b9c02081270a26020c8cb8713002e0f4c03d819d050d0196004806900560ac417d832300720b8c1128145013e048c91984af013a02b2015c06905c6004c0a4802f00ca01b40158323006601c4007809f00f20fdc16c91e680e305d40cb92e707a603a405c851305e207ec2be9343050d00ae036802f00ca052c0a48877012a05b4017806905c6004c007807905b206bc089802a80db00240328039029200bc43b8175052e06840ca894d00e20c8c04a8053027a01b2038c069000207dc10887a50412154c03a406d801200bc032814b029221dc00982b1044a02540c78053014a07e43f4817680cb00bc009815507ee002c0b181490162238c032806d22be017c0ad8013005e002c05881230266029406b85fd02f501b6004802f002605541fb814910ee01a416c806d00fa069c03c81cd011e160c236847708c201c43f48b0e80cb002401781550162004c1588149017e06a40d5805f00ca01b429981cd03f2023c04284510185036e15882251552168c5554097856201a404b85d5151901c6004802f02aa02c40a48965035a28ac53f807100da215c1cf80c38ed61422056c0090562089411d89c5139602b44e440bf82ce01f40d540a3809e029204ec33713d101a615880691322269a034c00903a6028c26b80bf133a11c488788171e76075c39f806902e6402a034c00903a6028c26b80bf133a11c48878817100e21fc0eb86b5029200bc26282b101aa261434c809d19d2267c16782e910ea036c43b80a500d21fa205fc1d70d6a052405181d30186035434c80bf04420642061cfad03ad028e004802f0562075c0e980a3018626744d3850d08e2138c28c88171036201c40880f10d321abc353906f05d221d44c2809d06be267c029816b023103c600481d30186267428682b1134e11c40eb873f031e0d7c4c240c3801205240eb81d301860b9435a823b1f5a03544c4869919dd030e158899081470ac40518991017f072440d881103ae4cf411d898a814700240e4881b102220642d688171e76201c15889b1029200bc00981d703a62674440887d1342269c23883710d461ad47cd8ea905ae284424e86d90ba23fe407c80f1021a0dac01980a311ea267c3a18439144a02fc385870901860e4a0e4c009056226c470381d2831705fc361818b0392006c02241d783ae08944d441d7844a08ec4c941d3934608ec4c641d180124d7a0dac027030d04461128ae2814706d40138685037200f4063811101450696542919681474cac0ee40478012011c04880a3215e06920e7c0091189012602491d6839b14cc39941cb85da01dc00741c9824a062c02e41c7892e05ea02bc6550b01010e32a8042808f011c02b402b8056015a02dc2ef00b5070632a8682837f195424441bb85fa4d8a082c05b05fa04120dcc1c900b506d60f3805a834b0c6402b416982d2015a0cfc40f00ad066e3b4805683270bf40f4418f8672015a057c655015d0006000805a830f12cc02d41859516015a0c0c2fd0a39021e043805682f70bf46b1417985fa17ca0bbc95100ad05ce17e823482df19542c7416d8636015a0b5c3b300b505665178056829f053c02b41579dee015a0aac2f900b5054e02d871f00ad052614c805a828f19548204141846e015a09fc05b05fa26e209ec97f00ad04ee17e91f282331dd402b41138d96015a088c74b00b5042e4aa8056820f3e9402b41019f2a015a07fc2fd17e103f632a890081f70bf445e40eb85fa458a074c2fd071d039637f805a81c74d3402b40e191fe015a06dc80100ad0366472805681af0bf498840d5a4a2015a067d2dd00ad03262f08056818f408c02d40bba4a6015a05bc2fd0dc102ce15b805681573d4c02b40a59052015a051cf0500ad028617e87728137195471d40979d9a015a04ac71500ad024e130805681231c6c02b408f8cf6016a045c67300b50216337805a80ff190402d407d8b66016a03dc2fd039901be32a864a80db16f402d406b85fa0992034c25b00ad019e32a876e80ab0bf41a940538696015a026c1c100ad01260df8056807b076402d403b8ada12443d0803c805b4db4095401b80d2006c002805a8037031c00d825900d201541158269092207ac0cf802105f601ac0168053094e00ec97a801f0ed646aa016c02100aa01a417d806b00360964115826903a61244024804d041600b4052816926c61422026c02100aa01ac00d819f009a02c400d82590026015413481d3092207ac0cf868f0f9e0aec15f86d1036e1dd403380cc80d707cc253826c80d3006c1258233004201a4035806d00260bdc00581ad22be0aa43ea406d80aa004c03580690162008400d819f046607ac125804903a609a4115849100da01bc76a888680df004c2488489147a056c0d69161067a1b9c3e7406d85e612440d68119020e2d2a035c01b049608cc01081b080d3008402484f8802b00547da40558092008402a852f0ae2494445c404f8262013a031c15b062622e202ac0490042078427c405381661452024c01b08420154024805304b215b40f5819f092209a47c1872d0e4623347b9801307f2000c3e7871d1db10126024842100a747e43d0812a802b) (ReplayFast.packedGroup 6 0x3c577850f01ee47dc2d6885305622be417584b50235003e000801515f2002400386ad005e004405a80b1001e002c000891b0d22048c8d283350036039200ac011001601cc000891b000e1a6403484eb05d6048c2ea8aa114ca089457d86b520de214479d9089014a053c20f4011801601cc0038699000201a41588af9025603b4001804f05d61754199811515421e5c3e880a51e76402c57d400f844a000457d800100d20044004801500022b9c56e801d001e299200ac017005e002c05a936700be0184099802b00320052015c009005e000400580b526ce017c56e8ae700e602a426d8aef0922029406c8aa115f6029c532401d803a0064029401d8012000c0058191006212aa00cc0010031005e0008ae7002e0194095800300330ccc1a88afb0e1a0072008caef01ee004200bc00900022b745508a65037a089457d4015800208940c940118012000456e850f00d2137c57383eb0616002c03980070d322c7414a880b0976201c21b80c514c9003e0de8aa080170ac4000800b15de12440348af909d6246c0038699005e089435386af15f60bac83788511e76003c0088333002a02c405a8179001200bc04a811902ae0cb40bb816b05f605a2008c009005e3f1c805870700ca014c0528e9f024602d40bb80cb029e00a2007c00115f2001c34c822515f601a427582eb20de21447d386b515420bdc081800f14ca01e403b834713ae0a9416c9086801700240008af915ba01a428782250e8a2bea003c14901aa049c00580110056005c00487130e2208940a489650aae00e400c80070066015401a8037837200f40ee403586761364542808300be04ca019c8270065001e51d81a5000d00ce90b8279021a06e442b401d8012000400e401780220ac417d802b004e052439a808b011e00bc00d80110016049c28280d50562089400082e90066003c0cc8a850106465c00b817b153600d47b58f36806b02341ae82cd02fa0d8401b884f04aa1a746b3403380120004034807701a627744eb89d113a624e44df402b80220ac4034807912ae0064174800e80330ac417d401180120524017896510ee002c09387130e2203541588225000201a409f855704de00e4008805510ea0bdc0c9815d0302000c94a84af1f1607bc3f4807f0fd500460048149005e049c38980d50aae00e4388813f04de002c383822500021b440b2816b0022006400eca6515ba2bec4418ae680330024000830b02920354158822500d23f7c40b8807003229ac58081d115da40dc22b8af503223daa00cc00900d200041858fdf102e3cec805800c80230ccc1da400d800201a400c8a688017052409387130e2203541588225005e0004034800d0016004409f826f05d605ac5348af91602006616d8aea80230ac4174400b8012052406a82b1044a0004034800b00e601dc00889db13ba275c4e8850d202a26fa008c00d0286052409387130e2200bc0948011036206bc0a5816504dd002e0a481270e2603542ab8009001a050c017814901aa049c388802b0066002c43b801d001e1c4c2828001006a052c0dd826f00322d540b593670616060c15d81991c6234941488358806700d4095402b803a003c0a481270a0a0354015812b01fe00fc1058083002e05ea015c01d001e0524093871101aa00bc05a808300321d2200ec2b105f60046008802f0292049c38880d5006a04ac058800d05560a9c09982a902861c4c09481bb035a00640a5826f02d60332008c009005e0524093871101aa00d409580b1016a003415582a702660ab415481430e261cd4018805f010604a40d081050aee022c14e8050801b052400e4001829200040068011003b0354093871100d50046004806905c60ac400082f70082003c03c800d0c3600cc01590470292007401780110162056c3b5804d004e061c01e837480830024000800d0c3600cc0159047003a2ca400c802f002202c405a808326ce0b640da876a80670024000800d165200640178011016a0524247806905620bdc17180391da212ac0c8807926ce003a015c009029200040068095005e004405a80b100261a44823875f00c62e0a008c14900020034247812a801b002403482b100020bdc1718225001a04ac076804f00060044191818f02161a6411d8c4f02aa11541c48101004e01e408a8151012d004603482e30562000417b800d0256013c11880d104a50036004806905c60ac400082f7029200bc091826d007207ec29c810b11960c8c49585ab0f4e179c14380f701e609fc2ed830901b6117c2388f508003003400080a3029d00060068497003e0104000817b00b1000603482e30562010417d800d00320044041800f00f2072c19182030026042400f802b1406097c0a48033005e000428982b9057e23d40db93930d9101660a4802f12bd0106004800d00260044084801f003200ac501806902920c8c01980df05c601040ad803900da04c41538253050e1e9c2f380990c9204e41b080f30f8203ec1e980590ef501b60048013001a0044084801f0032280c12f802f0292056c0a58497036e03340b580890a6628dc5c190208083003400f81c68057048c0068497003e05240bd820c801b01040aa806900560ac417d800d05c60c8c2a88041005e02c4091817b0a2a0374136400d80120104158802b05f6004c112802f012a063c03280b50016))) (q (q (ReplayFast.packedGroup 6 0x294047809b1092205c403808d10363e04408850d012e00040028a6b1486261453480390e1e3ab47ee90ff20261a642cc80ed00e6049c09584d9001222ea000c09b011e007400383510fa2419c017870f0076000c09e8305030a02ec0258035000207ec0d64007811e001457d8849102e201c0468a6a800b023c00380051346212440b8f3b006e2612003c08f028200144c289a30a1a006402d8995002214ec4cf4005811e005c00280790132160c04780070e7e005c00280990016006c1b6801301161cec0188a65004e39f400f8033006e004200fc08f000a0264005808b00360db400b89570e7e01e4003873b003e003c1798e2710d20a0c42c4031943a023a00fcc45011639fa00dc00b002a298a005c08f0e7e005c002809900f2002c00d8069003d006e005873f0065002e0478491000e0434002809900f2005c39f801b003e018476b800b0a7a0e742c289a5001e01f4010c01514d1007e7458c41001e00c4430401b811e001403c84e9002e009c532910f10361ffc7c0806f10be29a2003c08f000a13a4003801b0a1a018c5228a428037077c003c02f0056023c0038005013201e400b873f0036003c00f80310b05007e04780050132005c430801f0a1e066c1b68919123a2994550873b19e602f40608103065203bc10f401f800a13a45778a6300e22a7a00dc08f002e311467b80cf006239fc04e8d7d07da015a003c00500f2028a002c005011e00bc003873f003e003c00b80a10d0a008400d84d70322011488788171e76012439f800f0142249c534803d00c600445524049802a40dc5314045811e001c017873f003e003c05086850042006c0c88af9005347c457740218e7e007c00780a10b32229c0ed80210052246c532803d006e00445504029811e1cfc007801709ca443c40d8811002a22fc53485330d6a08f436c4021811e005c4368f67002a3f7c532401b808a006c02e401f811e001c00b817f024a00bc00f804f10d621b4044813710123d9c1c68fdf15ce021475e401f811e007c199812502fe001c00b873f005e013c26c8089026e0084264807b00da31049ab872f1d0a35ec19487a90319007e0928007000600bc027818b025604dc04f80b10199001e047873f0d8601cc02f80a3013e04bc0178175002e0154003809700660284034872f1756003c67a832900ca05fc3eb8ddd21f620946d54007811e1b0c04f8055028200c40178081002e001c09180490b8600a4073810b003e003c43a82f7031e033c719879f03aa068c8f7401f8d0a05fc092802f003e125c07387cf1daa236405340078d0a1b0c04f8055028204bc018802f02560fdc3ea849701263b5400381250cc2029e362871d03c614b40a58576800f023c0178017001e21d417b818f019e38cc2b580070d61027e01780031d72027c09540a3811e005c096813101461e3c3c88f3b103a3f7c550803d14c9017e039805f014b0054532405f811e043400b850d09ca443c40b88231e761e4c00a80a3066604c4029805f20164d5c8788a6114d21894359868502fe114a051c08f002e000c0998fb10255028604780170e7e025c03480331d15023e006808e813f004c1fb40078132006c003404f8132013a04ec217026a0a3c3d5828d04ea3a343ee8d391c120284194405781a2331a027c09700361a140c4403b8e1e043483387d106a201ac075809d0db5004601780a5009e032c00880ba8003015c0004009801200ea016c0090059010e0218000813b00244b08000813706cc0004099801207040004097800200240df408f8002002416f408d94420002045c00904f5022600482a280630024018408584020002041c0090dbd01fe057800080fb043c0004005800a000203dc16f000101de08f800080eb051c00040718f160002037c899000101b631c800080d700245c140698c4e0002033c009020d0196004810080c73f4c000406181fa000202fc4ff0001016e7fd800080b311ac00040518012233a020c121000100fe00490d8807b2f4400040399df2000201bd035000100d604d80008067456c000402b849a0002013c6290001007622d8000803311bc000401788e6000200ac23f0001003e0338000801b093c000400b80de0002003c19109550006158800b00d2001c34c8f190012001c0008013001e003422a832f0616064434280c70d4e00dc151400d801201a400584e5000e1a640008fdf1036204400688c915c241bc0884011829e0fda006c00b0a1a01a47ef881b1f02205c79d800f002600040088015002e003400c8aa502060b743a3847513b601cc16c8191004e047200cc00900d2002c7ef88171e76005c1128001160200bc40d800f0026001c086805b00f2086c53484a5211204ac052814f096d00360058013001e00441128001001a2c0200bc22500022c04005800d05d221d41128001160200bc0078013000e05ac53487e52112054a00ac009044a00045808929124a001c007806900163f7c40d87ff0026139425e84b90d7e1ae435e91b3154a276c086800d00b605ac03c87e50bae03d2008c009044a002c28680691fbe206c4088819100613940038699000240cc17580ed19d241bc25a812b23be11d4054810d0322016c25588ab15d9003e004800b000e1a64000806914fa2bcc23882eb044a33a435a8af480170024005807300022b74003869900d2) (ReplayFast.packedGroup 4 0xc0008005234a067c57a4003811e03b4002800300a62a9c4d488a91115002604780190002001406a89370d321aac57a907b103216b48fb89a8800f00ac4ee40018042000401780070e1e0024009801100161cb4007812b016a02c43488017004a008c0708087009a1fa424b815900d6020c43a85650081005e0038013005e000400480110016003c09580b1016a1a4400b85210196186c5014017800e0004004875700260044005800f026205343a88755005e04ac05880b50d221cb430d82f710ea3e2c50188cb089e0e7c02184d5038601da007c12300061d5c3968131029a1d44106400b801600544c2400b805e001c000800900fe003c00980110016299455086b70682005c0768f5b11d1005e04780510051003e01280e1000607fc095400b8002001c004807f051617dc00980110e1e002c0074011811e005c01d8010801f0054521400b811e005c2868db310363e044088819100643fc8848fdd202603b4342859900e604ac016805d0152498c4a14009811e005c03389f300260a84145870f0e6e05843238777146e142409d843d118d001e04780170002001457d892d001e14346d9881b1352001c00484910322254c7cb8aa7021a42c416881708013023c0028afb1352005c81b8af4800f023c3ff800500f201bc02c8af48003)) (q (ReplayFast.packedGroup 2 0x415080bb01561d9c51c8117007e2ca40594003811e006400280030002003c8d28af520f62064401800b125a002401785f70a1a025414582a1017602a420883e9150e03241fb81c50316001a007c0030012003c3d080ba801f3f44000400b80060024017800b039e02d4095400b811e143441588191006) (q (ReplayFast.packedGroup 1 0x29400c8097175e02dc4634005800a0054535400380060004071800515f5000e04780070006006400087671472045c0238097175d001e00480030122) (ReplayFast.packedGroup 0 0xd011e000c00080051f7e28e438789370ece178c03a803f0e92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29940 : (runProg 6 (evenMask 217) (s29940,get4 s29940 0) p29940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h78 h79 h80 h87 h90 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s29940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z5443,Z1138,Z1138⟩,⟨Z1950,Z6829,Z1950,Z1950⟩,⟨(R Z2758 u62 62),Z7703,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z183,(R (R Z4083 u76 76) u96 96),Z183,Z183⟩,⟨(R u26 Z1318 26),(R Z5562 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2081,(R Z6958 u64 64),Z2081,Z2081⟩,⟨(R Z2889 u88 88),Z7823,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z512,Z4540,Z512,Z512⟩,⟨Z1468,(R Z5787 u96 96),Z1468,Z1468⟩,⟨(R u45 Z2312 45),Z7198,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3102⟩,⟨⟨(R u24 Z996 24),(R (R Z4967 u76 76) u87 87),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1774,Z6438,Z1774,Z1774⟩,⟨(R u49 Z2590 49),(R Z7485 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1156 24),(R Z5466 u96 96),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1981,Z6850,Z1981,Z1981⟩,⟨(R u126 Z2780 126),Z7742,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4316 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1377,(R (R Z5667 u96 96) u112 112),Z1377,Z1377⟩,⟨Z2178,Z6995,Z2178,Z2178⟩,(R u26 Z2961 26)⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z4574 u96 96),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1519,Z5970,Z1519,Z1519⟩,⟨(R u49 Z2490 49),Z7248,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u126 Z3185 126)⟩,⟨⟨Z1029,(R (R Z5015 u76 76) u96 96),Z1029,Z1029⟩,⟨(R u107 Z1830 107),Z6606,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,Z7535,Z2646,Z2646⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5521 u87 87),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2029,Z6871,Z2029,Z2029⟩,⟨Z2819,(R Z7765 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4384 u87 87) u96 96),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1404,Z5728,Z1404,Z1404⟩,⟨(R u107 Z2226 107),(R Z7021 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4632 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,Z6082,Z1583,Z1583⟩,⟨(R u113 Z2516 113),Z7402,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3226⟩,⟨⟨Z1077,(R Z5332 u87 87),Z1077,Z1077⟩,⟨Z1867,Z6725,Z1867,Z1867⟩,⟨Z2670,Z7598,Z2670,Z2670⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1299,(R (R Z5544 u87 87) u96 96),Z1299,Z1299⟩,⟨(R u8 Z2056 8),Z6911,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2852,Z7787,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z417 1),Z4490,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 Z1424 26),(R Z5765 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2247 43),Z7131,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z960,Z4712,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z7445,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3261 u111 111)⟩,⟨⟨Z1104,Z5386,Z1104,Z1104⟩,⟨Z1886,Z6783,Z1886,Z1886⟩,⟨(R u49 Z2700 49),Z7623,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1143 u88 88),Z5447,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,(R Z6838 u64 64),Z1962,Z1962⟩,⟨Z2763,(R Z7722 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R Z191 u76 76),(R Z4096 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1322 26),(R Z5573 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6963,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2893,Z7837,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),(R Z4553 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,(R Z5802 u112 112),Z1477,Z1477⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z7206,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u24 Z1002 24),(R (R Z4971 u76 76) u87 87),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1781,(R Z6530 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z7497,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5470 u96 96),Z1160,Z1160⟩,⟨(R Z1990 u110 110),Z6854,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2796,Z7752,Z2796,Z2796⟩⟩,⟨⟨Z247,(R Z4330 u96 96),Z247,Z247⟩,⟨Z1388,(R Z5699 u112 112),Z1388,Z1388⟩,⟨(R Z2202 u110 110),(R Z7000 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 Z2983 126)⟩,⟨⟨(R u78 Z714 78),(R Z4579 u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1543 u14 14) u62 62),Z6006,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2500 49),Z7253,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R u126 Z3191 126)⟩,⟨⟨(R Z1036 u88 88),(R (R Z5020 u76 76) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z6658,Z1849,Z1849⟩,⟨Z2651,(R Z7545 u64 64),Z2651,Z2651⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5529 u87 87),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2041,(R Z6880 u64 64),Z2041,Z2041⟩,⟨Z2834,Z7774,Z2834,Z2834⟩⟩,⟨⟨(R u79 Z341 79),(R Z4400 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,(R Z5746 u112 112),Z1410,Z1410⟩,⟨(R u107 Z2232 107),Z7027,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z921,(R Z4656 u112 112),Z921,Z921⟩,⟨Z1594,Z6102,Z1594,Z1594⟩,⟨(R u113 Z2520 113),Z7417,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z1091 u87 87),(R Z5337 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1874,Z6737,Z1874,Z1874⟩,⟨Z2674,Z7602,Z2674,Z2674⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1305 u90 90),(R (R Z5548 u87 87) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2060,Z6933,Z2060,Z2060⟩,⟨Z2867,Z7792,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4512,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1428 26),(R Z5770 u96 96),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2251 43),Z7139,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3087⟩,⟨⟨Z982,Z4728,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7452 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u24 Z1108 24),Z5394,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1890,Z6791,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z7632 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R Z5454 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,Z6842,Z1967,Z1967⟩,⟨(R u126 Z2771 126),Z7733,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4108 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1326 26),(R Z5581 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6969,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7845 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z573,(R Z4560 u96 96),Z573,Z573⟩,⟨Z1497,Z5819,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7223,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u24 Z1007 24),(R (R Z4976 u76 76) u87 87),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u43 Z1792 43),Z6562,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),Z7525,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1203 24),Z5480,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1995 u110 110),Z6858,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2807,Z7757,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z281 78),(R Z4352 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1392,(R Z5710 u96 96),Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z7005,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4592,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z6042,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u113 Z2508 113),Z7259,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z1041 u88 88),(R (R Z5042 u76 76) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1856,Z6694,Z1856,Z1856⟩,⟨Z2660,Z7584,Z2660,Z2660⟩,Z3498⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨(R u24 Z1223 24),(R Z5534 u87 87),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2047 u111 111),Z6892,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2838 u87 87),Z7778,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4408 u87 87),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u26 Z1414 26),(R (R Z5756 u96 96) u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2239 107),(R Z7035 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z931 u90 90),Z4678,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u79 Z1617 79),Z6162,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2524 49),(R Z7422 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3241⟩,⟨⟨(R u24 Z1096 24),(R Z5374 u96 96),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1878,Z6742,Z1878,Z1878⟩,⟨Z2678,(R Z7611 u64 64),Z2678,Z2678⟩,Z3572⟩⟩,⟨⟨⟨Z139,(R Z3918 u87 87),Z139,Z139⟩,⟨(R u26 Z1310 26),(R Z5553 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2064 8),Z6942,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2872,Z7797,Z2872,Z2872⟩⟩,⟨⟨(R u26 Z469 26),Z4518,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1433,(R Z5775 u96 96),Z1433,Z1433⟩,⟨(R u107 Z2276 107),(R Z7151 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3092⟩,⟨⟨Z986,(R Z4949 u76 76),Z986,Z986⟩,⟨Z1748,Z6406,Z1748,Z1748⟩,⟨(R u113 Z2556 113),Z7457,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3318⟩,⟨⟨Z1112,(R Z5420 u87 87),Z1112,Z1112⟩,⟨(R u109 Z1918 109),Z6801,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7691,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1152 24),Z5461,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1973,Z6846,Z1973,Z1973⟩,⟨(R u126 Z2775 126),Z7737,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4120 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,Z5660,Z1362,Z1362⟩,⟨Z2155,Z6990,Z2155,Z2155⟩,Z2946⟩,⟨⟨(R Z588 u16 16),(R (R Z4569 u96 96) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1513 u77 77),(R Z5844 u112 112),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R Z2457 u16 16),Z7239,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1019,(R (R Z5002 u76 76) u96 96),Z1019,Z1019⟩,⟨(R u107 Z1818 107),Z6594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z7530 u64 64),Z2628,Z2628⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5490,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2020,Z6866,Z2020,Z2020⟩,⟨Z2812,Z7761,Z2812,Z2812⟩⟩,⟨⟨(R Z296 u72 72),(R Z4374 u87 87),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1397,(R Z5714 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z7012,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4608,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,Z6066,Z1576,Z1576⟩,⟨(R u113 Z2512 113),(R Z7282 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u126 (R Z3208 u110 110) 126)⟩,⟨⟨Z1064,(R Z5313 u87 87),Z1064,Z1064⟩,⟨Z1862,Z6718,Z1862,Z1862⟩,⟨Z2664,Z7591,Z2664,Z2664⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1280,(R Z5539 u87 87),Z1280,Z1280⟩,⟨Z2051,Z6902,Z2051,Z2051⟩,⟨Z2843,Z7783,Z2843,Z2843⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4472,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1419,(R Z5761 u96 96),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z7092,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z936,(R Z4696 u112 112),Z936,Z936⟩,⟨(R u24 Z1630 24),Z6194,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2528 49),Z7440,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3250⟩,⟨⟨Z1100,(R Z5378 u96 96),Z1100,Z1100⟩,⟨Z1882,Z6758,Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z7617 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4078 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1314 26),(R Z5558 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2068 8),Z6949,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2880,(R Z7807 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u26 Z479 26),Z4530,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5780 u96 96) u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2301 45),Z7189,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3097⟩,⟨⟨Z992,(R (R Z4956 u76 76) u96 96),Z992,Z992⟩,⟨Z1768,Z6422,Z1768,Z1768⟩,⟨Z2575,Z7466,Z2575,Z2575⟩,Z3323⟩,⟨⟨Z1126,(R (R Z5426 u87 87) u112 112),Z1126,Z1126⟩,⟨(R u109 Z1931 109),Z6812,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2750,Z7695,Z2750,Z2750⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,(R Z5444 u96 96),Z1139,Z1139⟩,⟨Z1955,Z6830,Z1955,Z1955⟩,⟨(R Z2759 u62 62),(R Z7704 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4084 u76 76) u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1319 26),(R Z5565 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2087,Z6960,Z2087,Z2087⟩,⟨(R Z2890 u88 88),Z7833,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u43 Z522 43),Z4544,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1471,(R Z5791 u112 112),Z1471,Z1471⟩,⟨(R u109 Z2322 109),Z7200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3103⟩,⟨⟨Z999,(R (R Z4968 u76 76) u87 87),Z999,Z999⟩,⟨Z1778,Z6442,Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R Z7488 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1157 24),(R Z5467 u96 96),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1982,Z6851,Z1982,Z1982⟩,⟨Z2783,Z7746,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),Z4322,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,(R Z5668 u96 96),Z1383,Z1383⟩,⟨Z2195,Z6996,Z2195,Z2195⟩,(R u26 Z2962 26)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4576 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u26 Z1520 26),Z5978,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2491 49),Z7250,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u126 Z3186 126)⟩,⟨⟨Z1030,(R (R (R Z5016 u76 76) u96 96) u112 112),Z1030,Z1030⟩,⟨Z1833,(R Z6626 u64 64),Z1833,Z1833⟩,⟨Z2648,Z7536,Z2648,Z2648⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5522 u87 87) u96 96),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2032,Z6872,Z2032,Z2032⟩,⟨Z2821,(R Z7768 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z307 8),(R Z4388 u87 87),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1407,(R Z5733 u112 112),Z1407,Z1407⟩,⟨(R u107 Z2228 107),Z7022,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4640,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,Z6086,Z1585,Z1585⟩,⟨(R u113 Z2517 113),Z7412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1078,(R Z5334 u87 87),Z1078,Z1078⟩,⟨Z1869,Z6726,Z1869,Z1869⟩,⟨Z2671,Z7599,Z2671,Z2671⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1301 u90 90),(R (R Z5545 u87 87) u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2057,Z6913,Z2057,Z2057⟩,⟨(R u24 Z2853 24),Z7788,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4496 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u26 Z1425 26),(R Z5767 u96 96),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2248 43),Z7132,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3079⟩,⟨⟨Z970,Z4718,Z970,Z970⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6306,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),Z7448,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3262 u111 111)⟩,⟨⟨Z1105,Z5391,Z1105,Z1105⟩,⟨Z1887,Z6784,Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z7626 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),Z5450,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1964,Z6839,Z1964,Z1964⟩,⟨Z2764,Z7728,Z2764,Z2764⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4100 u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1323 26),(R (R Z5577 u87 87) u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6964,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u49 Z2902 49),(R Z7841 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4554 u96 96),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1489,(R Z5807 u112 112),Z1489,Z1489⟩,⟨(R u45 Z2330 45),Z7216,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z1004,(R (R Z4973 u76 76) u87 87),Z1004,Z1004⟩,⟨Z1782,Z6534,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7500 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨Z1161,(R Z5472 u96 96),Z1161,Z1161⟩,⟨(R Z1991 u110 110),(R Z6855 u64 64),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2797,Z7754,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z251 8),(R Z4332 u96 96),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1389,(R Z5701 u112 112),Z1389,Z1389⟩,⟨(R Z2203 u110 110),Z7002,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u126 Z2984 126)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4580 u96 96),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u78 Z1553 78),Z6022,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2505 49),Z7254,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u126 Z3193 126)⟩,⟨⟨(R Z1037 u88 88),(R Z5026 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z6662,Z1850,Z1850⟩,⟨Z2653,Z7554,Z2653,Z2653⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1219 24),(R Z5531 u87 87),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2043 u111 111),(R Z6883 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2835 u87 87),(R Z7775 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4402 u87 87) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1411,(R Z5753 u96 96),Z1411,Z1411⟩,⟨(R u107 Z2233 107),(R Z7030 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z922,Z4664,Z922,Z922⟩,⟨(R u79 Z1610 79),Z6118,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u113 Z2521 113),Z7418,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3237⟩,⟨⟨Z1093,(R Z5339 u87 87),Z1093,Z1093⟩,⟨Z1875,Z6738,Z1875,Z1875⟩,⟨Z2675,Z7603,Z2675,Z2675⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1306,(R (R Z5550 u87 87) u96 96),Z1306,Z1306⟩,⟨Z2061,Z6935,Z2061,Z2061⟩,⟨Z2868,(R Z7793 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z455 u77 77),(R Z4513 u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 Z1429 26),(R Z5771 u96 96),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2252 43),Z7140,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3089⟩,⟨⟨(R Z983 u87 87),(R (R Z4938 u76 76) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1731,Z6342,Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z7453,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3295⟩,⟨⟨(R u24 Z1109 24),Z5404,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u45 Z1892 45),Z6796,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7688,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1149 24),Z5455,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1969,Z6843,Z1969,Z1969⟩,⟨Z2772,Z7734,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z199 1),(R Z4110 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1327 26),(R Z5583 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6970 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7847 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R Z4564 u96 96),Z579,Z579⟩,⟨Z1503,(R Z5828 u112 112),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7225,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u24 Z1008 24),(R (R Z4978 u76 76) u87 87),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u43 Z1801 43),Z6574,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),Z7526,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5484,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1996,(R Z6862 u64 64),Z1996,Z1996⟩,⟨Z2809,(R Z7758 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z282 78),Z4358,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1393,(R Z5711 u96 96),Z1393,Z1393⟩,⟨(R u43 Z2213 43),Z7006,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4596,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1572,Z6046,Z1572,Z1572⟩,⟨(R u113 Z2509 113),Z7261,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u126 Z3202 126)⟩,⟨⟨Z1042,(R Z5044 u76 76),Z1042,Z1042⟩,⟨Z1858,Z6713,Z1858,Z1858⟩,⟨Z2661,Z7586,Z2661,Z2661⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u26 Z1255 26),(R Z5536 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2048 u111 111),Z6893,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2839 u87 87),Z7779,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4412 u87 87),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u26 Z1415 26),(R Z5757 u96 96),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2240 107),(R Z7036 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3047⟩,⟨⟨Z932,Z4680,Z932,Z932⟩,⟨(R (R Z1620 u87 87) u96 96),Z6174,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2525 49),Z7434,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3242⟩,⟨⟨(R u24 Z1097 24),(R Z5375 u96 96),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1879,(R Z6747 u64 64),Z1879,Z1879⟩,⟨Z2679,Z7612,Z2679,Z2679⟩,Z3575⟩⟩,⟨⟨⟨Z141,(R Z4062 u76 76),Z141,Z141⟩,⟨(R u26 Z1311 26),(R (R Z5554 u87 87) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2065 8),Z6944,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2874,Z7798,Z2874,Z2874⟩⟩,⟨⟨(R u26 Z473 26),Z4520,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1448,(R Z5776 u96 96),Z1448,Z1448⟩,⟨(R (R Z2294 u76 76) u112 112),Z7152,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3093⟩,⟨⟨(R Z988 u87 87),(R (R Z4952 u76 76) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,Z6410,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7458,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3320⟩,⟨⟨Z1113,(R (R Z5421 u87 87) u96 96),Z1113,Z1113⟩,⟨(R u109 Z1924 109),Z6808,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),Z7692,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1153 24),Z5463,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1975,(R Z6847 u64 64),Z1975,Z1975⟩,⟨Z2776,Z7738,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),Z4272,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1365,Z5662,Z1365,Z1365⟩,⟨Z2175,(R Z6991 u64 64),Z2175,Z2175⟩,Z2949⟩,⟨⟨Z589,(R (R Z4570 u96 96) u112 112),Z589,Z589⟩,⟨(R Z1515 u77 77),Z5847,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7244,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1023,(R (R Z5012 u76 76) u96 96),Z1023,Z1023⟩,⟨(R u107 Z1819 107),(R Z6597 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2633,Z7532,Z2633,Z2633⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5493,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2021,(R Z6868 u64 64),Z2021,Z2021⟩,⟨Z2815,(R Z7762 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z300,(R Z4378 u87 87),Z300,Z300⟩,⟨Z1398,(R Z5716 u96 96),Z1398,Z1398⟩,⟨(R u43 Z2223 43),(R Z7015 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4612,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,Z6070,Z1577,Z1577⟩,⟨(R u113 Z2513 113),Z7288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u126 (R Z3209 u110 110) 126)⟩,⟨⟨Z1065,(R Z5317 u96 96),Z1065,Z1065⟩,⟨Z1863,Z6721,Z1863,Z1863⟩,⟨Z2666,Z7593,Z2666,Z2666⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1292,(R Z5541 u87 87),Z1292,Z1292⟩,⟨Z2052,Z6904,Z2052,Z2052⟩,⟨(R u24 Z2844 24),Z7784,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4474 u96 96),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1420,(R Z5762 u96 96),Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z7098,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z957,(R Z4700 u112 112),Z957,Z957⟩,⟨(R u24 Z1636 24),Z6198,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2529 49),Z7442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3255⟩,⟨⟨Z1101,(R Z5379 u96 96),Z1101,Z1101⟩,⟨Z1883,(R Z6763 u64 64),Z1883,Z1883⟩,⟨(R u49 Z2688 49),Z7618,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3601⟩⟩,⟨⟨⟨Z161,(R Z4080 u76 76),Z161,Z161⟩,⟨(R u26 Z1315 26),(R Z5559 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2069 8),Z6950,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2883,Z7819,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z492 78),Z4532,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R Z5782 u96 96) u112 112),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2303 45),Z7191,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3099⟩,⟨⟨Z993,(R Z4962 u76 76),Z993,Z993⟩,⟨Z1769,Z6426,Z1769,Z1769⟩,⟨(R u49 Z2576 49),Z7476,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3325⟩,⟨⟨Z1127,(R Z5427 u87 87),Z1127,Z1127⟩,⟨(R u109 Z1936 109),Z6813,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2755 u62 62),(R Z7696 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,Z5445,Z1140,Z1140⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,⟨(R Z2760 u62 62),Z7710,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4086 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1320 26),(R (R Z5567 u87 87) u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6961,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2891 u88 88),Z7834,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z533 u15 15),Z4550,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1472,Z5792,Z1472,Z1472⟩,⟨(R u109 Z2323 109),(R Z7201 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3104⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4969 u76 76) u87 87) u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1779,(R Z6446 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z7490,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1158 24),(R (R Z5468 u96 96) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1985,Z6852,Z1985,Z1985⟩,⟨Z2787,(R Z7747 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1385,(R Z5669 u96 96),Z1385,Z1385⟩,⟨Z2197,Z6997,Z2197,Z2197⟩,(R u126 Z2973 126)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4577 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u26 Z1524 26),Z5990,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2495 49),Z7251,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u126 Z3188 126)⟩,⟨⟨Z1031,(R (R Z5017 u76 76) u96 96),Z1031,Z1031⟩,⟨Z1837,Z6630,Z1837,Z1837⟩,⟨Z2649,Z7537,Z2649,Z2649⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1216 24),(R (R Z5527 u87 87) u112 112),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2035,(R Z6873 u64 64),Z2035,Z2035⟩,⟨Z2827,Z7771,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z310 8),(R Z4392 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1408,Z5734,Z1408,Z1408⟩,⟨(R u107 Z2229 107),Z7023,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨Z1587,Z6094,Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z7413,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1089 u87 87),(R (R Z5335 u87 87) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,Z6727,Z1870,Z1870⟩,⟨Z2672,Z7600,Z2672,Z2672⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1302 u90 90),(R (R (R Z5546 u87 87) u96 96) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2058 8),Z6915,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u24 Z2856 24),(R Z7790 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4504,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1426 26),(R Z5768 u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2249 43),Z7133,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3083⟩,⟨⟨Z971,Z4720,Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6314,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),Z7449,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u24 Z1106 24),(R Z5392 u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1888,Z6787,Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7628,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),Z5451,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1965,Z6840,Z1965,Z1965⟩,⟨(R u126 Z2768 126),(R Z7729 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4104 u76 76) u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1324 26),(R (R Z5578 u87 87) u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6966,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u113 Z2921 113),(R Z7842 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4555 u96 96),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1493,Z5813,Z1493,Z1493⟩,⟨(R u45 Z2331 45),Z7217,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1005,(R (R (R Z4974 u76 76) u87 87) u112 112),Z1005,Z1005⟩,⟨Z1784,Z6545,Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z7522,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1164,Z5473,Z1164,Z1164⟩,⟨(R Z1993 u110 110),Z6856,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2801,Z7755,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z263 8),Z4336,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1390,(R Z5708 u96 96),Z1390,Z1390⟩,⟨(R Z2204 u110 110),Z7003,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z2986⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4586 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u126 Z1554 126),(R Z6026 u64 64),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2506 113),Z7255,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z1038 u88 88),(R Z5032 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,(R Z6669 u64 64),Z1851,Z1851⟩,⟨Z2654,Z7578,Z2654,Z2654⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5532 u87 87) u96 96),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z2044 u111 111),Z6890,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2836 u87 87),Z7776,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4404 u87 87) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1412,(R Z5754 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z7032,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z925,Z4672,Z925,Z925⟩,⟨Z1611,Z6134,Z1611,Z1611⟩,⟨Z2522,Z7419,Z2522,Z2522⟩,Z3238⟩,⟨⟨(R Z1094 u87 87),(R Z5353 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1876,Z6739,Z1876,Z1876⟩,⟨Z2676,(R Z7604 u64 64),Z2676,Z2676⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1308 26),(R Z5551 u87 87),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u8 Z2062 8),Z6937,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2869,(R Z7795 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z459,(R Z4514 u96 96),Z459,Z459⟩,⟨Z1430,(R Z5773 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z7141,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3090⟩,⟨⟨(R Z984 u87 87),(R Z4940 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1742,Z6350,Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z7455,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u24 Z1110 24),(R Z5408 u112 112),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u45 Z1898 45),Z6797,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),Z7689,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1150 24),Z5456,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1970,Z6844,Z1970,Z1970⟩,⟨Z2773,Z7735,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),(R Z4112 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1329 26),(R Z5653 u96 96),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6982,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7850 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4566 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,(R Z5829 u112 112),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7226 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z1017,(R (R Z4992 u76 76) u96 96),Z1017,Z1017⟩,⟨Z1807,Z6578,Z1807,Z1807⟩,⟨(R u113 Z2617 113),Z7527,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1205 24),Z5485,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2017,Z6863,Z2017,Z2017⟩,⟨Z2810,Z7759,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z290 78),Z4360,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1394,(R (R Z5712 u96 96) u112 112),Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z7007,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,Z6050,Z1573,Z1573⟩,⟨(R u113 Z2510 113),Z7263,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z1044,(R (R Z5048 u76 76) u112 112),Z1044,Z1044⟩,⟨Z1859,Z6714,Z1859,Z1859⟩,⟨Z2662,(R Z7587 u64 64),Z2662,Z2662⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1258 26),(R (R Z5537 u87 87) u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2049,Z6895,Z2049,Z2049⟩,⟨Z2840,(R Z7781 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4420 u87 87),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u26 Z1416 26),(R Z5758 u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7042,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3052⟩,⟨⟨(R Z933 u90 90),Z4684,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1626,Z6182,Z1626,Z1626⟩,⟨(R u49 Z2526 49),Z7435,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3244⟩,⟨⟨(R u24 Z1098 24),(R Z5376 u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1880,Z6754,Z1880,Z1880⟩,⟨Z2680,Z7613,Z2680,Z2680⟩,Z3589⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4068 u76 76) u87 87),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u26 Z1312 26),(R Z5555 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2066,(R Z6945 u64 64),Z2066,Z2066⟩,⟨Z2877,Z7803,Z2877,Z2877⟩⟩,⟨⟨Z474,Z4524,Z474,Z474⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5778 u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2299 45),Z7160,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3095⟩,⟨⟨Z989,(R Z4954 u76 76),Z989,Z989⟩,⟨Z1755,Z6414,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7459,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3321⟩,⟨⟨Z1114,(R Z5423 u87 87),Z1114,Z1114⟩,⟨(R u109 Z1925 109),Z6809,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,Z7693,Z2731,Z2731⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1154 24),(R Z5464 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,⟨(R u126 Z2778 126),Z7739,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4274 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R Z5663 u96 96),Z1371,Z1371⟩,⟨Z2176,Z6992,Z2176,Z2176⟩,(R u26 Z2950 26)⟩,⟨⟨(R Z590 u16 16),(R (R Z4571 u96 96) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1516 u77 77),(R Z5854 u112 112),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7246,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1024,(R (R Z5013 u76 76) u96 96),Z1024,Z1024⟩,⟨(R u107 Z1827 107),(R Z6598 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2639,Z7533,Z2639,Z2639⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1210 24),Z5505,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2025,Z6869,Z2025,Z2025⟩,⟨Z2816,Z7763,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z303 8),(R Z4380 u87 87),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1399,Z5725,Z1399,Z1399⟩,⟨(R u43 Z2224 43),Z7016,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z6074,Z1579,Z1579⟩,⟨(R u113 Z2514 113),(R Z7289 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨Z1067,(R Z5328 u87 87),Z1067,Z1067⟩,⟨Z1864,Z6722,Z1864,Z1864⟩,⟨Z2667,Z7595,Z2667,Z2667⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1293,(R (R Z5542 u87 87) u96 96),Z1293,Z1293⟩,⟨(R u8 Z2053 8),Z6906,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u24 Z2847 24),Z7785,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4476 u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1421,(R (R Z5763 u96 96) u112 112),Z1421,Z1421⟩,⟨(R u43 Z2245 43),(R Z7127 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3076⟩,⟨⟨Z958,(R Z4708 u112 112),Z958,Z958⟩,⟨(R (R Z1648 u16 16) u64 64),Z6218,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7443 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3258 u111 111)⟩,⟨⟨Z1102,(R Z5381 u96 96),Z1102,Z1102⟩,⟨Z1884,Z6780,Z1884,Z1884⟩,⟨(R u49 Z2692 49),Z7620,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3602⟩⟩,⟨⟨⟨Z165,(R (R Z4081 u76 76) u96 96),Z165,Z165⟩,⟨(R u26 Z1316 26),(R Z5560 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2076,Z6954,Z2076,Z2076⟩,⟨Z2887,Z7820,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z503 78),(R Z4536 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1466,(R Z5783 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2306 45),Z7192,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3100⟩,⟨⟨(R u24 Z994 24),(R Z4963 u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1771,Z6430,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z7478 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3326⟩,⟨⟨Z1128,(R Z5428 u87 87),Z1128,Z1128⟩,⟨Z1939,Z6814,Z1939,Z1939⟩,⟨(R Z2756 u62 62),Z7697,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1142 u88 88),Z5446,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1959,Z6837,Z1959,Z1959⟩,⟨(R u126 Z2762 126),(R Z7711 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4090 u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1321 26),(R (R Z5572 u87 87) u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2098 u72 72),Z6962,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2892 u88 88),(R Z7836 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4552,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1473,Z5798,Z1473,Z1473⟩,⟨(R u109 Z2325 109),Z7204,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨(R u24 Z1001 24),(R (R Z4970 u76 76) u87 87),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1780,Z6498,Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z7492,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1159,(R Z5469 u96 96),Z1159,Z1159⟩,⟨Z1988,Z6853,Z1988,Z1988⟩,⟨Z2795,Z7748,Z2795,Z2795⟩⟩,⟨⟨(R Z244 u77 77),Z4328,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1387,(R Z5671 u96 96),Z1387,Z1387⟩,⟨Z2201,Z6999,Z2201,Z2201⟩,(R u126 Z2978 126)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4578 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u26 Z1530 26),Z5994,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2499 49),Z7252,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u126 Z3189 126)⟩,⟨⟨Z1035,(R (R Z5018 u76 76) u96 96),Z1035,Z1035⟩,⟨Z1840,Z6638,Z1840,Z1840⟩,⟨Z2650,(R Z7538 u64 64),Z2650,Z2650⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5528 u87 87),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2038,Z6874,Z2038,Z2038⟩,⟨Z2830,Z7772,Z2830,Z2830⟩⟩,⟨⟨(R Z326 u15 15),(R Z4398 u87 87),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1409,(R Z5744 u112 112),Z1409,Z1409⟩,⟨(R u107 Z2230 107),(R Z7026 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z906,Z4652,Z906,Z906⟩,⟨Z1590,(R Z6098 u64 64),Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z7414,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z1090 u87 87),(R Z5336 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1873,(R Z6730 u64 64),Z1873,Z1873⟩,⟨Z2673,Z7601,Z2673,Z2673⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1304 u90 90),(R (R Z5547 u87 87) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2059 8),(R Z6916 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u24 Z2859 24),Z7791,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1427 26),(R (R Z5769 u96 96) u112 112),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2250 43),Z7138,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3085⟩,⟨⟨Z972,Z4726,Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6326,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),Z7451,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u24 Z1107 24),Z5393,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1889,Z6788,Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7629 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z5453,Z1146,Z1146⟩,⟨Z1966,Z6841,Z1966,Z1966⟩,⟨(R u126 Z2769 126),(R Z7732 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z194,(R Z4106 u76 76),Z194,Z194⟩,⟨(R u26 Z1325 26),(R (R Z5580 u87 87) u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6967,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7843,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4556 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1494,(R Z5818 u112 112),Z1494,Z1494⟩,⟨(R u45 Z2334 45),Z7218,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u24 Z1006 24),(R (R Z4975 u76 76) u87 87),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u43 Z1789 43),Z6554,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7524,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5478,Z1167,Z1167⟩,⟨(R Z1994 u110 110),Z6857,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2804,Z7756,Z2804,Z2804⟩⟩,⟨⟨(R Z272 u14 14),Z4338,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1391,(R Z5709 u96 96),Z1391,Z1391⟩,⟨(R Z2206 u110 110),Z7004,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4588 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z6034,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u113 Z2507 113),(R Z7256 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z1040 u88 88),(R Z5033 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,(R Z6670 u64 64),Z1853,Z1853⟩,⟨Z2659,Z7583,Z2659,Z2659⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5533 u87 87),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z2046 u111 111),Z6891,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2837 u87 87),Z7777,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4406 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,(R Z5755 u96 96),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R Z7033 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z930 u90 90),(R Z4676 u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u79 Z1614 79),Z6146,(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u49 Z2523 49),Z7421,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3239⟩,⟨⟨Z1095,(R Z5373 u96 96),Z1095,Z1095⟩,⟨Z1877,Z6740,Z1877,Z1877⟩,⟨Z2677,Z7608,Z2677,Z2677⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1309 26),(R Z5552 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2063,Z6940,Z2063,Z2063⟩,⟨Z2871,(R Z7796 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z463,(R Z4516 u96 96),Z463,Z463⟩,⟨Z1432,(R (R Z5774 u96 96) u112 112),Z1432,Z1432⟩,⟨(R u107 Z2271 107),(R Z7144 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3091⟩,⟨⟨(R Z985 u87 87),(R (R Z4942 u76 76) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1744,Z6366,Z1744,Z1744⟩,⟨(R u113 Z2555 113),Z7456,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u24 Z1111 24),(R Z5419 u87 87),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1899 45),Z6800,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),Z7690,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1151 24),Z5460,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1972,Z6845,Z1972,Z1972⟩,⟨(R u126 Z2774 126),Z7736,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4118 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1360,(R Z5658 u112 112),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6988,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7851 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(R Z4568 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,(R Z5843 u112 112),Z1510,Z1510⟩,⟨(R Z2456 u64 64),Z7238,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1018,(R Z4999 u76 76),Z1018,Z1018⟩,⟨(R u107 Z1815 107),Z6586,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z7529,Z2626,Z2626⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1206 24),Z5487,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2018,Z6865,Z2018,Z2018⟩,⟨Z2811,Z7760,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z293 78),Z4368,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1395,(R Z5713 u96 96),Z1395,Z1395⟩,⟨(R u43 Z2221 43),(R Z7008 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z6062,Z1574,Z1574⟩,⟨(R u113 Z2511 113),(R Z7264 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u126 (R Z3207 u110 110) 126)⟩,⟨⟨Z1063,(R (R Z5050 u76 76) u112 112),Z1063,Z1063⟩,⟨Z1861,Z6717,Z1861,Z1861⟩,⟨Z2663,Z7588,Z2663,Z2663⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1261 26),(R Z5538 u87 87),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2050,(R Z6900 u64 64),Z2050,Z2050⟩,⟨Z2841,Z7782,Z2841,Z2841⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4470,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u26 Z1417 26),(R Z5760 u96 96),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2242,Z7073,Z2242,Z2242⟩,Z3067⟩,⟨⟨(R Z934 u90 90),Z4692,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u24 Z1627 24),Z6190,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2527 49),Z7436,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3246⟩,⟨⟨(R u24 Z1099 24),(R (R Z5377 u96 96) u112 112),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1881,Z6755,Z1881,Z1881⟩,⟨Z2681,Z7614,Z2681,Z2681⟩,Z3598⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4074 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u26 Z1313 26),(R Z5556 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2067 8),Z6946,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2878,Z7804,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z475 26),Z4528,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R Z5779 u96 96) u112 112),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2300 45),(R Z7162 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3096⟩,⟨⟨(R u24 Z990 24),(R Z4955 u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,⟨Z2574,(R Z7460 u64 64),Z2574,Z2574⟩,Z3322⟩,⟨⟨Z1115,(R Z5425 u87 87),Z1115,Z1115⟩,⟨(R u109 Z1930 109),Z6811,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7694,Z2734,Z2734⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1155 24),(R Z5465 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1979,Z6849,Z1979,Z1979⟩,⟨Z2779,(R Z7740 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),(R Z4276 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,(R Z5666 u96 96),Z1374,Z1374⟩,⟨Z2177,Z6994,Z2177,Z2177⟩,Z2960⟩,⟨⟨(R Z591 u16 16),(R (R Z4572 u96 96) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1517 u77 77),(R Z5867 u112 112),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7247 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1025,(R (R Z5014 u76 76) u96 96),Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R Z6599 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,Z7534,Z2645,Z2645⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5507,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2026,Z6870,Z2026,Z2026⟩,⟨Z2818,Z7764,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4382 u87 87) u96 96),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1401,(R Z5727 u112 112),Z1401,Z1401⟩,⟨(R u43 Z2225 43),Z7018,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4624,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1581,Z6078,Z1581,Z1581⟩,⟨(R u113 Z2515 113),(R Z7292 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3211⟩,⟨⟨Z1076,(R (R Z5330 u87 87) u96 96),Z1076,Z1076⟩,⟨Z1866,Z6723,Z1866,Z1866⟩,⟨Z2669,(R Z7596 u64 64),Z2669,Z2669⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1296,(R (R Z5543 u87 87) u96 96),Z1296,Z1296⟩,⟨Z2054,Z6907,Z2054,Z2054⟩,⟨(R u24 Z2850 24),(R Z7786 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z406,Z4478,Z406,Z406⟩,⟨Z1423,(R Z5764 u96 96),Z1423,Z1423⟩,⟨(R u43 Z2246 43),Z7128,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z959,Z4710,Z959,Z959⟩,⟨Z1678,Z6226,Z1678,Z1678⟩,⟨(R u49 Z2531 49),Z7444,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3260 u111 111)⟩,⟨⟨Z1103,Z5382,Z1103,Z1103⟩,⟨Z1885,Z6782,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z7622 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3604⟩⟩,⟨⟨⟨Z177,(R (R Z4082 u76 76) u96 96),Z177,Z177⟩,⟨(R u26 Z1317 26),(R (R Z5561 u87 87) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2078,Z6955,Z2078,Z2078⟩,⟨(R Z2888 u88 88),(R Z7822 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4538,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1467,(R Z5785 u96 96),Z1467,Z1467⟩,⟨(R u45 Z2309 45),Z7193,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3101⟩,⟨⟨(R u24 Z995 24),(R Z4965 u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1772,Z6434,Z1772,Z1772⟩,⟨(R u49 Z2588 49),Z7484,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3328⟩,⟨⟨Z1131,(R Z5430 u87 87),Z1131,Z1131⟩,⟨Z1943,(R Z6817 u64 64),Z1943,Z1943⟩,⟨Z2757,Z7701,Z2757,Z2757⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29940 ok29940)
