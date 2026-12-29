import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s33063 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 130687) (lf 6907838048785420) (lf 3589)) (node (lf 41760395) (lf 17480961031198) (lf 41760395) (lf 41760395)) (node (lf 47539861) (lf 17477328719900) (lf 47539861) (lf 47539861)) (node (lf 61017) (lf 14592978753590) (lf 61017) (lf 61017))) (node (node (lf 4758337232222555140) (lf 218399) (lf 6908251439390740) (lf 4758337232222555140)) (node (lf 8034428933981316) (lf 30115938368) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8740173357) (lf 11840976345118) (lf 8740173357) (lf 8740173357)) (node (lf 24422989) (lf 14311926571016) (lf 24422989) (lf 24422989))) (node (node (lf 27821153931) (lf 209221) (lf 11704338502692) (lf 27821153931)) (node (lf 8245948290253962) (lf 6415944567515152) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 30791799493) (lf 6556685278144552) (lf 30791799493) (lf 30791799493)) (node (lf 118375) (lf 14522670142502) (lf 118375) (lf 118375))) (node (node (lf 47001235) (lf 13423689620496) (lf 16378886649904) (lf 47001235)) (node (lf 32128196239) (lf 6345164579691544) (lf 32128196239) (lf 32128196239)) (node (lf 6020685853485732878) (lf 6415948594047022) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 53809) (lf 11425702497288) (lf 53809) (lf 53809)))) (node (node (node (lf 99975) (lf 33342017) (lf 11015017736206) (lf 99975)) (node (lf 10069198377856014) (lf 17480964701228) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 48064167) (lf 12805997094940) (lf 48064167) (lf 48064167)) (node (lf 114375) (lf 14593515624506) (lf 114375) (lf 114375))) (node (node (lf 7048439728771718) (lf 220457) (lf 12116681580580) (lf 7048439728771718)) (node (lf 8104935922943110) (lf 17484863044704) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740697647) (lf 12390729017374) (lf 8740697647) (lf 8740697647)) (node (lf 12391577405141072) (lf 14526153000972) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 7259959083209862) (lf 212309) (lf 13491047004196) (lf 7259959083209862)) (node (lf 45438605) (lf 19347308560) (lf 45438605) (lf 45438605)) (node (lf 9816541705) (lf 15415736565800) (lf 9816541705) (lf 9816541705)) (node (lf 12673603213496360) (lf 16383600024618) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 28628560517) (lf 21917368344) (lf 15970863194172) (lf 28628560517)) (node (lf 12868137) (lf 12527362665496) (lf 12868137) (lf 12868137)) (node (lf 8389164117101710) (lf 23373840430) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 25579375077428) (lf 8174887233413128) (lf 25579375077428) (lf 25579375077428)))) (node (node (node (lf 18106885) (lf 203021) (lf 8385994272825358) (lf 18106885)) (node (lf 30241275537) (lf 14180414168116) (lf 30241275537) (lf 30241275537)) (node (lf 93849) (lf 26862452764) (lf 93849) (lf 93849)) (node (lf 59093705) (lf 15420836846656) (lf 59093705) (lf 59093705))) (node (node (lf 72205) (lf 205107) (lf 12117486886954) (lf 72205)) (node (lf 31317118629) (lf 14175560022032) (lf 31317118629) (lf 31317118629)) (node (lf 17062194719) (lf 12803049026590) (lf 17062194719) (lf 17062194719)) (node (lf 120549) (lf 12114517057556) (lf 120549) (lf 120549))) (node (node (lf 21647138445) (lf 197987) (lf 7330466323521574) (lf 21647138445)) (node (lf 14911036943) (lf 11977602119704) (lf 14911036943) (lf 14911036943)) (node (lf 28104297097) (lf 6415948325611564) (lf 28104297097) (lf 28104297097)) (node (lf 62772939) (lf 5216926054750216) (lf 62772939) (lf 62772939))) (node (node (lf 48050839) (lf 24201947164) (lf 48050839) (lf 48050839)) (node (lf 23801712784) (lf 17475181248536) (lf 23801712784) (lf 23801712784)) (node (lf 25469513) (lf 8949636525487156) (lf 25469513) (lf 25469513)) (node (lf 130807) (lf 8599298724896776) (lf 130807) (lf 130807)))) (node (node (node (lf 39654023) (lf 208149) (lf 15964432289812) (lf 39654023)) (node (lf 84517) (lf 25007259706) (lf 84517) (lf 84517)) (node (lf 5658706694147429402) (lf 15421642156060) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113355) (lf 17484844941388) (lf 113355) (lf 113355))) (node (node (lf 23123270276) (lf 205117) (lf 25543343164) (lf 23123270276)) (node (lf 61166217) (lf 7470651104317456) (lf 61166217) (lf 61166217)) (node (lf 17480431525022) (lf 7473264323501086) (lf 17480431525022) (lf 17480431525022)) (node (lf 30724709) (lf 28369829950) (lf 30724709) (lf 30724709))) (node (node (lf 28093784713) (lf 207221) (lf 7330466860392490) (lf 28093784713)) (node (lf 32124526251) (lf 8947708622027800) (lf 32124526251) (lf 32124526251)) (node (lf 20223499) (lf 7894104281216044) (lf 20223499) (lf 20223499)) (node (lf 34288291503) (lf 12116138418184) (lf 34288291503) (lf 34288291503))) (node (node (lf 42283671) (lf 34134096924) (lf 42283671) (lf 42283671)) (node (lf 8527424074368146) (lf 11978407427100) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 108179) (lf 7895892061366324) (lf 108179) (lf 108179)) (node (lf 128635) (lf 13490529011724) (lf 128635) (lf 128635))))) (node (node (node (node (lf 9739) (lf 33349183) (lf 12113434140684) (lf 9739)) (node (lf 12803069781130) (lf 26216529960) (lf 12803069781130) (lf 12803069781130)) (node (lf 47532693) (lf 23102248988) (lf 47532693) (lf 47532693)) (node (lf 60999) (lf 7895892329801782) (lf 60999) (lf 60999))) (node (node (lf 20573393541) (lf 202021) (lf 8597238751192084) (lf 20573393541)) (node (lf 5299825684777029154) (lf 17481641819208) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8202770973) (lf 8948671500015646) (lf 8202770973) (lf 8202770973)) (node (lf 115421) (lf 16383591111688) (lf 115421) (lf 115421))) (node (node (lf 23529857679) (lf 221513) (lf 8174478674646052) (lf 23529857679)) (node (lf 6588487181) (lf 7471475738044432) (lf 6588487181) (lf 6588487181)) (node (lf 15694935983236) (lf 7471478959269928) (lf 15694935983236) (lf 15694935983236)) (node (lf 62771943) (lf 14526159816742) (lf 62771943) (lf 62771943))) (node (node (lf 7121154581) (lf 21915271184) (lf 8176266991667248) (lf 7121154581)) (node (lf 8386960926004366) (lf 7471064494922776) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 28105873039) (lf 7893692232788014) (lf 28105873039) (lf 28105873039)) (node (lf 124531) (lf 8385306272746504) (lf 124531) (lf 124531)))) (node (node (node (lf 83603) (lf 201607) (lf 12116139991054) (lf 83603)) (node (lf 25677872795) (lf 26218102830) (lf 25677872795) (lf 25677872795)) (node (lf 50163351) (lf 14180391872540) (lf 50163351) (lf 50163351)) (node (lf 126615) (lf 7895892866672698) (lf 126615) (lf 126615))) (node (node (lf 11278859) (lf 204075) (lf 13491071125540) (lf 11278859)) (node (lf 14103629349) (lf 6554757911556112) (lf 14103629349) (lf 14103629349)) (node (lf 8740695583) (lf 7893690085304350) (lf 8740695583) (lf 8740695583)) (node (lf 7931769028452512) (lf 14521858541582) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 10876100109) (lf 221525) (lf 16789594470436) (lf 10876100109)) (node (lf 45435533) (lf 17474107506704) (lf 45435533) (lf 45435533)) (node (lf 14114132489) (lf 7895890450753576) (lf 14114132489) (lf 14114132489)) (node (lf 61197001) (lf 14526162438192) (lf 61197001) (lf 61197001))) (node (node (lf 14588969297028) (lf 15413589067288) (lf 14588969297028) (lf 14588969297028)) (node (lf 8737018385) (lf 7893826718952472) (lf 8737018385) (lf 8737018385)) (node (lf 21274189) (lf 17478134038574) (lf 21274189) (lf 21274189)) (node (lf 64349877) (lf 13074970474504) (lf 64349877) (lf 64349877)))) (node (node (node (lf 51712645) (lf 200975) (lf 16374323247118) (lf 51712645)) (node (lf 30107057304) (lf 15419382480948) (lf 30107057304) (lf 30107057304)) (node (lf 24474898584) (lf 30089969692) (lf 24474898584) (lf 24474898584)) (node (lf 56988313) (lf 17484844941376) (lf 56988313) (lf 56988313))) (node (node (lf 6047408653) (lf 214325) (lf 15965777612842) (lf 6047408653)) (node (lf 44387977) (lf 6062589015505936) (lf 44387977) (lf 44387977)) (node (lf 25684700831) (lf 13765120655390) (lf 25684700831) (lf 25684700831)) (node (lf 120551) (lf 16383594257428) (lf 120551) (lf 120551))) (node (node (lf 23794622089) (lf 199017) (lf 13078997006374) (lf 23794622089)) (node (lf 8468059663) (lf 14176633763864) (lf 8468059663) (lf 8468059663)) (node (lf 31329723081) (lf 12392611211308) (lf 31329723081) (lf 31329723081)) (node (lf 120493) (lf 9638996088840) (lf 120493) (lf 120493))) (node (node (lf 48053911) (lf 25007256604) (lf 48053911) (lf 48053911)) (node (lf 5516420955310679586) (lf 8950594840072216) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105872017) (lf 14592710311988) (lf 28105872017) (lf 28105872017)) (node (lf 64874167) (lf 5991120222297100) (lf 64874167) (lf 64874167)))) (node (node (node (lf 43851399) (lf 217369) (lf 6274108103346196) (lf 43851399)) (node (lf 5263726381306497570) (lf 15419384053818) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25684698779) (lf 6133646834028574) (lf 25684698779) (lf 25684698779)) (node (lf 128735) (lf 8952252160589908) (lf 128735) (lf 128735))) (node (node (lf 10615529999) (lf 211265) (lf 31985818684) (lf 10615529999)) (node (lf 5372024291182269986) (lf 6345026066995216) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17071665) (lf 8952244912832542) (lf 17071665) (lf 17071665)) (node (lf 30722597) (lf 31999213678) (lf 30722597) (lf 30722597))) (node (node (lf 7329364009621640) (lf 199555) (lf 13491852310570) (lf 7329364009621640)) (node (lf 25682075279) (lf 11565293129752) (lf 25682075279) (lf 25682075279)) (node (lf 10354461197) (lf 14179318136876) (lf 10354461197) (lf 10354461197)) (node (lf 17486886587566) (lf 14315161690120) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 40184457) (lf 13423693290526) (lf 40184457) (lf 40184457)) (node (lf 8201201173) (lf 14177439071260) (lf 8201201173) (lf 8201201173)) (node (lf 6128138514200037396) (lf 12806270252086) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 130811) (lf 6203738284902412) (lf 130811) (lf 130811))))) (node (node (node (node (lf 69253) (lf 34290392767) (lf 8174887770284044) (lf 69253)) (node (lf 9998687764228108) (lf 13424502269996) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 93751) (lf 12392873352220) (lf 93751) (lf 93751)) (node (lf 111315) (lf 24984453178) (lf 111315) (lf 111315))) (node (node (lf 22722978441) (lf 197927) (lf 15962810120212) (lf 22722978441)) (node (lf 24607806119) (lf 34142485580) (lf 24607806119) (lf 24607806119)) (node (lf 8201198109) (lf 7048852832017438) (lf 8201198109) (lf 8201198109)) (node (lf 65119) (lf 15346491738124) (lf 65119) (lf 65119))) (node (node (lf 23529856647) (lf 218445) (lf 6908253586874404) (lf 23529856647)) (node (lf 8200149541) (lf 7471613176998928) (lf 8200149541) (lf 8200149541)) (node (lf 20746823) (lf 8949360036965416) (lf 20746823) (lf 20746823)) (node (lf 64872167) (lf 15348110221354) (lf 64872167) (lf 64872167))) (node (node (lf 11422415381) (lf 21917349912) (lf 8601365677923376) (lf 11422415381)) (node (lf 6589012521) (lf 6556683130660888) (lf 6589012521) (lf 6589012521)) (node (lf 32132404935) (lf 7893829671742510) (lf 32132404935) (lf 32132404935)) (node (lf 64874163) (lf 6907837511914504) (lf 64874163) (lf 64874163)))) (node (node (node (lf 3412485) (lf 207763) (lf 6203738553337870) (lf 3412485)) (node (lf 25677344399) (lf 15416559452206) (lf 25677344399) (lf 25677344399)) (node (lf 24608853655) (lf 12806265531420) (lf 24608853655) (lf 24608853655)) (node (lf 23374361) (lf 14595394670656) (lf 23374361) (lf 23374361))) (node (node (lf 44898955) (lf 219439) (lf 12116950016038) (lf 44898955)) (node (lf 6587435529) (lf 8947295231422480) (lf 6587435529) (lf 6587435529)) (node (lf 17062723103) (lf 7049402587835422) (lf 17062723103) (lf 17062723103)) (node (lf 52837) (lf 29967808526) (lf 52837) (lf 52837))) (node (node (lf 6581131785) (lf 212315) (lf 8176265381054500) (lf 6581131785)) (node (lf 8468586027) (lf 8950593766330384) (lf 8468586027) (lf 8468586027)) (node (lf 5912387943877871624) (lf 6415536008748076) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16042568028328) (lf 16383601597488) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14592728181380) (lf 17480959458328) (lf 14592728181380) (lf 14592728181380)) (node (lf 5478632320136138768) (lf 7471889128649752) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 25469519) (lf 8952247060316206) (lf 25469519) (lf 25469519)) (node (lf 64342741) (lf 16373517940744) (lf 64342741) (lf 64342741)))) (node (node (node (lf 43330181) (lf 213265) (lf 11428946791444) (lf 43330181)) (node (lf 18979) (lf 24470388790) (lf 18979) (lf 18979)) (node (lf 8202774059) (lf 17481623703580) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 7895482428857416) (lf 63069) (lf 63069))) (node (node (lf 4829408839209325572) (lf 213303) (lf 23664293936) (lf 4829408839209325572)) (node (lf 23800924809) (lf 10877021469712) (lf 23800924809) (lf 23800924809)) (node (lf 34275686047) (lf 15414394388510) (lf 34275686047) (lf 34275686047)) (node (lf 124651) (lf 29974151206) (lf 124651) (lf 124651))) (node (node (lf 28097979023) (lf 211313) (lf 8175853332626470) (lf 28097979023)) (node (lf 14914706983) (lf 6062590089247768) (lf 14914706983) (lf 14914706983)) (node (lf 8177645701663940) (lf 8949223134881836) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33349199) (lf 9776435043336) (lf 33349199) (lf 33349199))) (node (node (lf 19244814706696) (lf 26894700572) (lf 19244814706696) (lf 19244814706696)) (node (lf 32662973107) (lf 17475181254680) (lf 32662973107) (lf 32662973107)) (node (lf 15421268398224) (lf 7895067427639348) (lf 15421268398224) (lf 15421268398224)) (node (lf 64875241) (lf 6202638773266444) (lf 64875241) (lf 64875241)))) (node (node (node (lf 6977933276680327) (lf 215325) (lf 8596276678510612) (lf 6977933276680327)) (node (lf 24338846373) (lf 26894700608) (lf 24338846373) (lf 24338846373)) (node (lf 33737762475) (lf 7259546749259806) (lf 33737762475) (lf 33737762475)) (node (lf 108187) (lf 28361953288) (lf 108187) (lf 108187))) (node (node (lf 10615537167) (lf 219457) (lf 15969267273796) (lf 10615537167)) (node (lf 25144679083) (lf 8948669620967440) (lf 25144679083) (lf 25144679083)) (node (lf 101059) (lf 7470929203451944) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 14522669618212) (lf 61196997) (lf 61196997))) (node (node (lf 7330465535301768) (lf 211867) (lf 7331841249937450) (lf 7330465535301768)) (node (lf 23533014671) (lf 6345027140737048) (lf 23533014671) (lf 23533014671)) (node (lf 5984022775292528652) (lf 7472853885685804) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8953285932850350) (lf 11288263542792) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 56963721) (lf 21918941214) (lf 56963721) (lf 56963721)) (node (lf 15717393941) (lf 11842310131740) (lf 15717393941) (lf 15717393941)) (node (lf 32939281045) (lf 13768341880886) (lf 32939281045) (lf 32939281045)) (node (lf 66975475) (lf 7329638200133644) (lf 66975475) (lf 66975475))))) (node (node (node (node (lf 99973) (lf 17556546632894) (lf 15961736378380) (lf 99973)) (node (lf 81439) (lf 13425307579436) (lf 81439) (lf 81439)) (node (lf 10915272581735462) (lf 14591904996380) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 111255) (lf 17479744651322) (lf 111255) (lf 111255))) (node (node (lf 5921439234722948) (lf 207143) (lf 8177087867297812) (lf 5921439234722948)) (node (lf 6415535501558918) (lf 15421659725908) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 11122461266434076) (lf 7893277768440862) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 130783) (lf 15348102357004) (lf 130783) (lf 130783))) (node (node (lf 7258857692533894) (lf 216399) (lf 12254094320676) (lf 7258857692533894)) (node (lf 23801976485) (lf 7471888054907920) (lf 23801976485) (lf 23801976485)) (node (lf 60661447) (lf 13766462832680) (lf 60661447) (lf 60661447)) (node (lf 60657319) (lf 14525355555882) (lf 60657319) (lf 60657319))) (node (node (lf 4974933053048890372) (lf 12391423174680) (lf 14319173532732) (lf 4974933053048890372)) (node (lf 8737021457) (lf 7260370577680408) (lf 8737021457) (lf 8737021457)) (node (lf 8389164252632262) (lf 7471892081439790) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15729994293) (lf 12112897269768) (lf 15729994293) (lf 15729994293)))) (node (node (node (lf 9705989) (lf 198921) (lf 6696457205206030) (lf 9705989)) (node (lf 7824008820894862) (lf 24201953332) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 48065177) (lf 24981304348) (lf 48065177) (lf 48065177)) (node (lf 59093717) (lf 28476217408) (lf 59093717) (lf 59093717))) (node (node (lf 53288587) (lf 203057) (lf 13491339560998) (lf 53288587)) (node (lf 10421727417093156) (lf 12388846811152) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 17062196783) (lf 7893827524258846) (lf 17062196783) (lf 17062196783)) (node (lf 58983) (lf 14521860114452) (lf 58983) (lf 58983))) (node (node (lf 9575653213215756) (lf 213345) (lf 8174478943081510) (lf 9575653213215756)) (node (lf 6589009423) (lf 8951418400057360) (lf 6589009423) (lf 6589009423)) (node (lf 28104298121) (lf 11980294347820) (lf 28104298121) (lf 28104298121)) (node (lf 128747) (lf 29985120316) (lf 128747) (lf 128747))) (node (node (lf 14430743) (lf 26216517660) (lf 14430743) (lf 14430743)) (node (lf 23801975441) (lf 20421050392) (lf 23801975441) (lf 23801975441)) (node (lf 10891858449) (lf 8949361647578164) (lf 10891858449) (lf 10891858449)) (node (lf 64334517) (lf 8386955540200456) (lf 64334517) (lf 64334517)))) (node (node (node (lf 3936775) (lf 198933) (lf 21513664532) (lf 3936775)) (node (lf 84643) (lf 15417633194038) (lf 84643) (lf 84643)) (node (lf 16524801579) (lf 34124371996) (lf 16524801579) (lf 16524801579)) (node (lf 63003) (lf 14596199980108) (lf 63003) (lf 63003))) (node (node (lf 19364385924) (lf 212283) (lf 13080633310258) (lf 19364385924)) (node (lf 31317117577) (lf 6063276210278416) (lf 31317117577) (lf 31317117577)) (node (lf 34275679903) (lf 8950595645378590) (lf 34275679903) (lf 34275679903)) (node (lf 124579) (lf 29976772656) (lf 124579) (lf 124579))) (node (node (lf 23798817421) (lf 221553) (lf 8389845784776742) (lf 23798817421)) (node (lf 5444222897855679502) (lf 10878098357272) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8177645701663880) (lf 8949360573836332) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34288293583) (lf 10188751906824) (lf 34288293583) (lf 34288293583))) (node (node (lf 19253271211016) (lf 28496930844) (lf 19253271211016) (lf 19253271211016)) (node (lf 32664020627) (lf 7895888303269912) (lf 32664020627) (lf 32664020627)) (node (lf 43603) (lf 17478939351092) (lf 43603) (lf 43603)) (node (lf 125673) (lf 7328538688497676) (lf 125673) (lf 125673)))) (node (node (node (lf 9804456457) (lf 210207) (lf 7329776712829972) (lf 9804456457)) (node (lf 24338844293) (lf 27700010048) (lf 24338844293) (lf 24338844293)) (node (lf 17205419660442) (lf 6345027946043422) (lf 17205419660442) (lf 17205419660442)) (node (lf 8811378329097370) (lf 14523467587592) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 4866635143709728262) (lf 200005) (lf 6696460157996068) (lf 4866635143709728262)) (node (lf 6556273527833738) (lf 11976533105680) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 11428729413) (lf 6556272961281064) (lf 11428729413) (lf 11428729413)) (node (lf 117413) (lf 14523743364132) (lf 117413) (lf 117413))) (node (node (lf 13380115) (lf 26210220048) (lf 13080339183664) (lf 13380115)) (node (lf 32123999887) (lf 11840171038744) (lf 32123999887) (lf 32123999887)) (node (lf 106063) (lf 8951009841290284) (lf 106063) (lf 106063)) (node (lf 56913) (lf 8174062599686152) (lf 56913) (lf 56913))) (node (node (lf 7616019) (lf 14590448019486) (lf 7616019) (lf 7616019)) (node (lf 15717386773) (lf 22565376028) (lf 15717386773) (lf 15717386773)) (node (lf 8599858840176788) (lf 15417615614006) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65918651) (lf 11426239368204) (lf 65918651) (lf 65918651)))))) (node (node (node (node (node (lf 9733) (lf 33355375) (lf 7330050516997132) (lf 9733)) (node (lf 49102491) (lf 13424501221416) (lf 49102491) (lf 49102491)) (node (lf 64318131) (lf 11980286482460) (lf 64318131) (lf 64318131)) (node (lf 45591) (lf 17479207786550) (lf 45591) (lf 45591))) (node (node (lf 4758337233296296964) (lf 220447) (lf 8385995078131732) (lf 4758337233296296964)) (node (lf 8034429470852228) (lf 34134096960) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740173341) (lf 7259821627168798) (lf 8740173341) (lf 8740173341)) (node (lf 24422941) (lf 14527762571272) (lf 24422941) (lf 24422941))) (node (node (lf 21378702983) (lf 213321) (lf 6696735035905060) (lf 21378702983)) (node (lf 88621) (lf 12388849969168) (lf 88621) (lf 88621)) (node (lf 28641168005) (lf 12392071194664) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 14523475451942) (lf 29151847) (lf 29151847))) (node (node (lf 7400970914441363) (lf 12391421077520) (lf 16791205083184) (lf 7400970914441363)) (node (lf 6697148857535630) (lf 11977606847512) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 6020685853485730830) (lf 6556686083450926) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 27566641) (lf 6696456399899656) (lf 27566641) (lf 27566641)))) (node (node (node (lf 75403) (lf 49729) (lf 6202639041701902) (lf 75403)) (node (lf 5155429569463331854) (lf 13424502794286) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 48064151) (lf 24175994908) (lf 48064151) (lf 48064151)) (node (lf 114327) (lf 15418152491066) (lf 114327) (lf 114327))) (node (node (lf 7048439728771716) (lf 197931) (lf 12254120535076) (lf 7048439728771716)) (node (lf 86569) (lf 10464695169040) (lf 86569) (lf 86569)) (node (lf 8740697631) (lf 7049265148880926) (lf 8740697631) (lf 8740697631)) (node (lf 30257029793) (lf 15971275296780) (lf 30257029793) (lf 30257029793))) (node (node (lf 74257) (lf 214357) (lf 14315683870756) (lf 74257)) (node (lf 23801973389) (lf 14175560040464) (lf 23801973389) (lf 23801973389)) (node (lf 14114132549) (lf 17477328732200) (lf 14114132549) (lf 14114132549)) (node (lf 61198025) (lf 16795916888106) (lf 61198025) (lf 61198025))) (node (node (lf 28635902613) (lf 26212335640) (lf 16383181627452) (lf 28635902613)) (node (lf 8737020433) (lf 7049401782529048) (lf 8737020433) (lf 8737020433)) (node (lf 107089) (lf 14179586572334) (lf 107089) (lf 107089)) (node (lf 125683) (lf 8385993467518984) (lf 125683) (lf 125683)))) (node (node (node (lf 37032581) (lf 204045) (lf 13488094214158) (lf 37032581)) (node (lf 30241272465) (lf 14182431890484) (lf 30241272465) (lf 30241272465)) (node (lf 92841) (lf 19955740) (lf 92841) (lf 92841)) (node (lf 115417) (lf 17482429013056) (lf 115417) (lf 115417))) (node (node (lf 3896777227) (lf 208179) (lf 12254925841450) (lf 3896777227)) (node (lf 46486183) (lf 14587878455312) (lf 46486183) (lf 46486183)) (node (lf 17062190623) (lf 7471889933956126) (lf 17062190623) (lf 17062190623)) (node (lf 124645) (lf 14523739169812) (lf 124645) (lf 124645))) (node (node (lf 23794622093) (lf 202083) (lf 8174891259944998) (lf 23794622093)) (node (lf 8468059687) (lf 20417886232) (lf 8468059687) (lf 8468059687)) (node (lf 31329718981) (lf 6556685815015468) (lf 31329718981) (lf 31329718981)) (node (lf 62772907) (lf 11013942417416) (lf 62772907) (lf 62772907))) (node (node (lf 41758355) (lf 26219669532) (lf 41758355) (lf 41758355)) (node (lf 91699) (lf 7261744967225368) (lf 91699) (lf 91699)) (node (lf 21271057) (lf 13768073445428) (lf 21271057) (lf 21271057)) (node (lf 126695) (lf 8389841758244872) (lf 126695) (lf 126695)))) (node (node (node (lf 43848327) (lf 211225) (lf 16376749153300) (lf 43848327)) (node (lf 7125357093) (lf 26221248570) (lf 7125357093) (lf 7125357093)) (node (lf 5660817894048293930) (lf 17483234322460) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128733) (lf 7895895551027278) (lf 128733) (lf 128733))) (node (node (lf 73231) (lf 207165) (lf 26348652604) (lf 73231)) (node (lf 8174891678910600) (lf 7892863572529168) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17480430476446) (lf 8951007962242078) (lf 17480430476446) (lf 17480430476446)) (node (lf 27576901) (lf 29980442686) (lf 27576901) (lf 27576901))) (node (node (lf 28097979017) (lf 209269) (lf 8174891796815914) (lf 28097979017)) (node (lf 25682075303) (lf 6063277284020248) (lf 25682075303) (lf 25682075303)) (node (lf 54367883) (lf 8949635451745324) (lf 54367883) (lf 54367883)) (node (lf 32138698415) (lf 12253577372680) (lf 32138698415) (lf 32138698415))) (node (node (lf 40185481) (lf 34142485532) (lf 40185481) (lf 40185481)) (node (lf 8527424342803602) (lf 21223193628) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109141) (lf 8951423231895604) (lf 109141) (lf 109141)) (node (lf 33355323) (lf 15964430192652) (lf 33355323) (lf 33355323))))) (node (node (node (node (lf 34315) (lf 6885977045520137278) (lf 6697144131543052) (lf 34315)) (node (lf 8194897421) (lf 15415754145832) (lf 8194897421) (lf 8194897421)) (node (lf 64318117) (lf 14591636559900) (lf 64318117) (lf 64318117)) (node (lf 36375) (lf 8951423500331062) (lf 36375) (lf 36375))) (node (node (lf 22720877189) (lf 204069) (lf 13076581087252) (lf 22720877189)) (node (lf 5299825134215644166) (lf 27700010060) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740170285) (lf 6345165384997918) (lf 8740170285) (lf 8740170285)) (node (lf 113365) (lf 14519710525452) (lf 113365) (lf 113365))) (node (node (lf 27824824975) (lf 211277) (lf 8385584908751908) (lf 27824824975)) (node (lf 8199099941) (lf 7893688206256144) (lf 8199099941) (lf 8199099941)) (node (lf 8036632260609156) (lf 7893691427481640) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64869095) (lf 14527770435622) (lf 64869095) (lf 64869095))) (node (node (lf 11416121877) (lf 26210238480) (lf 8387373225773104) (lf 11416121877)) (node (lf 8386960926002318) (lf 7893276963134488) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32132931271) (lf 8949223403317294) (lf 32132931271) (lf 32132931271)) (node (lf 32303731) (lf 6204150064894984) (lf 32303731) (lf 32303731)))) (node (node (node (lf 99987) (lf 203659) (lf 21512091662) (lf 99987)) (node (lf 21650812559) (lf 13770113454126) (lf 21650812559) (lf 21650812559)) (node (lf 48058007) (lf 14592710305820) (lf 48058007) (lf 48058007)) (node (lf 8670640303869078) (lf 8951424037201978) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 11279883) (lf 207147) (lf 16377289169956) (lf 11279883)) (node (lf 6587436553) (lf 10464704606224) (lf 6587436553) (lf 6587436553)) (node (lf 17062723127) (lf 8949221255833630) (lf 17062723127) (lf 17062723127)) (node (lf 15491736383648) (lf 14522663851022) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 6581132809) (lf 210263) (lf 8175853064191012) (lf 6581132809)) (node (lf 12117892221068) (lf 13763242659856) (lf 12117892221068) (lf 12117892221068)) (node (lf 5912387943877872708) (lf 8951421621282856) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61196969) (lf 14527773057072) (lf 61196969) (lf 61196969))) (node (node (lf 14592728181394) (lf 15415080173592) (lf 14592728181394) (lf 14592728181394)) (node (lf 17064489) (lf 8949357889481752) (lf 17064489) (lf 17064489)) (node (lf 10892384785) (lf 14591905011758) (lf 10892384785) (lf 10892384785)) (node (lf 125669) (lf 13487288907784) (lf 125669) (lf 125669)))) (node (node (node (lf 39131781) (lf 203023) (lf 16786641680398) (lf 39131781)) (node (lf 30107057296) (lf 17478949076020) (lf 30107057296) (lf 30107057296)) (node (lf 95803) (lf 34124365852) (lf 95803) (lf 95803)) (node (lf 111257) (lf 14183076239432) (lf 111257) (lf 111257))) (node (node (lf 10342375949) (lf 219445) (lf 16378094476330) (lf 10342375949)) (node (lf 61166247) (lf 6132957760207888) (lf 61166247) (lf 61166247)) (node (lf 34275686071) (lf 21226356766) (lf 34275686071) (lf 34275686071)) (node (lf 124647) (lf 16795911120916) (lf 124647) (lf 124647))) (node (node (lf 28089589385) (lf 201065) (lf 14315952306214) (lf 28089589385)) (node (lf 14914706987) (lf 14588952197144) (lf 14914706987) (lf 14914706987)) (node (lf 29180138121) (lf 7260373262034988) (lf 29180138121) (lf 29180138121)) (node (lf 117421) (lf 6905775927597064) (lf 117421) (lf 117421))) (node (node (lf 48049799) (lf 26221245468) (lf 48049799) (lf 48049799)) (node (lf 5516420680164066322) (lf 14176633788440) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 30253883025) (lf 15417347178548) (lf 30253883025) (lf 30253883025)) (node (lf 66973415) (lf 9776971914252) (lf 66973415) (lf 66973415)))) (node (node (node (lf 52240007) (lf 220441) (lf 11289874155540) (lf 52240007)) (node (lf 5263725831013024772) (lf 17479744648227) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25684694683) (lf 6344753068134430) (lf 25684694683) (lf 25684694683)) (node (lf 114331) (lf 14518635730952) (lf 114331) (lf 114331))) (node (node (lf 10611334667) (lf 213313) (lf 32791128124) (lf 10611334667)) (node (lf 5372023466279846922) (lf 6415394811697168) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17070641) (lf 6345029288220712) (lf 17070641) (lf 17070641)) (node (lf 26511909) (lf 32804520052) (lf 26511909) (lf 26511909))) (node (node (lf 7330463521249416) (lf 201607) (lf 14316489177130) (lf 7330463521249416)) (node (lf 32128197295) (lf 7470652178059288) (lf 32128197295) (lf 32128197295)) (node (lf 10891856397) (lf 14591636570156) (lf 10891856397) (lf 10891856397)) (node (lf 16455422287022) (lf 5851894024521736) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 56963733) (lf 12391424747550) (lf 56963733) (lf 56963733)) (node (lf 15719492147) (lf 14589757504540) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214411523092) (lf 7471893155181622) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 128755) (lf 11288800413708) (lf 128755) (lf 128755))))) (node (node (node (node (lf 71301) (lf 17557085609182) (lf 13075507345420) (lf 71301)) (node (lf 9998691925767188) (lf 12530072972332) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8470160935) (lf 12805191785500) (lf 8470160935) (lf 8470160935)) (node (lf 114393) (lf 14181197185082) (lf 114393) (lf 114393))) (node (node (lf 27017945737) (lf 200999) (lf 16375128553492) (lf 27017945737)) (node (lf 23532490375) (lf 14596229081166) (lf 23532490375) (lf 23532490375)) (node (lf 5694805928496355356) (lf 11978415299614) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 48671) (lf 14522663326732) (lf 48671) (lf 48671))) (node (node (lf 27829018247) (lf 210255) (lf 7330466055086116) (lf 27829018247)) (node (lf 6588484109) (lf 7893825645210640) (lf 6588484109) (lf 6588484109)) (node (lf 54366919) (lf 12804388058152) (lf 54366919) (lf 54366919)) (node (lf 62770887) (lf 14523744937002) (lf 62770887) (lf 62770887))) (node (node (lf 4973805503337735172) (lf 26212317208) (lf 13080607619122) (lf 4973805503337735172)) (node (lf 8737021485) (lf 12389923711000) (lf 8737021485) (lf 8737021485)) (node (lf 27836386959) (lf 8949360842271790) (lf 27836386959) (lf 27836386959)) (node (lf 65922739) (lf 7330049980126216) (lf 65922739) (lf 65922739)))) (node (node (node (lf 9703941) (lf 208131) (lf 11289068849166) (lf 9703941)) (node (lf 7821947101064334) (lf 15419380908078) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25683644055) (lf 24444431388) (lf 25683644055) (lf 25683644055)) (node (lf 25473609) (lf 15420031537216) (lf 25473609) (lf 25473609))) (node (node (lf 53287563) (lf 220463) (lf 12254388970534) (lf 53287563)) (node (lf 14105727525) (lf 10877012555792) (lf 14105727525) (lf 14105727525)) (node (lf 8471211551) (lf 12528171117598) (lf 8471211551) (lf 8471211551)) (node (lf 54885) (lf 16383592684558) (lf 54885) (lf 54885))) (node (node (lf 10876099081) (lf 221531) (lf 8177090014781476) (lf 10876099081)) (node (lf 6589011471) (lf 14175560046608) (lf 6589011471) (lf 6589011471)) (node (lf 28104298181) (lf 6556273498151980) (lf 28104298181) (lf 28104298181)) (node (lf 120427) (lf 28366633010) (lf 120427) (lf 120427))) (node (node (lf 77335) (lf 21918923804) (lf 77335) (lf 77335)) (node (lf 23802501801) (lf 7894101596861464) (lf 23802501801) (lf 23802501801)) (node (lf 21274129) (lf 6556824327711796) (lf 21274129) (lf 21274129)) (node (lf 64342709) (lf 16785836374024) (lf 64342709) (lf 64342709)))) (node (node (node (lf 51718789) (lf 215313) (lf 11703824700436) (lf 51718789)) (node (lf 20003) (lf 26220199990) (lf 20003) (lf 20003)) (node (lf 8202774043) (lf 27669338140) (lf 8202774043) (lf 8202774043)) (node (lf 47643) (lf 7895894745720904) (lf 47643) (lf 47643))) (node (node (lf 23257750155) (lf 214327) (lf 13492681738288) (lf 23257750155)) (node (lf 31319216805) (lf 7469963909544976) (lf 31319216805) (lf 31319216805)) (node (lf 25683648159) (lf 17475986554910) (lf 25683648159) (lf 25683648159)) (node (lf 120515) (lf 28364587050) (lf 120515) (lf 120515))) (node (node (lf 21647137417) (lf 216433) (lf 8386959566732326) (lf 21647137417)) (node (lf 14910508559) (lf 6344065068055576) (lf 14910508559) (lf 14910508559)) (node (lf 7614145052117128) (lf 12530047020076) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33349167) (lf 7328125834763272) (lf 33349167) (lf 33349167))) (node (node (lf 9857674860046344) (lf 42768412) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32664021683) (lf 7473263518194712) (lf 32664021683) (lf 32664021683)) (node (lf 28105609360) (lf 8950598598168628) (lf 28105609360) (lf 28105609360)) (node (lf 126709) (lf 6273007517968396) (lf 126709) (lf 126709)))) (node (node (node (lf 70153) (lf 217373) (lf 6203876797598740) (lf 70153)) (node (lf 23264053893) (lf 42768448) (lf 23264053893) (lf 23264053893)) (node (lf 13081846043802) (lf 7892865451577374) (lf 13081846043802) (lf 13081846043802)) (node (lf 128715) (lf 14521856968712) (lf 128715) (lf 128715))) (node (node (lf 4865508142411944966) (lf 220481) (lf 5992772710976548) (lf 4865508142411944966)) (node (lf 31587130027) (lf 6345163505949712) (lf 31587130027) (lf 31587130027)) (node (lf 102083) (lf 7893141671663656) (lf 102083) (lf 102083)) (node (lf 61196965) (lf 15347303339044) (lf 61196965) (lf 61196965))) (node (node (lf 75283) (lf 213375) (lf 8176266186360874) (lf 75283)) (node (lf 32123999911) (lf 6415395885439000) (lf 32123999911) (lf 32123999911)) (node (lf 11686719445829644) (lf 7895066353897516) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 56937) (lf 6696318960945160) (lf 56937) (lf 56937))) (node (node (lf 7610840062175368) (lf 26213908510) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8201194005) (lf 11979749609500) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530564) (lf 24447582262) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66975467) (lf 8174063136557068) (lf 66975467) (lf 66975467))))) (node (node (node (node (lf 71303) (lf 8989227831901374) (lf 16374054811660) (lf 71303)) (node (lf 10069194215795726) (lf 23128211500) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 10915272581735446) (lf 15416541862940) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 108231) (lf 7472855764734010) (lf 108231) (lf 108231))) (node (node (lf 7047339141565572) (lf 208167) (lf 8388194101403668) (lf 7047339141565572)) (node (lf 8104935923207842) (lf 15421668114516) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 11122667827517468) (lf 8948808938970142) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 114335) (lf 14523737072652) (lf 114335) (lf 114335))) (node (node (lf 7259957204161670) (lf 218447) (lf 6697284791723044) (lf 7259957204161670)) (node (lf 23801976461) (lf 7894100523119632) (lf 23801976461) (lf 23801976461)) (node (lf 54365831) (lf 22568534056) (lf 54365831) (lf 54365831)) (node (lf 8671741968485542) (lf 14526160865322) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4974933053049678340) (lf 13424497027096) (lf 16380765699132) (lf 4974933053049678340)) (node (lf 17064495) (lf 7471476811786264) (lf 17064495) (lf 17064495)) (node (lf 7825252091006094) (lf 7894104549651502) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 25579378755636) (lf 6697143594672136) (lf 25579378755636) (lf 25579378755636)))) (node (node (node (lf 18094597) (lf 204041) (lf 11701385712654) (lf 18094597)) (node (lf 7824008685366414) (lf 26219675700) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 93877) (lf 14593515615260) (lf 93877) (lf 93877)) (node (lf 56994505) (lf 30089975872) (lf 56994505) (lf 56994505))) (node (node (lf 44906123) (lf 197939) (lf 14315973287974) (lf 44906123)) (node (lf 10421727417092104) (lf 12801165244432) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 17062196767) (lf 8949358694788126) (lf 17062196767) (lf 17062196767)) (node (lf 58987) (lf 14522128550932) (lf 58987) (lf 58987))) (node (node (lf 9575653213215752) (lf 215393) (lf 6274935152992294) (lf 9575653213215752)) (node (lf 14911036967) (lf 8952243033784336) (lf 14911036967) (lf 14911036967)) (node (lf 31325523593) (lf 7471067179277356) (lf 31325523593) (lf 31325523593)) (node (lf 120523) (lf 31193878588) (lf 120523) (lf 120523))) (node (node (lf 14433815) (lf 23128201244) (lf 14433815) (lf 14433815)) (node (lf 23802239144) (lf 14176633782296) (lf 23802239144) (lf 23802239144)) (node (lf 25469517) (lf 12805998670900) (lf 25469517) (lf 25469517)) (node (lf 126583) (lf 7331836686534664) (lf 126583) (lf 126583)))) (node (node (node (lf 10228231) (lf 202005) (lf 13078214245396) (lf 10228231)) (node (lf 85667) (lf 15419383005238) (lf 85667) (lf 85667)) (node (lf 8471209515) (lf 14596199980060) (lf 8471209515) (lf 8471209515)) (node (lf 6237280849675981850) (lf 15420836846668) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 11839114384516) (lf 219451) (lf 14317583900722) (lf 11839114384516)) (node (lf 46486153) (lf 6344751189086224) (lf 46486153) (lf 46486153)) (node (lf 13150432353438) (lf 14589757528094) (lf 13150432353438) (lf 13150432353438)) (node (lf 100003) (lf 28366684210) (lf 100003) (lf 100003))) (node (node (lf 28093784717) (lf 199029) (lf 12117460672554) (lf 28093784717)) (node (lf 23802500775) (lf 7258858749180952) (lf 23802500775) (lf 23802500775)) (node (lf 8177645701662856) (lf 12804924929068) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34288293551) (lf 6906325683415048) (lf 34288293551) (lf 34288293551))) (node (node (lf 19253271209992) (lf 28505319452) (lf 19253271209992) (lf 19253271209992)) (node (lf 6556824359486610) (lf 8951419473799192) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 109267) (lf 7473267276291124) (lf 109267) (lf 109267)) (node (lf 125657) (lf 11428944694284) (lf 125657) (lf 125657)))) (node (node (node (lf 9808650761) (lf 213279) (lf 11702191019028) (lf 9808650761)) (node (lf 6345029317903492) (lf 28496930880) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17205014647962) (lf 6415396690745374) (lf 17205014647962) (lf 17205014647962)) (node (lf 25475669) (lf 15348101308424) (lf 25475669) (lf 25475669))) (node (node (lf 4866635143709463558) (lf 202053) (lf 8174203796737060) (lf 4866635143709463558)) (node (lf 8245948290520738) (lf 7471063421180944) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5840188786643076100) (lf 11979754331176) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342725) (lf 28362962980) (lf 64342725) (lf 64342725))) (node (node (lf 39660179) (lf 11222518873104) (lf 13492657616944) (lf 39660179)) (node (lf 25681546895) (lf 7470927055968280) (lf 25681546895) (lf 25681546895)) (node (lf 14919441935) (lf 7895890987624492) (lf 14919441935) (lf 14919441935)) (node (lf 56881) (lf 8385168833792008) (lf 56881) (lf 56881))) (node (node (lf 15481371) (lf 14594742986782) (lf 15481371) (lf 15481371)) (node (lf 10844766129644564) (lf 13766462820380) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8600133718083732) (lf 17479207780406) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128757) (lf 6204150601765900) (lf 128757) (lf 128757)))))) (node (node (node (node (node (lf 34309) (lf 33355327) (lf 8174475453420556) (lf 34309)) (node (lf 49100435) (lf 13425306530856) (lf 49100435) (lf 49100435)) (node (lf 24340417173) (lf 12392604915740) (lf 24340417173) (lf 24340417173)) (node (lf 42567) (lf 7895480012938294) (lf 42567) (lf 42567))) (node (node (lf 20573393543) (lf 198949) (lf 12251946837012) (lf 20573393543)) (node (lf 7394316839) (lf 34142485568) (lf 7394316839) (lf 7394316839)) (node (lf 8202775085) (lf 7470927861274654) (lf 8202775085) (lf 8202775085)) (node (lf 24418845) (lf 14311929716744) (lf 24418845) (lf 24418845))) (node (node (lf 23526186631) (lf 214345) (lf 6907841270010916) (lf 23526186631)) (node (lf 6588487205) (lf 12388853114896) (lf 6588487205) (lf 6588487205)) (node (lf 15696547384002) (lf 12392074340392) (lf 15696547384002) (lf 15696547384002)) (node (lf 27577895) (lf 28363487270) (lf 27577895) (lf 27577895))) (node (node (lf 76309) (lf 13424494929936) (lf 8386960908909616) (lf 76309)) (node (lf 8386960926004390) (lf 7048852026711064) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105873095) (lf 12392876501038) (lf 28105873095) (lf 28105873095)) (node (lf 41521) (lf 7329775102217224) (lf 41521) (lf 41521)))) (node (node (node (lf 83595) (lf 197891) (lf 10189557213198) (lf 83595)) (node (lf 21650814615) (lf 13425308103726) (lf 21650814615) (lf 21650814615)) (node (lf 64843443) (lf 13768073439260) (lf 64843443) (lf 64843443)) (node (lf 126663) (lf 17479744657466) (lf 126663) (lf 126663))) (node (node (lf 71179) (lf 199979) (lf 22053681188) (lf 71179)) (node (lf 6587436581) (lf 6132545443344400) (lf 6587436581) (lf 6587436581)) (node (lf 17062723131) (lf 7260371382986782) (lf 17062723131) (lf 17062723131)) (node (lf 30255981217) (lf 16383592160268) (lf 30255981217) (lf 30255981217))) (node (node (lf 2285640201) (lf 217429) (lf 15964957603876) (lf 2285640201)) (node (lf 46488229) (lf 14587878473744) (lf 46488229) (lf 46488229)) (node (lf 10890807817) (lf 8950596987555880) (lf 10890807817) (lf 10890807817)) (node (lf 61197993) (lf 28366108720) (lf 61197993) (lf 61197993))) (node (node (lf 28635900549) (lf 14590446446616) (lf 16795500060732) (lf 28635900549)) (node (lf 17064493) (lf 12527365811224) (lf 17064493) (lf 17064493)) (node (lf 10892384841) (lf 14591905005614) (lf 10892384841) (lf 10892384841)) (node (lf 64349877) (lf 12250336224264) (lf 64349877) (lf 64349877)))) (node (node (node (lf 39129733) (lf 206093) (lf 14312731080718) (lf 39129733)) (node (lf 21650550928) (lf 14594748753972) (lf 21650550928) (lf 21650550928)) (node (lf 92825) (lf 27669331996) (lf 92825) (lf 92825)) (node (lf 59093657) (lf 15421642156096) (lf 59093657) (lf 59093657))) (node (node (lf 10342373899) (lf 211253) (lf 22858987562) (lf 10342373899)) (node (lf 23800925833) (lf 17474107488272) (lf 23800925833) (lf 23800925833)) (node (lf 5733016363415923758) (lf 7894102402167838) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 117443) (lf 28358768660) (lf 117443) (lf 117443))) (node (node (lf 28089589389) (lf 207203) (lf 8385997494050854) (lf 28089589389)) (node (lf 6319525391) (lf 13764315330584) (lf 6319525391) (lf 6319525391)) (node (lf 29178038921) (lf 12392608065580) (lf 29178038921) (lf 29178038921)) (node (lf 65918635) (lf 5990982246471688) (lf 65918635) (lf 65918635))) (node (node (lf 48049811) (lf 24470383644) (lf 48049811) (lf 48049811)) (node (lf 7933291059) (lf 7472851201331224) (lf 7933291059) (lf 7933291059)) (node (lf 25469457) (lf 24179146804) (lf 25469457) (lf 25469457)) (node (lf 126647) (lf 11014211902476) (lf 126647) (lf 126647)))) (node (node (node (lf 52236935) (lf 213273) (lf 16789066016788) (lf 52236935)) (node (lf 13569905189) (lf 14594750326842) (lf 13569905189) (lf 13569905189)) (node (lf 5660817894048293914) (lf 17484844941340) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113307) (lf 8951426721556558) (lf 113307) (lf 113307))) (node (node (lf 6316368399) (lf 197951) (lf 27959271484) (lf 6316368399)) (node (lf 87595) (lf 8948394743058448) (lf 87595) (lf 87595)) (node (lf 8740698673) (lf 7895889108576286) (lf 8740698673) (lf 8740698673)) (node (lf 27576869) (lf 28371402820) (lf 27576869) (lf 27576869))) (node (node (lf 28097987217) (lf 203659) (lf 8385998030921770) (lf 28097987217)) (node (lf 23802498703) (lf 11565289984024) (lf 23802498703) (lf 23802498703)) (node (lf 61707915) (lf 13766999703596) (lf 61707915) (lf 61707915)) (node (lf 34288279215) (lf 21510518792) (lf 34288279215) (lf 34288279215))) (node (node (lf 21649238665) (lf 11841668929566) (lf 21649238665) (lf 21649238665)) (node (lf 92725) (lf 13765120637980) (lf 92725) (lf 92725)) (node (lf 15725791765) (lf 8952247865622580) (lf 15725791765) (lf 15725791765)) (node (lf 32302651) (lf 16789063919628) (lf 32302651) (lf 32302651))))) (node (node (node (node (lf 34323) (lf 34291445439) (lf 6908250365648908) (lf 34323)) (node (lf 8194894349) (lf 15419379335208) (lf 8194894349) (lf 8194894349)) (node (lf 32930876053) (lf 15416273426460) (lf 32930876053) (lf 32930876053)) (node (lf 60951) (lf 8952248134058038) (lf 60951) (lf 60951))) (node (node (lf 27015844485) (lf 207141) (lf 13488899520532) (lf 27015844485)) (node (lf 5299825683971458054) (lf 30115938380) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740170269) (lf 6556271619103774) (lf 8740170269) (lf 8740170269)) (node (lf 49759) (lf 28361955340) (lf 49759) (lf 49759))) (node (node (lf 27829019279) (lf 212301) (lf 12116655366180) (lf 27829019279)) (node (lf 6051088909) (lf 8949219376785424) (lf 6051088909) (lf 6051088909)) (node (lf 15696546595972) (lf 12529510149160) (lf 15696546595972) (lf 15696546595972)) (node (lf 61198023) (lf 15971282112550) (lf 61198023) (lf 61198023))) (node (node (lf 11422413333) (lf 15415078076432) (lf 8177091625394224) (lf 11422413333)) (node (lf 8386960790473870) (lf 8948808133663768) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 28105870991) (lf 12530315455534) (lf 28105870991) (lf 28105870991)) (node (lf 30729779) (lf 11700580406280) (lf 30729779) (lf 30729779)))) (node (node (node (lf 6836920372497540) (lf 205711) (lf 13490529536014) (lf 6836920372497540)) (node (lf 25677872791) (lf 26218108974) (lf 25677872791) (lf 25677872791)) (node (lf 64843431) (lf 15417347172380) (lf 64843431) (lf 64843431)) (node (lf 25473621) (lf 8952248670928954) (lf 25473621) (lf 25473621))) (node (node (lf 37558923) (lf 210223) (lf 16789606033444) (lf 37558923)) (node (lf 14105727527) (lf 7469551592681488) (lf 14105727527) (lf 14105727527)) (node (lf 8740691487) (lf 6556821374921758) (lf 8740691487) (lf 8740691487)) (node (lf 15491736379552) (lf 14523737596942) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 10876100105) (lf 221527) (lf 8386959298296868) (lf 10876100105)) (node (lf 89647) (lf 7261743893483536) (lf 89647) (lf 89647)) (node (lf 5911824443228325896) (lf 8952246255009832) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31332864681) (lf 15971284734000) (lf 31332864681) (lf 31332864681))) (node (node (lf 7471476828873860) (lf 15413589083672) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 12866065) (lf 12802240574488) (lf 12866065) (lf 12866065)) (node (lf 13040393801) (lf 17478134044718) (lf 13040393801) (lf 13040393801)) (node (lf 125653) (lf 14311925774344) (lf 125653) (lf 125653)))) (node (node (node (lf 43326085) (lf 206095) (lf 8386956345506830) (lf 43326085)) (node (lf 15414813339792) (lf 17480966798388) (lf 15414813339792) (lf 15414813339792)) (node (lf 8471737907) (lf 14595394670620) (lf 8471737907) (lf 8471737907)) (node (lf 48733) (lf 14595394672712) (lf 48733) (lf 48733))) (node (node (lf 10346570253) (lf 220469) (lf 16790411339818) (lf 10346570253)) (node (lf 31317118601) (lf 6344063994313744) (lf 31317118601) (lf 31317118601)) (node (lf 25684696735) (lf 14177439088670) (lf 25684696735) (lf 25684696735)) (node (lf 118467) (lf 28363014180) (lf 118467) (lf 118467))) (node (node (lf 23798817423) (lf 209257) (lf 15965226039334) (lf 23798817423)) (node (lf 14910510607) (lf 15413589063704) (lf 14910510607) (lf 14910510607)) (node (lf 31327621769) (lf 7471479496140844) (lf 31327621769) (lf 31327621769)) (node (lf 61458604) (lf 7327988395808776) (lf 61458604) (lf 61458604))) (node (node (lf 6414433838244998) (lf 42762268) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5516420955041973266) (lf 14588952221720) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 30253879953) (lf 17478939344948) (lf 30253879953) (lf 30253879953)) (node (lf 66973367) (lf 11015017211916) (lf 66973367) (lf 66973367)))) (node (node (node (lf 43855495) (lf 211229) (lf 6696320571557908) (lf 43855495)) (node (lf 5263726380768838660) (lf 17479754382394) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33738815147) (lf 6555859302240286) (lf 33738815147) (lf 33738815147)) (node (lf 108235) (lf 15343269451784) (lf 108235) (lf 108235))) (node (node (lf 10611334663) (lf 215361) (lf 16380778830910) (lf 10611334663)) (node (lf 5372024290913567754) (lf 6556132301101072) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 21998972991536) (lf 11842315376680) (lf 21998972991536) (lf 21998972991536)) (node (lf 119525) (lf 32807665780) (lf 119525) (lf 119525))) (node (node (lf 7330465535302796) (lf 213919) (lf 15965762910250) (lf 7330465535302796)) (node (lf 32124526223) (lf 7892864646271000) (lf 32124526223) (lf 32124526223)) (node (lf 12502469133) (lf 15416273436716) (lf 12502469133) (lf 12502469133)) (node (lf 17486886575278) (lf 5992631513925640) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 42283657) (lf 12803741611038) (lf 42283657) (lf 42283657)) (node (lf 7126927893) (lf 15414394371100) (lf 7126927893) (lf 7126927893)) (node (lf 6128983214008076308) (lf 7894105623393334) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 128747) (lf 6696319497816076) (lf 128747) (lf 128747))))) (node (node (node (node (lf 75397) (lf 17557085600958) (lf 13487825778700) (lf 75397)) (node (lf 9998691925767180) (lf 13424770706476) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 15988452903) (lf 23370685468) (lf 15988452903) (lf 15988452903)) (node (lf 111303) (lf 14593515618362) (lf 111303) (lf 111303))) (node (node (lf 27022140041) (lf 202023) (lf 16787446986772) (lf 27022140041)) (node (lf 31050257063) (lf 15420862808142) (lf 31050257063) (lf 31050257063)) (node (lf 11122667829094444) (lf 7259959066123294) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 115423) (lf 15347297047564) (lf 115423) (lf 115423))) (node (node (lf 27829026447) (lf 213327) (lf 8174890991509540) (lf 27829026447)) (node (lf 8200149517) (lf 8949356815739920) (lf 8200149517) (lf 8200149517)) (node (lf 60658375) (lf 7894103744345128) (lf 60658375) (lf 60658375)) (node (lf 62770855) (lf 28364535850) (lf 62770855) (lf 62770855))) (node (node (lf 4974931403244577796) (lf 11841667356696) (lf 13492926052402) (lf 4974931403244577796)) (node (lf 6589010449) (lf 7049264343574552) (lf 6589010449) (lf 6589010449)) (node (lf 32132404879) (lf 12805193364526) (lf 32132404879) (lf 32132404879)) (node (lf 8813030826419378) (lf 8174474916549640) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 18092549) (lf 209815) (lf 6203875992292366) (lf 18092549)) (node (lf 7824008820896918) (lf 17480965225518) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8668436843023510) (lf 15417615608860) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473561) (lf 17481623703616) (lf 25473561) (lf 25473561))) (node (node (lf 40705675) (lf 198961) (lf 22322116646) (lf 40705675)) (node (lf 14103628297) (lf 11564209944592) (lf 14103628297) (lf 14103628297)) (node (lf 17062196791) (lf 7260508821941278) (lf 17062196791) (lf 17062196791)) (node (lf 58981) (lf 28361959444) (lf 58981) (lf 58981))) (node (node (lf 10884489741) (lf 207763) (lf 8389845516341284) (lf 10884489741)) (node (lf 14911036971) (lf 17474107512848) (lf 14911036971) (lf 14911036971)) (node (lf 31325523653) (lf 11980291202092) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 28371355708) (lf 29152811) (lf 29152811))) (node (node (lf 8139287) (lf 26213891100) (lf 8139287) (lf 8139287)) (node (lf 23802501777) (lf 8949632767390744) (lf 23802501777) (lf 23802501777)) (node (lf 13040392777) (lf 12531120761908) (lf 13040392777) (lf 13040392777)) (node (lf 64334517) (lf 7331424369671176) (lf 64334517) (lf 64334517)))) (node (node (node (lf 51726981) (lf 216337) (lf 12116141563924) (lf 51726981)) (node (lf 22051) (lf 14182432414774) (lf 22051) (lf 22051)) (node (lf 16524801587) (lf 28476217372) (lf 16524801587) (lf 16524801587)) (node (lf 63051) (lf 8951425916250184) (lf 63051) (lf 63051))) (node (node (lf 23257750149) (lf 219447) (lf 16791216646192) (lf 23257750149)) (node (lf 44386953) (lf 7892176377756688) (lf 44386953) (lf 44386953)) (node (lf 34275684015) (lf 7472852006637598) (lf 34275684015) (lf 34275684015)) (node (lf 120483) (lf 29975199786) (lf 120483) (lf 120483))) (node (node (lf 23794621065) (lf 218023) (lf 8177090283216934) (lf 23794621065)) (node (lf 5444222897855681574) (lf 10878095211544) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 8177095005538440) (lf 7260510700989484) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29138479) (lf 11015016163336) (lf 29138479) (lf 29138479))) (node (node (lf 19253271211028) (lf 51157020) (lf 19253271211028) (lf 19253271211028)) (node (lf 32662447763) (lf 7895475986406424) (lf 32662447763) (lf 32662447763)) (node (lf 30119664784) (lf 14592710318132) (lf 30119664784) (lf 30119664784)) (node (lf 126697) (lf 10189288777740) (lf 126697) (lf 126697)))) (node (node (node (lf 9808646663) (lf 218397) (lf 6274245542300692) (lf 9808646663)) (node (lf 30781297317) (lf 51157056) (lf 30781297317) (lf 30781297317)) (node (lf 17205419664554) (lf 8948396622106654) (lf 17205419664554) (lf 17205419664554)) (node (lf 104091) (lf 14522125405192) (lf 104091) (lf 104091))) (node (node (lf 4866635141830415366) (lf 222127) (lf 6203878945082404) (lf 4866635141830415366)) (node (lf 25144153739) (lf 6415532250651664) (lf 25144153739) (lf 25144153739)) (node (lf 104131) (lf 8948672842192936) (lf 104131) (lf 104131)) (node (lf 125669) (lf 14523474927652) (lf 125669) (lf 125669))) (node (node (lf 6040083) (lf 221567) (lf 8177090820087850) (lf 6040083)) (node (lf 25681548943) (lf 6556133374842904) (lf 25681548943) (lf 25681548943)) (node (lf 11687544482993164) (lf 8950597524426796) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 29151825) (lf 6907425195051016) (lf 29151825) (lf 29151825))) (node (node (lf 79387) (lf 26213914654) (lf 79387) (lf 79387)) (node (lf 15719492133) (lf 12392068042780) (lf 15719492133) (lf 15719492133)) (node (lf 7755433910044820) (lf 14180660314166) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66975419) (lf 8385169370662924) (lf 66975419) (lf 66975419))))) (node (node (node (node (lf 75399) (lf 65121) (lf 7331424906542092) (lf 75399)) (node (lf 10069198377858070) (lf 15419380383788) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 10915272581729302) (lf 17478134029340) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 126675) (lf 7895068232945722) (lf 126675) (lf 126675))) (node (node (lf 7048438653193348) (lf 214313) (lf 11429486808100) (lf 7048438653193348)) (node (lf 8104385361822854) (lf 17483252431956) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 97855) (lf 6415946446563358) (lf 97855) (lf 97855)) (node (lf 115297) (lf 28356671500) (lf 115297) (lf 115297))) (node (node (lf 7259959083474570) (lf 221519) (lf 8597240898675748) (lf 7259959083474570)) (node (lf 46488235) (lf 8949631693648912) (lf 46488235) (lf 46488235)) (node (lf 8106588688450694) (lf 14178781265960) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 119401) (lf 14527771484202) (lf 119401) (lf 119401))) (node (node (lf 28628560531) (lf 13424765463576) (lf 14319978842172) (lf 28628560531)) (node (lf 12869137) (lf 7893689279997976) (lf 12869137) (lf 12869137)) (node (lf 8389164252632206) (lf 8949635720180782) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 13096641922902068) (lf 6908249828777992) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 9710085) (lf 206089) (lf 6696732083115022) (lf 9710085)) (node (lf 21650813585) (lf 13770115026996) (lf 21650813585) (lf 21650813585)) (node (lf 48059033) (lf 15418152481820) (lf 48059033) (lf 48059033)) (node (lf 111317) (lf 34124372032) (lf 111317) (lf 111317))) (node (node (lf 53302923) (lf 199987) (lf 16377557605414) (lf 53302923)) (node (lf 23800925861) (lf 19344144400) (lf 23800925861) (lf 23800925861)) (node (lf 8470158879) (lf 12803045880862) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 14522665423892) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 9575653213214728) (lf 217441) (lf 12116923801638) (lf 9575653213214728)) (node (lf 8468585999) (lf 10878086297624) (lf 8468585999) (lf 8468585999)) (node (lf 29180138181) (lf 7893279647489068) (lf 29180138181) (lf 29180138181)) (node (lf 120491) (lf 31999188028) (lf 120491) (lf 120491))) (node (node (lf 41759383) (lf 26217568284) (lf 41759383) (lf 41759383)) (node (lf 23802239120) (lf 14588952215576) (lf 23802239120) (lf 23802239120)) (node (lf 13040392721) (lf 7471892886746164) (lf 13040392721) (lf 13040392721)) (node (lf 33353271) (lf 8177086256685064) (lf 33353271) (lf 33353271)))) (node (node (node (lf 10231303) (lf 205077) (lf 13490531108884) (lf 10231303)) (node (lf 87715) (lf 17479217511478) (lf 87715) (lf 87715)) (node (lf 16525325875) (lf 15420836846620) (lf 16525325875) (lf 16525325875)) (node (lf 114397) (lf 15421642156108) (lf 114397) (lf 114397))) (node (node (lf 23123270282) (lf 198973) (lf 16379168218162) (lf 23123270282)) (node (lf 61170345) (lf 11564216242192) (lf 61170345) (lf 61170345)) (node (lf 17480431529134) (lf 15414394394654) (lf 17480431529134) (lf 17480431529134)) (node (lf 8530729332999330) (lf 29977296946) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 28097979021) (lf 202101) (lf 6697148158074922) (lf 28097979021)) (node (lf 25682075307) (lf 7469964983286808) (lf 25682075307) (lf 25682075307)) (node (lf 104011) (lf 7049679344792620) (lf 104011) (lf 104011)) (node (lf 32139746991) (lf 7328538151626760) (lf 32139746991) (lf 32139746991))) (node (node (lf 21649239701) (lf 30107549724) (lf 21649239701) (lf 21649239701)) (node (lf 8527424343074466) (lf 8952244107526168) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 108227) (lf 7895479744502836) (lf 108227) (lf 108227)) (node (lf 119513) (lf 12116139466764) (lf 119513) (lf 119513)))) (node (node (node (lf 9808654857) (lf 215327) (lf 12114507882516) (lf 9808654857)) (node (lf 8034429471640226) (lf 28505319488) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8809174868251802) (lf 11840973199390) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 25475661) (lf 28355622920) (lf 25475661) (lf 25475661))) (node (node (lf 21378702987) (lf 204101) (lf 8385310030842916) (lf 21378702987)) (node (lf 8245123388097674) (lf 7893275889392656) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5840189336398889988) (lf 7893279110618152) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342693) (lf 29973575716) (lf 64342693) (lf 64342693))) (node (node (lf 40708755) (lf 13421542128656) (lf 14317294483504) (lf 40708755)) (node (lf 32128196263) (lf 7893139524179992) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485732934) (lf 8951422158153772) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29139505) (lf 5992768952880136) (lf 29139505) (lf 29139505))) (node (node (lf 15482395) (lf 15415081746462) (lf 15482395) (lf 15482395)) (node (lf 10844765189326868) (lf 14591099686940) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 48729) (lf 7895067696074806) (lf 48729) (lf 48729)) (node (lf 125661) (lf 11701117277196) (lf 125661) (lf 125661)))))) (node (node (node (node (node (lf 5639) (lf 33353279) (lf 8385581687526412) (lf 5639)) (node (lf 49100427) (lf 22591340584) (lf 49100427) (lf 49100427)) (node (lf 32930883237) (lf 12804923349020) (lf 32930883237) (lf 32930883237)) (node (lf 61011) (lf 8951011183467574) (lf 61011) (lf 61011))) (node (node (lf 27022135943) (lf 199973) (lf 6697282644239380) (lf 27022135943)) (node (lf 5298136284355380230) (lf 15420057501768) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8202775069) (lf 7893140329486366) (lf 8202775069) (lf 8202775069)) (node (lf 59095765) (lf 15352396292104) (lf 59095765) (lf 59095765))) (node (node (lf 27821153927) (lf 216393) (lf 7330053738222628) (lf 27821153927)) (node (lf 8200149547) (lf 7260369503938576) (lf 8200149547) (lf 8200149547)) (node (lf 14595424355460) (lf 7260372725164072) (lf 14595424355460) (lf 14595424355460)) (node (lf 29150759) (lf 29974100006) (lf 29150759) (lf 29150759))) (node (node (lf 11416119827) (lf 12528860032016) (lf 7331842055243824) (lf 11416119827)) (node (lf 8385998717799566) (lf 11977609993240) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32132931275) (lf 7471479764576302) (lf 32132931275) (lf 32132931275)) (node (lf 25303558692912) (lf 8174200038640648) (lf 25303558692912) (lf 25303558692912)))) (node (node (node (lf 99979) (lf 199555) (lf 6695220254615566) (lf 99979)) (node (lf 21650814607) (lf 23396646958) (lf 21650814607) (lf 21650814607)) (node (lf 50163367) (lf 24179140636) (lf 50163367) (lf 50163367)) (node (lf 102039) (lf 8951011720338490) (lf 102039) (lf 102039))) (node (node (lf 3938827) (lf 203051) (lf 13078754262052) (lf 3938827)) (node (lf 5513169417) (lf 6343651677450256) (lf 5513169417) (lf 5513169417)) (node (lf 8740695599) (lf 7471477617092638) (lf 8740695599) (lf 8740695599)) (node (lf 15491736383696) (lf 16795909023756) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 6581132813) (lf 218453) (lf 16377276037156) (lf 6581132813)) (node (lf 46488205) (lf 15412515340304) (lf 46488205) (lf 46488205)) (node (lf 14112033289) (lf 14591099705384) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 29976721456) (lf 31333388969) (lf 31333388969))) (node (node (lf 12389946041476) (lf 14594741413912) (lf 16386402865212) (lf 12389946041476)) (node (lf 12868113) (lf 7471614250740760) (lf 12868113) (lf 12868113)) (node (lf 13040393805) (lf 15416541872174) (lf 13040393805) (lf 13040393805)) (node (lf 64349909) (lf 7330599735944200) (lf 64349909) (lf 64349909)))) (node (node (node (lf 43324037) (lf 197903) (lf 15962004813838) (lf 43324037)) (node (lf 15414813339792) (lf 15417364758580) (lf 15414813339792) (lf 15414813339792)) (node (lf 86681) (lf 28476211228) (lf 86681) (lf 86681)) (node (lf 111305) (lf 17483234322496) (lf 111305) (lf 111305))) (node (node (lf 3896777221) (lf 212277) (lf 13079559568426) (lf 3896777221)) (node (lf 31319216807) (lf 5921851526102032) (lf 31319216807) (lf 31319216807)) (node (lf 25684700847) (lf 8949633572697118) (lf 25684700847) (lf 25684700847)) (node (lf 117411) (lf 15971277393940) (lf 117411) (lf 117411))) (node (node (lf 21647138441) (lf 209251) (lf 8597103728156710) (lf 21647138441)) (node (lf 14910510631) (lf 20421031960) (lf 14910510631) (lf 14910510631)) (node (lf 31325522569) (lf 7049267027929132) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 6202088480577544) (lf 61707947) (lf 61707947))) (node (node (lf 41758343) (lf 26220194844) (lf 41758343) (lf 41758343)) (node (lf 5514450355327091730) (lf 7895063669542936) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 30253883081) (lf 14180391878708) (lf 30253883081) (lf 30253883081)) (node (lf 66973427) (lf 5780013988191244) (lf 66973427) (lf 66973427)))) (node (node (node (lf 39657095) (lf 214297) (lf 6203739358644244) (lf 39657095)) (node (lf 5262036981152760836) (lf 15418170064954) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25684698795) (lf 6063278089326622) (lf 25684698795) (lf 25684698795)) (node (lf 114379) (lf 8952251355283534) (lf 114379) (lf 114379))) (node (node (lf 10611335695) (lf 209815) (lf 31180509244) (lf 10611335695)) (node (lf 5370334616419582986) (lf 6133919832889360) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17071677) (lf 8951420279105566) (lf 17071677) (lf 17071677)) (node (lf 30722629) (lf 28374548560) (lf 30722629) (lf 30722629))) (node (node (lf 6203464102779016) (lf 215971) (lf 13079533877290) (lf 6203464102779016)) (node (lf 32124526247) (lf 7048439709847576) (lf 32124526247) (lf 32124526247)) (node (lf 16108059722890) (lf 23105404972) (lf 16108059722890) (lf 16108059722890)) (node (lf 17486886587598) (lf 13490527963144) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 42283669) (lf 13423424854046) (lf 42283669) (lf 42283669)) (node (lf 8201201189) (lf 21226339356) (lf 8201201189) (lf 8201201189)) (node (lf 6128983214411523140) (lf 12806267106358) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32298555) (lf 5992632050796556) (lf 32298555) (lf 32298555))))) (node (node (node (node (lf 4650039322884967428) (lf 34291441343) (lf 7330462833860620) (lf 4650039322884967428)) (node (lf 9996488740972556) (lf 12392634017836) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16791892478100) (lf 17477865592860) (lf 16791892478100) (lf 16791892478100)) (node (lf 6165082517612825622) (lf 13768878751802) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 27022135941) (lf 208165) (lf 14313536387092) (lf 27022135941)) (node (lf 5299825684776764422) (lf 34134096972) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740166173) (lf 11978412153886) (lf 8740166173) (lf 8740166173)) (node (lf 48719) (lf 14521858017292) (lf 48719) (lf 48719))) (node (node (lf 23529856651) (lf 216397) (lf 6697147352768548) (lf 23529856651)) (node (lf 8199099917) (lf 12526288923664) (lf 8199099917) (lf 8199099917)) (node (lf 101959) (lf 7893828866436136) (lf 101959) (lf 101959)) (node (lf 61197991) (lf 14523476500522) (lf 61197991) (lf 61197991))) (node (node (lf 11416119813) (lf 15419373043728) (lf 8389847126954032) (lf 11416119813)) (node (lf 90673) (lf 6415945641256984) (lf 90673) (lf 90673)) (node (lf 32132931215) (lf 7471617203530798) (lf 32132931215) (lf 32132931215)) (node (lf 64349875) (lf 6696731277808648) (lf 64349875) (lf 64349875)))) (node (node (node (lf 68101) (lf 206083) (lf 16376747580430) (lf 68101)) (node (lf 25677872783) (lf 14594747181102) (lf 25677872783) (lf 25677872783)) (node (lf 25683650215) (lf 17478939338780) (lf 25683650215) (lf 25683650215)) (node (lf 23374409) (lf 26863505472) (lf 23374409) (lf 23374409))) (node (node (lf 40704651) (lf 216367) (lf 11704633152550) (lf 40704651)) (node (lf 14103629321) (lf 7891764060893200) (lf 14103629321) (lf 14103629321)) (node (lf 17062723119) (lf 12528167971870) (lf 17062723119) (lf 17062723119)) (node (lf 15491735330976) (lf 28357195790) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 10884489743) (lf 210267) (lf 7331840444631076) (lf 10884489743)) (node (lf 6589011495) (lf 7895062595801104) (lf 6589011495) (lf 6589011495)) (node (lf 5912387943877872648) (lf 6345167264046124) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61182633) (lf 15972895346736) (lf 61182633) (lf 61182633))) (node (node (lf 14592727393412) (lf 15419375140888) (lf 14592727393412) (lf 14592727393412)) (node (lf 17064465) (lf 12802243720216) (lf 17064465) (lf 17064465)) (node (lf 21274185) (lf 7895891256059950) (lf 21274185) (lf 21274185)) (node (lf 125621) (lf 15961199507464) (lf 125621) (lf 125621)))) (node (node (node (lf 51714693) (lf 211217) (lf 11291507836948) (lf 51714693)) (node (lf 30107054224) (lf 13425310200886) (lf 30107054224) (lf 30107054224)) (node (lf 8471737899) (lf 15420031537180) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 15420031539272) (lf 47691) (lf 47691))) (node (node (lf 10346576397) (lf 210231) (lf 12255731147824) (lf 10346576397)) (node (lf 46486181) (lf 6414432739015696) (lf 46486181) (lf 46486181)) (node (lf 34275686063) (lf 14589757521950) (lf 34275686063) (lf 34275686063)) (node (lf 118435) (lf 28363538470) (lf 118435) (lf 118435))) (node (node (lf 28093784719) (lf 205711) (lf 16377544472614) (lf 28093784719)) (node (lf 8468057615) (lf 17475181230104) (lf 8468057615) (lf 8468057615)) (node (lf 31329718921) (lf 7893691964352556) (lf 31329718921) (lf 31329718921)) (node (lf 122479) (lf 11014210853896) (lf 122479) (lf 122479))) (node (node (lf 78361) (lf 51150876) (lf 78361) (lf 78361)) (node (lf 25146780339) (lf 15413589088280) (lf 25146780339) (lf 25146780339)) (node (lf 30119664840) (lf 7472854959427636) (lf 30119664840) (lf 30119664840)) (node (lf 64868023) (lf 5780426305054732) (lf 64868023) (lf 64868023)))) (node (node (node (lf 52252295) (lf 212253) (lf 6907426805663764) (lf 52252295)) (node (lf 5263726381305709572) (lf 17480968371258) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25145726619) (lf 11566095290398) (lf 25145726619) (lf 25145726619)) (node (lf 128723) (lf 14519709476872) (lf 128723) (lf 128723))) (node (node (lf 10615528967) (lf 217409) (lf 14319999819844) (lf 10615528967)) (node (lf 5372024291182003210) (lf 11839094151184) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 35395) (lf 11842318522408) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 14522132745252) (lf 64344805) (lf 64344805))) (node (node (lf 7330465535302792) (lf 210303) (lf 16378081343530) (lf 7330465535302792)) (node (lf 25681548967) (lf 6133920906631192) (lf 25681548967) (lf 25681548967)) (node (lf 11687544482993220) (lf 17477865603116) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 17486885526702) (lf 6203737748031496) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 56967833) (lf 13425303909406) (lf 56967833) (lf 56967833)) (node (lf 15717393957) (lf 17475986537500) (lf 15717393957) (lf 15717393957)) (node (lf 29718055573) (lf 8949636793922614) (lf 29718055573) (lf 29718055573)) (node (lf 128699) (lf 6907425731921932) (lf 128699) (lf 128699))))) (node (node (node (node (lf 83589) (lf 17557083503806) (lf 14312462645260) (lf 83589)) (node (lf 9998691925764108) (lf 12804950881324) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 10911423350197270) (lf 14179586563100) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 126681) (lf 15418152484922) (lf 126681) (lf 126681))) (node (node (lf 27022144137) (lf 204071) (lf 8598475701782548) (lf 27022144137)) (node (lf 31052357287) (lf 17482447125582) (lf 31052357287) (lf 31052357287)) (node (lf 11122667829090332) (lf 7471065300229150) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 114383) (lf 14523468636172) (lf 114383) (lf 114383))) (node (node (lf 6132957785691270) (lf 215375) (lf 8385997225615396) (lf 6132957785691270)) (node (lf 8199096845) (lf 12801166832656) (lf 8199096845) (lf 8199096845)) (node (lf 52792967) (lf 8949634914874408) (lf 52792967) (lf 52792967)) (node (lf 64868007) (lf 29975148586) (lf 64868007) (lf 64868007))) (node (node (lf 4974933052512019460) (lf 13423423281176) (lf 16791473518642) (lf 4974933052512019460)) (node (lf 12869161) (lf 12389926856728) (lf 12869161) (lf 12869161)) (node (lf 32132402831) (lf 12805196510254) (lf 32132402831) (lf 32132402831)) (node (lf 125557) (lf 8385581150655496) (lf 125557) (lf 125557)))) (node (node (node (lf 5511685) (lf 222127) (lf 11426507803662) (lf 5511685)) (node (lf 7824008820896910) (lf 12806024623156) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 48065193) (lf 17479207775260) (lf 48065193) (lf 48065193)) (node (lf 23368217) (lf 27669338176) (lf 23368217) (lf 23368217))) (node (node (lf 44899979) (lf 201009) (lf 13079022697510) (lf 44899979)) (node (lf 14105727497) (lf 11976528377872) (lf 14105727497) (lf 14105727497)) (node (lf 8471207455) (lf 7471615056047134) (lf 8471207455) (lf 8471207455)) (node (lf 54887) (lf 29972572180) (lf 54887) (lf 54887))) (node (node (lf 10884489737) (lf 211297) (lf 11704606938150) (lf 10884489737)) (node (lf 8468586023) (lf 7895887229528080) (lf 8468586023) (lf 8468586023)) (node (lf 31327621831) (lf 7048854711065644) (lf 31327621831) (lf 31327621831)) (node (lf 122603) (lf 28374507580) (lf 122603) (lf 122603))) (node (node (lf 6565383) (lf 22591328284) (lf 6565383) (lf 6565383)) (node (lf 23802499729) (lf 13764315349016) (lf 23802499729) (lf 23802499729)) (node (lf 21273161) (lf 7893830477048884) (lf 21273161) (lf 21273161)) (node (lf 64342741) (lf 8175849306094600) (lf 64342741) (lf 64342741)))) (node (node (node (lf 69127) (lf 220433) (lf 12253580518420) (lf 69127)) (node (lf 26147) (lf 14592999467062) (lf 26147) (lf 26147)) (node (lf 8202769947) (lf 30089975836) (lf 8202769947) (lf 8202769947)) (node (lf 38427) (lf 8952250549977160) (lf 38427) (lf 38427))) (node (node (lf 11839114384516) (lf 210235) (lf 23932729394) (lf 11839114384516)) (node (lf 61166245) (lf 8947707548285968) (lf 61166245) (lf 61166245)) (node (lf 34275683999) (lf 7895064474849310) (lf 34275683999) (lf 34275683999)) (node (lf 124611) (lf 28366159920) (lf 124611) (lf 124611))) (node (node (lf 28089588361) (lf 219505) (lf 8388196517322790) (lf 28089588361)) (node (lf 5444222897855681550) (lf 7047752515075096) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8177644761352328) (lf 7893829403307052) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17074789935) (lf 6202638236395528) (lf 17074789935) (lf 17074789935))) (node (node (lf 9857674860046344) (lf 27700010012) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32664022707) (lf 8951007156935704) (lf 32664022707) (lf 32664022707)) (node (lf 30119661712) (lf 15417347184692) (lf 30119661712) (lf 30119661712)) (node (lf 64344793) (lf 6906326220285964) (lf 64344793) (lf 64344793)))) (node (node (node (lf 5509489161) (lf 220445) (lf 11427313110036) (lf 5509489161)) (node (lf 24337795717) (lf 27691621440) (lf 24337795717) (lf 24337795717)) (node (lf 17205419664538) (lf 6133921711937566) (lf 17205419664538) (lf 17205419664538)) (node (lf 128667) (lf 14522662278152) (lf 128667) (lf 128667))) (node (node (lf 4866635143709728266) (lf 198981) (lf 11429460593700) (lf 4866635143709728266)) (node (lf 31590276779) (lf 6556269740055568) (lf 31590276779) (lf 31590276779)) (node (lf 100933) (lf 6345166727175208) (lf 100933) (lf 100933)) (node (lf 117445) (lf 15348108648484) (lf 117445) (lf 117445))) (node (node (lf 7088659) (lf 21915252752) (lf 12255704933424) (lf 7088659)) (node (lf 32128196267) (lf 11840167893016) (lf 32128196267) (lf 32128196267)) (node (lf 11687544482990092) (lf 17477865609260) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 29151793) (lf 7329637663262728) (lf 29151793) (lf 29151793))) (node (node (lf 8141339) (lf 14182426123294) (lf 8141339) (lf 8141339)) (node (lf 15719492117) (lf 12804386476060) (lf 15719492117) (lf 15719492117)) (node (lf 8600134121530516) (lf 14592978747446) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65922747) (lf 6203875723856908) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 83591) (lf 65089) (lf 7331837223405580) (lf 83591)) (node (lf 10069198377858062) (lf 17477875334188) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 50163379) (lf 12531118139420) (lf 50163379) (lf 50163379)) (node (lf 108183) (lf 8950599403475002) (lf 108183) (lf 108183))) (node (node (lf 7048439726935172) (lf 216361) (lf 11704364717092) (lf 7048439726935172)) (node (lf 8104935117636742) (lf 17484854656096) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740697655) (lf 6556683935967262) (lf 8740697655) (lf 8740697655)) (node (lf 25473617) (lf 29967284236) (lf 25473617) (lf 25473617))) (node (node (lf 7259959083474566) (lf 211285) (lf 13078728570916) (lf 7259959083474566)) (node (lf 45438629) (lf 13763241607184) (lf 45438629) (lf 45438629)) (node (lf 102985) (lf 14591099699240) (lf 102985) (lf 102985)) (node (lf 27562537) (lf 15971283161130) (lf 27562537) (lf 27562537))) (node (node (lf 28635900563) (lf 13425302336536) (lf 15969252575292) (lf 28635900563)) (node (lf 6588486161) (lf 8949220450527256) (lf 6588486161) (lf 6588486161)) (node (lf 8389164252630158) (lf 13767268139054) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 13096641922902068) (lf 7330462296989704) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 18098693) (lf 208137) (lf 12113702576142) (lf 18098693)) (node (lf 30241275545) (lf 26219681844) (lf 30241275545) (lf 30241275545)) (node (lf 93865) (lf 17479744648220) (lf 93865) (lf 93865)) (node (lf 56994457) (lf 14596199980096) (lf 56994457) (lf 56994457))) (node (node (lf 7118946179815563) (lf 202035) (lf 16789874468902) (lf 7118946179815563)) (node (lf 44388005) (lf 13763241588752) (lf 44388005) (lf 44388005)) (node (lf 17062194735) (lf 7049677465744414) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 14523470733332) (lf 118501) (lf 118501))) (node (node (lf 19499129481) (lf 220075) (lf 6908253855309862) (lf 19499129481)) (node (lf 14914708015) (lf 11565283686424) (lf 14914708015) (lf 14914708015)) (node (lf 31327621829) (lf 8948810818018348) (lf 31327621829) (lf 31327621829)) (node (lf 65920747) (lf 32804497468) (lf 65920747) (lf 65920747))) (node (node (lf 40185479) (lf 26218093596) (lf 40185479) (lf 40185479)) (node (lf 23802237072) (lf 15413589082136) (lf 23802237072) (lf 23802237072)) (node (lf 21273105) (lf 7894105354957876) (lf 21273105) (lf 21273105)) (node (lf 126707) (lf 8388192490790920) (lf 126707) (lf 126707)))) (node (node (node (lf 37556871) (lf 206101) (lf 14315164835860) (lf 37556871)) (node (lf 91811) (lf 17480967322678) (lf 91811) (lf 91811)) (node (lf 16524273195) (lf 17482429013020) (lf 16524273195) (lf 16524273195)) (node (lf 113363) (lf 17483234322508) (lf 113363) (lf 113363))) (node (node (lf 23122482308) (lf 203069) (lf 16791485081650) (lf 23122482308)) (node (lf 31319216777) (lf 7259544870211600) (lf 31319216777) (lf 31319216777)) (node (lf 17480431529118) (lf 17475986561054) (lf 17480431529118) (lf 17480431529118)) (node (lf 117349) (lf 55394364) (lf 117349) (lf 117349))) (node (node (lf 23798817417) (lf 205173) (lf 6908254392180778) (lf 23798817417)) (node (lf 23802500751) (lf 7892177451498520) (lf 23802500751) (lf 23802500751)) (node (lf 20748875) (lf 7471891813004332) (lf 20748875) (lf 20748875)) (node (lf 34288291535) (lf 8172963088050184) (lf 34288291535) (lf 34288291535))) (node (node (lf 40185493) (lf 30115938332) (lf 40185493) (lf 40185493)) (node (lf 8527149196461202) (lf 11566088993820) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 124627) (lf 8951010915032116) (lf 124627) (lf 124627)) (node (lf 33081643224) (lf 21511567372) (lf 33081643224) (lf 33081643224)))) (node (node (node (lf 4757210232804084740) (lf 217375) (lf 6697145205284884) (lf 4757210232804084740)) (node (lf 8033879178167428) (lf 30107549760) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740173365) (lf 7048715393062942) (lf 8740173365) (lf 8740173365)) (node (lf 25475613) (lf 29966235656) (lf 25475613) (lf 25475613))) (node (node (lf 23526186635) (lf 206149) (lf 6204153822991396) (lf 23526186635)) (node (lf 8245948021818506) (lf 8948807059921936) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5840189336935760900) (lf 8948810281147432) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60132005) (lf 14527769911332) (lf 60132005) (lf 60132005))) (node (node (lf 47000211) (lf 11566787350544) (lf 15966568216624) (lf 47000211)) (node (lf 32123997839) (lf 8948670694709272) (lf 32123997839) (lf 32123997839)) (node (lf 6020121941324106766) (lf 8952246791880748) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 53841) (lf 6203875186985992) (lf 53841) (lf 53841))) (node (node (lf 41760403) (lf 15419376713758) (lf 41760403) (lf 41760403)) (node (lf 47539877) (lf 15415736553500) (lf 47539877) (lf 47539877)) (node (lf 45639) (lf 8950598866604086) (lf 45639) (lf 45639)) (node (lf 65661148) (lf 6696731814679564) (lf 65661148) (lf 65661148)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c789e28de486338784b60ba9eee1289d0674384de1338dbe3748dd61519f827dd8e623e88a6a21880da14f64b792b9f7a44282ea7bb8072128a4b61378dd292c64b792b9f7a0ba9eee1f7a4b33ec9f8192bd10a0ba9eee01c84a237292c613764ab037853d929ce3231564a3029a3d14b1c7ca12d82ea7bb9f5a59987ce1fa9f4e7e088423c7a35941ad06a4b14017175801635e649f103840a016644f12a9122451851600385d5912e4067de42eb91382e9910cfde23d641739a9f7d742cda23b4504b412801d740c40a23b52673c79f8147dc9ca24a51774b291bd415c46208b504f129865a144851620980ba7da86ea7a94f172f18bca9249f752b6c9de3738bca27f466331d8bed0bae4167cf84b20ba860637c84fe0269e9a18a9f590badf5a9109f82413802a017809a7a680aa7dd80a20ba9eb90bbd2d245d42eb2f28dce10686629059f3e12c9d0a74082ea24d893227288967da82ee4b082f27d387fe20f87b50bbc4b23c48f1a7d387fe20f87bd0bacbca37389de46f905642d91f64ae83320cd89fa27f8f3e0ba82ee31b8ada2b48f1632d9266435c3b241bd06e43552c33cf833241892c1413e49e7ae9f5a9109f8219884b237c84fe140863e1ff9f264139f4e12a88a23c682f21e6a44a45f92ca453649f12c881237c8501926c6fa7da64970f38891924c9e2286648f0378c55922ce12398648747ea4834a792bd91fc0d214e6443910863e91dcdfa12ca475910cdfa12ca44291dc81613e64437c98dfa12c9f5a91088962289f4e203a41a00a8501910c816910504f7c9a4167cfa3ee199904e0349ea5910c6527a69f5a7c984aa37e86629059f3e12c850200880a27ae904e275a441413df269059f3e12c865a8fb866a14e8e2a7df492f12c892d198e476413866222587ca12ca47e37e850600a80a29069eba7d387d27d6647f91d9f827d687ee7ae87ca91ec0a29186477413866212c863e7c9a4767d39f5a22587ca2279f6a20f87ba1ed8f1e0bf9f821fb9eb991dc63e7c9904e198a4732289f5946ed2d2448504f1299f0a15f84aa7c987ca12c8df218f84f9198c7ca12ca44e198860624bcdf213e46631f2a44e9059f3e12c8df213e8502194863e00a80a27d69e9a7c99eba1fb87d21069f827d38f1e1ef8662912914641391ba24b646f12c80aa37f850191ac51602e9ea5919d05644a646312ca4614a3cd7a41a928d918cdf2141645f27980d62cb8e2628e645b3c09f79915ce7239d8cf1912e4169129f3d198df267cfa3ee198885e7da645344892d245a644f16b9f7a9058f027cf492f275892d912e44a1949e99912c15218485cd905c64a9056447449a42b4b59149900c57a12c86b690084fe35f8d8290a6403008802614e8d9217e4f3b3ce91764b492b51a7c6861a79f25416d05a460469f19686a21a7a401910c41a054861e24985ce90e91b990fc9e202a8dfe28450bf27880aa37f8a15418d06242f643b4b4914590dce7a3a6643344992d645e642f0ac9ed190ac53a909c03617e508b49a9089908c06e10689e205484aa22882f2176914641390b20cc8bc6286641f4b291f5906cf1e1f0641716784b29049f769058026017809a0289e9a7ae8df213e87ca1ff88167d39f827d684ae0bc8f1a2f2841a0cc90b241391761e68896228889a7c99f6a1ae85f1905c59e9049f7612c84f613f87ca20487fe2058d8236f9eba7d39f827d682f22f284ae3c68f3e4ad904e45d879a22588a22269f267da86ba17d641312c80aa37f84fd903d2ca444640b0a69ed1901ceee7df64037a99f7e05ba3ff3a185f97cdc4aa02e868a1455f2f427823f4b890f108ec23a00d823d599deee7d687e67ae565b5968b862db9665596df2e5998b525965f2f2df8b6672556675998b5e5955f1f02d8e0a145467f19f9f1e7cd86967d15f1f19a86627dc467f7c59f2e19f9f1d8fece6e27a8dba3af8acd8fdc16e39e86010ebcc160eb63f34aa920d8fbdf0a7cf865e7c963eb34a8bb631c8c558f9c55a1529ef18f8cd2a3218d552cfcd2e2cf4a871b9a3dd29aca8629a8c558f7ce863b563db39f8ecd3fccff23fb8db98f5e38e11d8ab710080592aacab630a8aa98f4c9e22f88df62864dc33708e4139fce8239f8cf18f3d2728f2d2da49063c7720891a6ee63c3100817d8efcd062f484228eed2468edd2ce43863b333f8422350a3af43792da49c63ab2b18b41406cd32315901a33c63a73848ed18e8cfde8e7c5e223c4b3f2898b3d8e6ca2634a8b8e2cd63973fa902d3b7ce861804edb3b78d923b6639343c92e243148eb0fd890e23248e723a8cee239638f0e183fe11d638b1bf85418e1e38661e89026066387241891e6b063831d78b7e06582718dfcd260fb8c998dece923a58db98ddc40611a637324fa36f1e288358dac78a23f87f5326c9528d94bfb2ec8bfa3268bd58d9c37610e6363057816633c635f12a869622785d18d6c2fe1ef635712884d57a5e35601c80667a563577f780627ba635302581b1) (ReplayFast.packedGroup 6 0xb983322f29f762f18e0a0ba9eee1288dd201e84de44392d64a58a0e28f8dc14a0c8067e087ca20089267ae4fa318d85fd249cf120ba9eee1288dd201e84de445929e4af8f3502bcf120ba9eee3748f35005c4be0ba9eee7419d0e7cf8016151854a1599f0a7de8842387853e00e80de03680ae93187c5212c9de2f289f902bdf3e0ba9eee005854a7c2854621084be1599f7a387853e0349ea603680de010803a14d865a7419d0e225a4c61ef87ca20088067ae9f8201e8dd202b9f2617b866f3768db902bc4a21828156173914e4b2911213740177cf866e210801622589261968fa27c980ae212a35e7d6484b0ba9eee3658e2a3879f7e7de8dca2124fa37cf866e00589263cfc6e62f8cef67df492721084be02ba3ed212c4be0ba9eee128860a19a8e6a174914e4b2911213484d61f2807a8d69eb902bc8960ba9eee00880360349ea67d6884a442910e4b492d6451916e02b9f26199867b055a4d102bc2ea7bb86222339f6a19e89ca1d88246093a4e1005c66e2109f3e12f82ea7bb84a22498f3e2f88fa293a86027c9a4063658f123c7854214d9f8200e80ae034859637487b67a99f7a1f281561349f5a44292d2451908e4a0a4d2005889e7df9f6a26d8ed610c8af207d640712f88421f1803a8fbc532150859638aa4493e8c4be3648da2150803a1f14be37cf866e210892612f9d06743a4068fb803a03780da03487c67a98f227d68c56212910a4b491462f89f263ee8fa1901df3e19b8e2a387a4492f8c1562f863ef7cf866e21084be14f8596916401739a8e06005635f0ba9eee182884212f884a44292d24518be20559ea68e286f67df9f6a472ce6a8d74fa37de9f3e19b86e69014f3f210892612f82ea7bb8036011814a1ed87c62008d967ae9f5a150807a188884a44291124b492ca45190822f89f261b881627a99e9a10691f52f8c2ea7bb862212885d69348e6a227a49a7df492712f865a2498036011854236587c5249c65a12f8926150803a03487c67a98da2199a4d5249c65a3648e2a1809f7e19a9f2519bdf3e12f9f0a249865a19ca3ee19d866e7a99f7e7da816e3a188ce18049277cf89264b4910a2129f59262c2fe0d7484b0ba9eee188898a7e084be3c78fa220182ea7bb84a27419d0e37a8f1613384d65998dd6372a35a7dd9f7a21289e20298be229a8a153c5cdea0ba9eee017808201e9f767ae89e22f88a19262c4a237487ea13449277c29f3e12f82ea7bb9122451898a24987ca20088067ae9f5a7e08622472a4ca7c982ea7bb84a201e84ce445929e4af8dd23c585d635d8f353c5c2ea7bb8dd2128800e05485167a68d723828f3e7de8bca3769f760278f15932ce7a0ba9eee1289f3e7d6862201e84ce44492ca46f90829329e9a10691f67a9816e9338601932c16219085fd47dc14e09381a1472c2ea7bb84a27cf86227ae807a13391124b291be7c2889692e91f67c9498b472914644884be0ba9eee1288822932883e1438e0235b8e0e7da800e02e9f7e7a9a4ee1759f263a186f205b86022259f5a272898a4008ed193bc2ea9399eed249df0a7cf84be0ba9eee24987b61ef8f1e7e0a4e60ba9eee3748896128a4ba7c988ce7da9f5a27287ea93784d192ed14644885d21738d6e003851547dc89623391f67da49274519f3e12f804600a82fe7aea4ba24987ba3618f123c7a4ee7e064f32869f7593bc2ea7bb807a12887f237484da445929e4af8f163cf64eb0ba9eee181860a17f9f25249c2ea7bb8926939c6227d6492722582ea7bb9eba01e84a21749f262339f6a7d6966627284ce44391124b592ca45b91be1d88926091841a938de9a19081ad92ec2ea7bb82fe7ae807a45191227c29f3e1288d6635b851600380ba7a9a4ba225a4d27c988ce7da9f5a599862227284da937d1124b2a4db46f8929934c4a218285cd92ecd6639982ea7bb82fe7ae807a0c080467cf84be12887ba3658f223c79f821fc84da44492ca46fa4d217199ee680a4ce7c98e6a92e9f7d935c6027c964d30ba9eee1fc8e667419d0e93486027c98e6a7df8ed62cba4c1934c2ea7bb807a1288d6613691124b291be399a4ce7c98e6a1829f7e173a4bb1c0a4ba7da64cf1ba85fe1909f6a1819e9a7d6841a2728935932c2ea7bb84a220888427c2854a144486305482ea7bb9f6a1288862173a4bb2279f59218d10a0ba9eee01c84a2218a4b7137a4af3748dca414cfae7e04fa320188460c087bd218c8627c2914a414912644282ea7bb80727da87ca0ba9eee1288fa27e0a4ae8d58d6214488222099f4e12f8f1e8d6966592bc2ea7bb85523ebcfb27de4fa30ba9eee1fa9f59218d10a0ba9eee01c9d0674384b692b9f7a387a4b67d388621f28fa28d5854692e8fae7e087f27ae884214fa35a03680de931cf22930cfba3154faf1518f1e3768e623eb8aa6279a37992ee4ba92c64bf0298be20d764bb37887ca38784b60ba9eee7419d0e1fc9eba210853e8d680da3c88a6a3984fa30ba9eee3748dd67e09f76)) (q (ReplayFast.packedGroup 6 0x44891464a5486f7d682ea21b9eed237c2ea7bb861612891ca1739f7e05586da7a9469312f80ae2109f0a20f80121e7882200588de238869217682e70b99e991a4ce7a7da869e7d682ea7bb9d06743869217e9a5e05e87ea33c8ffa7e046930ba9eee0208dd67d684a21b086be7df9ea638380ba14791224b4910a1a44fa316e877d234cd6e147486f128869313781b61fa90510b9c0968fb41af90e910902bc2ea7bb82e63e89f823748012225801612f84a247f80ae10388de10188d27d69f267da9266185869221b84de44292d245191ca1739f7e05481567a69ea619382861b681ae008822d21bc2ea7bb805e01c886d3e8c4be2018f1e1ef46931a486863e89ea60349f0947fcfde0044dbf49a91fd176c2ea7bb862e7d6414b1af85f902bc2e6004889600582ea7bb84a2052860618e864e7d688f27c99e9a01c815202ba40617385da3598d764ae9f7a06d91124b2908246f8dbe16187727c2868a7a9926624c841a7ae9ed211783ce122526712f82ea7bb87ca1fa92661ef4dbf0ba9eee01c801636f877e09181a14aec2ea7bb807200585ba36f877e0918fb20689f8242087ea4b292ba3cd40af0ba9eee01c84a245392ca44492ba06d9f7a7b480ae1f288064b140af00585ba0b984be0ba87be2248f1e0f39f8259980ad36fc41a7ae9ed2200a495052c01212f82ea7bb9d06743814a2338e7a7d69f6a36f85fa058817a7a68cf218b80727d6801222582ea7bba35e3fe91127e092ca1fa89ce9364dbf39e82e600584be0ba9eee128865a1ad86c21af9f0a7df9ea638380ba3a68d8636f8dee37687be7dd9f7a1f2808215484da1458acb46e9109052c2ea7bb9f26443814a0179f26004889600582ea7bb84a223c8aca7c2a35e44292d2451a4061dd877a151a4ba1a2a40a7a964070ba9eee128865a1b5a416174635f0b984be0ba9eee12881b67de8dda3a68da21ef8fb21f292c77e08dd21374acb16186c61dd41b70ba9eee37284a24b1414b0ba9eee06d9f5a7c9861600580129019e9a01c814a01382e622584be7419ed2916829a05f8cc22b28e9a3618dea37b87be7e088027ae8bf68d7841a605645b0ba9eee12887821de854616e865a7de85ce372914e90384d5901c0168fbe42e07041b77c980168fb9e9a90b81b58fbc2ea7bb80727d686160b9801612f9d06743a3ee3a68da23698e761ef8cf220088063459eba7e0a35e90198158fbc2e6004889600584be0ba9eee1288d8636f87be1f288021379eba444a4064b291be24c52c713784d64b1a3ed42dcd863688e990b9c04600a82e67d686060ba9eee18b81be7a642e70ba9eee0bf9eba01e80120b9805600a804622580161289f5a599a4069169f8237a893246f92ca44490b613783323758bc693c645b0ba9eee01e84a237484de445929e42ea35e0cc644b28a8ab1901c41a21bded221b9e998fbc5527c2635f2f18bca7dd8dee2864fa319686867c2858614c4927161853d004c2ea7bb801212fa35e1ee8f1e7e087b60bf9eba1fc8fa2249635f2109f0a20f9f6a2088fa200484be0ba9eee7d6a3ee7e0a41a01182fe7ae966601e8fae0ba9eee1288dca3828552137a35e4b491098fbc83e7da8fa200480167d682ea7bb87ea2739b766a2889e18e9f25680da0668089065fa635f0ba9eee128912245185124a5865a1a89f263b79f7d4a0ce0a3904fa30ba9eee12f80163e89f26443c6167d64fa37d682ea7bb862e3e89e99004c01612f82ea7bb9f5a004862e1859e9a7c98fa30588e7a3e840130ba9eee2019f8237488027ae807a7d687ca00584be12884de44292d244891464a0801244387c6208883e2109f6a7c292967c986360588fa217c869e3a1a35b1af9f7e7a98e0e4afc0ba14752971a1889e17485ce35b800e147510f011802a7b4886f0ac864e06b40134a082ea7bb84a22019f8237487ca2009eba01e84de445929e42e910a4b491467d684be7419d0e7a6841a21b910e7c280121549f7a21d87c600a80560b983020cc8bc62f29f764a58de22858a6a3858db94a5cd82286510f00584be21087c600e85321b386c61ad9f7e7da91ca7c940137a6886e2009eba7d6841a4a082ea7bb84a22019f8237487ca01e84de44492ca420910a4b4912200584be004910e4a58e0e7df86c2180804621d87c54a5c4be0ba9eee1289296180804605b87c67a9882202e85194a5c2ea7bb84a219686be91a510f7a691464489f5a0ba9eee1289f2605481a20918dc2175a4ba35b889e7cd9f6a7a98e671b4877d370c65a1df40137a6886e2009eba7d6841a4a082ea7bb84a22019f8237487ca01e84de445929e42e91124b2908244292d245191220058e6600481a20918dc27c985d61a38e6e7df4dc31e085e61df40133698d820ba9eee01e84be128800e00481520cc9f262f18bca3a19f767df8a1a383802a14688221f1486f2009eba7d6841a4a082ea7bb84a22019f8237487ca01e84de445929e42e801612f854616e858621b9f7a7c287c600a8056) (ReplayFast.packedGroup 6 0x2658019451cd2a35d512f34989460fe843944aca62448d2424b69205444d2ce491510f3d799d53c5c9623c550530c88d062ec9042679847e12096c656c8c622f592464b390e210b8196677504f4b692e53ebcbd60ea8f3f49092da4324f173488d062ec8f2e0fb8f5e675832210990de43892da4b390f6491843a3018bd5381d2424b690f535dcc862344d6b2f592464b390e21094d6338490252f8cf463d58db9286d1e2326892749f9101237d2da43748d33448d55218d0f24b891d11e4c3ee8df8693109867b43c92e2436451f0dea375143cc6a35044d702084d5133c1621b9a3fd132c10244892d241c414b3a18ed1006cfea004cf9a40a400b12d8e3292a40073e1a4a5000c2ea7bb801a7cfa4e60069f3e0008006002875a133400b001800a7da801a7cf9f5a272814a93740070049f4e0ba96667bb40030069f3e0029f6a274814a0069f3e0029f6a19680127d382ea7bb80067a980027c286fe2f84003209854a1d891724b284ca00040070069f3e0029f6a19680127d382ea7bb84a20019f0a209854a02e8762914850d001c14a0069f3e19680127d382ea7bb80061f79f82147916a4b4914619e8f3e7c94007052801a7cf865a0049f4e0ba9eee1288ef67df86e67c98156934914e45292ca4b5911245f916e1479f823748f1a13780061e6451f0069f3e19682ea7bb87621598fad144cdda3a6414b0029f6a0048d767d3401b0029f6a0049f4e35d80127d386927e08f1a0ba9eee37487de19684a27419d0e1449f260529f0a12d86ce1b288627df9ea605585de45392ca45f92861e4879a208801a35e8e0238189267de80de0368faa930414b1449f260049f4e1a49f823c682ea7bb87de0029f6a19684a22098792460929e44b91521479ea61b69f7e39a8e0e052451f05580ba23485dd144c0127d386927e08f1a0ba9eee1f7800a7da865a12886be1ad86c27a99f0a7df882602e8e0e1e4a43214744cb35a8d62128912a45f851213287911a4c2ea7bb88de1a48dca3eb48df0029f6a19680127d382ea7bb84a235b88627c288262869f7e1b086da7c99ea622d80ba14791264b5914a2379f59286c0127d3800a7da8a1a35dc89a7d64a1b19682ea7bb84a22189f0a35b80127d3800a7da882639a9f261af9ea602e851e44992d645e8d765998791218c6b61b3a4167c946932188a1a7df86ce1a49f09286ce063eb48633c5800a7da865a0049f4e0ba9eee1289f5a1f38862185862e7c99e9a1af86b67a99f0a02e882614791224b4910a18184da90b85461e048630049f4e0ba9eee1f3800a7da889a19684a2137910a4b4912245185d247f9f267c286be20992be7a9414b147800e177400b0ba9eee0529f264438009052c14a0ba9eee1ae86de7cf854a7c2400b05282ea7bb84a200292ca45392967cf854a7c286fa1bd9051002c14a0049f4e0ba9eee44492862188a1a1b186d67c29f7e1548e6a3839f7a92c84a21f78f1a00284dd286c86245f911205282ea7bb9f3e1599f7a0049f4e0ba9eee1288fb27e087de3c684de001a4721e6414b0049f4e0ba9eee128814a7c286c61b786fa1bd9f3e7c99f7e7a9860a286914e4b291127ae4003128911244a84d6000850d1a4ce0a3eb414b7d6904e7c980127d382ea7bb87ce185904e7c982ea7bb84ce1a4910a7a992d21c0814a7df400b0028d79413c0127d382ea7bb86ba1bb9f3e7df8e0e41391224b4910a93980127d382ea7bb9ebb13396671f39f59133c2ea7bb84a213384d2017808201e8dd27dd9eba8f49f8146fce1e46f52c705d8cf14aec6ba39e85f54a5c6d690582ea7bb84a219686d217581567a941c337a8ffd06ec1ba00981c147fc65a1ad88de7c9517745d9111470ce2a3a1a42615051bf0348541217c4be2178e1e16386c614d414b39a8149414df7e7a98a1b39a869a05585d51a7c6ca387858e91f469302e868a12886921458d6235b84d206b81b51a4c4a244891264b492d6442914a1348d6606d45db08b80ce31542e74a791c106dc1561a285d5052c68e383a44d02bcd0e2fb401705b8149004c0ae2109f0a20f9f6a004879e208801612f82ea7bb84a206d9eba599807a0b99f26218869218185da1a79e9a0588e7a17e86c21af9f7e7a98e0e3a680ba376851e7de912215492d244284d91a4c2e67c982ea5999eba7d688967bb84a21a4910a44492d24b2912246f8a1a1a79a5e1b0a359286c6367a6886f1068931218c2ea92b9eed1a4c2ea7bb9eba01e9666128a4b50b9c2ea7bb9eba01e96667d684a218591fe4b4910a92d41b77d680ae2109f0a20f9f6a20880160ba9eee12881b6181863a1939f267a6868647f92d221841b77d680120ba9eee1a49f762869f26185801600486927dd8a1a7c980ae2109f0a20f9f6a7d688220ba9eee12891fe4b4910a0b9886e06d8dd241442e70ba9eee01c82e5286c0a637b89e22388a1a8f492673458ffd1a4df5a02b88427c2883e7da88220ba9eee1288dd602086927c9861621b910a4b491ff))) (q (q (ReplayFast.packedGroup 6 0x942914a246893a5758a1a276657b24e895294288826ac5aab0fb8d2695e92e243ca37e10f81ce2209aa995ed1d242789da2469a966a481ce948657723791d595cc6d61dd656f48292ce429653f40f915f20e8d1234a801a10c8f1645796ee0da8d76321848a3538b9a6b28c6e38fa56a94fa50595ad6ee34a8d56353848a2d18b9a2e59aca6b480fa957ca22297515f20e8d2a00683ee3498fde3c58d7612195de1d6a55e6b78f82942914a409893a2679aa63a7a36669a90fe14281ca4aa915e1ac655f34a8d7612195de3448c8a353875a958a55e6b265632d18d262e39ace6b48ea20738abe948a4d62c0655f34a8d7612195de3448c8a353875a2d183ee03da4f24b890f246988826a964f3427827a0659acd935d22642764cb342a4d520ec01a3f7883a93ca4ca5be836a95890f24b890c69578c62959daf6499cf5a49965630fb8d268df843a6ab896263d9afd957e4720ea9af60c2a55b31ea42d946cfde3e08d32409a4ff7c28fbd5bdc3225bd64f3006883a3c5a4ca93f891a93c88826ab64f30fb8d26326895243c92e247487562764d6b3418d696a6cf5e3d69a99932d04620e628f0c88d69564c32210951a734999028d99ade24ea509303cb766b3483b6b6801a3c5883a6a2a5463459ad6316888a56496ed20edada33f801a50d83ee3498fde3c5a4f26b78d323e0a50a452902624e899e6a99a6a0dda36614290f243e92e24b390c6436923e49b91a620e882e3008c0e417a506350a4ca5bb8c963ef87763848f0a14da28d417c7e21f5842534fcc5a34f9ad694692653dcc01e49a905d2fbcf722fb65570da83a9954c0ee0ec651757899070659aed640cd26260a36563dcd3245256a3349897a8d955933459ad62ec9ace33f83ee349836a0c5a50643290ce4b692ce437924249d84222f48ad6143401b3f78f169458d2a344801a63e93ca35d8c869518d4e63c891a5a895921d4878240f99123e0a50a409893a26789963a789da63b98f6474850a4b8915a1ac81d26418ebe64081ba14d81967fb654b23790a15a8cb461218b962e696a264198fe0c48a2203e8c6e38f83a2297a53f8fc90d1493d27e49350af47a90ad006cd129518d2a3218d4e2d18d76120847e94f8f169528992937801a071a5521d4903e5bf9aa203b831209d9f130e8a3d24295ef77e19ef61549f11954d03e578654f43192274b89225952cd129518d2a35d847e22465473f7a5433d78ffd1e7cfde1e752a34b892a1460c4ba460653f34a8d7611f96ee3c5848257780ee3448fde4a18ffd0edd0ce07192ce42982750e8c3b630183a14a1cf2e3d78f5a6a29ad60c48bb23418c624a183b594ec482577653725fa4e994ccd1292acd2a11fa4a994bccb2328842594ae3d2476642f2eda42d949cc063008839948c1962d58271947d2aa4a9651b33f8d1a3d69ad62ec8c5a932a3ce35064cb3cb8f5a9329ad5945e502944990e41198f9944cfde268a509943ca022f9650b34c8f8240a65070ea83b20c283120c580fa6a29ad66b286632ed8d163dc8661940e5026b790466bf650340fa4f190bcf5a90b64ff2229a9d93ec21212764f7318a4712fbcbb63458bed93cd03a6b6516747a916593bc3ce83964eb1428839939cbb62fb64e374383a98edcd0a06590ce8ed84210d2c34a0cf8059937cd360e4840611d64db0fd890e0c48425935c19610864d334183160da8fad933cf9a45a64cb0c88bd545ecd3645e64c734aa4a992ecb1e08e410b044810a01664b7468a4b34b691b192bcbb227c8bcd467d2e246764ab3228d55929ceb692652574b89256307649b3e38f9636e51e747a91e548cd2aa48c64973dc926591cc3160ea646b34a88d1916c78a23a645334d89a28dd4bef0d18bed913ce1e398643337984f990bcd162fb40af2ed80ad441d1ea44164273608e61905ccee3ff640b43e8836901d2ce46963ff0eaa3ef49da3d34b390cd67acfbe676cf863df8db93c5d9da3c5903e67a6393344a35f3f78ffd3c5cf16676510f44390f18d6cc6a34683fa74184397e0cfe63f88db97dfc04606f5f7b2ef8fe23ca5f771a6a3017dac2162cd5f4f2ed8bed677cbb62f94f173c599dd7c2ce6e1445eef0da8c620ea5ed30bf87b57aec3f624184257a9c3aa7a6c426743c8de43246930fb836a1a48439741e3920ea59e70da912d678c38e051ca2e3154143050802205159df41199e6675cfd2633cd123ff57e338496c73768e61599ceb63b08db93c5cf1667a95b33e08d323d58fd240992cb39b8e993d9cf4a3d98db94afc31635acbb235a52973e0916b34c8fd240a479f1e788ed443d2e249b505334a9169100c40207e84653c5d10e5f899da41498ce3d699e22468f153ebcc622ec8fad4a1cf3e2f5524749f91e147fcbb2318836a0c683aa43190ca4b892da43c924210e8ca62f5518339e85f945fd2e24b75053676917e3d699e23cb97e23d799d6246905145fcd3635d99e641099d945ec9920e4a37545cc52e21a516b31e8d0e355514b) (ReplayFast.packedGroup 6 0x2fdcbb62fd4beb2ed8be92fccbb62fc4acf27a8acd283c9e22834a132788a112cdcd2e2cd4d5f34a8d5d28ec9e628e460312e860117dc4ba17d45ff12e85fd17ec4ba17e4b3b34b8b392cccd2e2cc4b4334b8b4140dcd3240d502734c902540bcd3240b47c312f87c11f1c4be1f147bf12f87bd1edc4be1ed47bb12f87b911ccd3611c446734d84658ddcd368dd446b34d846911bcd3611b502b34c902940ccd3240c642f264a4dd7decf8e7de469f12d869d900c632900638f34da38d909c392269847734d84754a9d2a60ea636728a8c558d6ca262e48ab18bbc03a0d6450f0dc8c6a34683b28fb850d8a0c36a8d65f6b10080597a9c08604c5e9b0b081416b9cbb63dba50d358cf963585a873f480115bacd2e2898c55576de927fc855e80c440334d840150dca7631552a70dc9aa5490d20643283a6305836a29798fa2e1a539488d2424b690ca0e8516349f922143ccde639841fb07e820601650df0dea451433de9a0e84a1b0659fbd147cd2a11f851d006cf160068c0e43c9ae62868c7a3218c8e50d4a1b2868fd29428f8234c90263a7893a6b990f2303801a3c58756433890627691de4aa92a64378d123538b4645892473ef8e3a3c350df3c58c0e28690f23f4a50a24e801a6b9875634c90ce24189da47592da43796fa48da565433d6ea6b092463448d4e6a189da47692ce43395d96a1c91a3ff8f5e6a156e7349836a10e523734183167ae50f33258a1a3f48d32303801a3c58f82942902643c890695c87568689e4a220888a0f683c27cc8c56002a27a157854e8bfa21a46fc4b290c50f33f48f8234c902641191be6b04a1b303801a3c58a1a43c8c7a3218c8e48d943543ccc0e2868f160069ea6241904640f96fe6bf875634a8d1291a8d4e43c89da251893e6449ab212083923e2878257880ee7929f323158a7205050f391a91d247692e24b390f24339f6a6a888766aca37e644848257880ee46c96e60e85f6b47592da437a4da3429aed576c3a203b80fa5768b9a6ae4a1b303801a6b99ea624183f63c59f6a6bf875694c9912349894622089da2869ab17dad03e3035ea740f9ac5795cfda3f58db95b9c30a5b95ae74118c0d482d2ce48254376b99ac26bd920e5be523750d904248d5a9b3d788915bdc88226d56f336e8be23df8fbd5b9e42e6be52470c2831690b9abd440d10249189d950dd0426b152df7ae928795d89d943bd1ea43b52375bf9aea6be920f03e91b334183160e89d0e7ae4d7747489d934fc37a11e81260f94c0f3c58d3e5bb8c0e6b68d2a3448c863538b4635d8b9a2e39ace5779ad234281962af80ee1d6827a42890a74b6921a2ba4d773039ada34a8c8634f96ee3c59aca03e8d763f48f8240992865f88fbd35dcf166b28d3e3039ada0069ab66b78d763429acd35dd6ee03e8d2a35d8c864299aa621d9a8a9368312438a3d20e850a73f18d2238f96ee03e8c6e3448d2a3538b460fd896a3de837294190c643390d24b892ce4aa925e4b790a6483901695a8a5e2988ef61208c0a5778cb609e8ad26b34c0f3c5801a6ad8d3e40e9ade3f4a50a5bb8d3a3039aa600489aa21d849269a87766a2872e243a1a1303cc6a33f8d1a0dca50643392ce49d8c0e1434d3f46c8d323f48f824098d3e6b691bf3448ffe458cf564b24d3f46c8fd2942801a458888263e8cfe3468fd2942893a6ad83f66a9a36643c8c0e4b8926e2228d4234f9a89458ccfe3468d323e090263a7893a32594363c5837a00489b26a99a6a1dd872e14291be5778b8a5b996f26b481d21ac915a45892e249f926e48d8d422ff8b055bccd322c58ebe315853678151bf3c59a6a1cb87766a9837a3259ab650d847a46f81260f9888a7b49a8a243878a8bb51bf3c59aa669a850a1cb877650d9aca2e08e3e5b991be3158e262c5800a3b5a4268a151bf3389e5a78191be11956e7795a2820028c5546ccc960068f166b7903a6b68d2a3448d76353a53212198fa577875a9589aca03d88826ad9ade94c98fa34a8d7612195de3258d123538b460fd9aa664090f24b8a4f1413d04e46c55d73f1896a916515f34d8a262e49f69452c72a142a1612fbcc7e2fb401334d89ae0044bd32ec8bd12f9c19610a483b2af8ae9006cf163f7801a10c83ee20e8d2a344915e5758d76321a5461228d4e2e6903e1d58be60da914a24ea50a6a89aee6ba891a0c48d0a5b8cc6e7a9514b0da83ee349843a43c92e247490c6276891a3ff9a8e6a68c6e91c4be7006915e575883a344a5463218d2a40f96fe5b896f2452a51a2468d0a5b98f5a5bd8791280cbe62808e9994fcd066aac3163eb55d7457883a006a53e3c58fde95e8d2a344a54635d84861d595d63228d4e95f8b8e6aa657f1d58b46344a54634a83ee3498fde95f89da2469aa26a38f824528e3e4099a823a78c9a4a8cf0e4a890f195fcd2a344a5465758b460fb8d263f791d247792e24aa90f242aa37e10f81ca95fa50a452899e698657f6baa51603d8279575c3ee3498fde57895d2)) (q (ReplayFast.packedGroup 6 0x3ca4e573958db98f9cfd23e08eca4094dff37fa4918f5d23249e5ad76b58bd56b6cbd26b5e3ca49c8d41604cc162bf4397604801a22383956b4c9666b3c3fa9375a8b2898ba92becec23ad8be10e5cafa45183955bbc8de10855df8fb91a50e5da8a6b58d165bb98120e595de6b68b8a46992723d68c7a90899de27b9ace6b2c1969715ab726b84696a2dada0e595de2e2a3d544ac9f2340912a2f45a6b0278a114b8e5362f552d33208d554a9caea303d21e4394afb6b3a5ca96b8d4a3518b460e595de5bba5ce60481963039ad64b88f5a67789ee97190ca48a92a62ff8c6e6b28b8e6b48abe69a8af9490ce5e3958a11303c3965779ace96b98120658d0a9728d4a3518d2a5bb83163039a8a30e924243884220fa83f69748fde6ad52435bb8c624b44c0f96b98125bb831631883965779ace065a5ca2d18c0e38e8e5e6b280f227ca5c64905a8b30396ee8f99a89978c9a2977cfea40a65db40a902624e8e9e1108b02975d23243f414703381456a2cc0e5bb8fbe2218f2e6a28faf0c68fad974cffe33c8dea39d8e99973c39612265cb96ba5a7344a5a5971cd0a237921a108a5c332b8ae11e8cf921e88f2996fc98e1e765bb101847596dc0460d365b329891234488bcd96bc39612765ab39f8b2a2b365a32898b35966de563ff43af0248a0d0e5dace96883ae3038b6e2d49aca6b48c8204aa5990e2c3960e265a73218d4d968dada0eb8c0e2e08b626b29ad2967c12a323a59b397a359965c9f22f4a5872b79adf487924969acea23aa9ade69aa51b26c92950ebe5869469ace2e683ae30396ee8f98c866b28c6e3558d0e604a50e6b565930e18059963c46610189b9962c9f282e65870eba57e94665833aa8b0595fcc86357657b32b8afd946e51a6b643070e1830595cc8aa32d656b3f4902d943cd0a0c5a50d35ecf7235e6567344a5633208d4d94ecde228465373cf83a5412d04a42c628f02a8dfe1415aa73f4902563ecabe2be51a733fa47d0ebd8125bb83ae8a3a51a6b684822e698fa6b28c6e0fb8c0e21f92a66a990c608f91a66408fd26b7651b604a28e5bb8cfe31aa47e49d92d38f492a730396ee21f92a50ebd6ee0eb9ada31a92d10ebd9e20eb52d35bb8c0e8f992d18ffc0a628452d360483ae5bb92d291fa3fe8a3cc0e5bb83128a352d331e8cfe4b49ad9908cc7a4b8c30a0c492e27d343af60496ee6b58c62341831694683ae6b3a4223509ada1208b9a63e9aca0da89f20e9a5073cf8bd10ebe51a60496ee6b583163418c623039ace941812a6b289f22f4924a494a3f241b83ae296651b60496ee6b583163418c620399ace941a4223509ada1208b9a63e9aca0daa50f27c8bd2494906e93d64235bb9ad630392768f4887e908650760496ee0c58d063188c0e9418bd248f92528f2823e43b92723509ada12098fa0fb836a10e843610881c606082d61db9a6a25e898625b9aa66b798f66ad650727b89f28e29ac993ccea22be64236a9a3fb0dca4f58f5d6ee303a3d68f9c37221f9aa58f5d8125bba3bf341a47e49da3b38f4a4f58e2ce5e2aa52934a48e418a3c8866a25f1f3788a09678cc7a4b44c0f30398114b8cf6a6a252db02280922fa40cb0328c554b5cdea37b8fbe3128aa14b4cd0e353438b0e280594b3cade2be922648552bf1f4a421280cbb628052bb341a28d1a4cd261a452ab34192bd059c1668fe529f34da3d54a6cbb28ef528b346a3b149fcf7a94d51ff34991fd135cdd6135526b34d99e1498c4ba4ae41b712981b5470c4ba470525f155a3e5496c55e7c751eb11f97c510fcd2610f479712da38912bc4ae1e5479b12b87991e3c4ae1e345171298515175c4aa17545cf12a85cd174c4aa17445df12a85dd27dc9de27d49fb27789f927fc9de27f44d312884d1137c4a21374aff3478afd2f5cbb22f54bcf2ec8bcd2f6cbb22f64447349844510dcd2610d44433498441405cd224054b073478b052becd1e2be4b033478b01136c4a2136514347a9141466d1ea46650eb49f90e947cd2d647c521f4aa921d42ad2aa42a513f4aa913d44ed2ce44e51934b39191419d2da419521b4b69219463d2da4634cb74b88cb546bd2e246b515b4b89159473d1ce4a652034739201426d26a426507b49a907942ed29e42e504b4b49049423d2d24234d7b4a28d7932dd25e32d50674988cb5307d25a307401f419801d146ce0a1298519937c37610ecd2610e647f31a8d433468d4191cc0461f048072018f1e0c088461ef4c9b3498c996b9cd166b94d6334c8d6134fcc9234f5ed312f9ed1234cd322344adb01f8ad9005c4ba005643312da47d133c4ba13363f712ea3f5906c4be9064a8738a8a858e5cd328e563ab34ba3a93b7c4ba3b7450712c8505140c4b21404a0b2788a09285c9e22854f2b2ef8f290c1cbc20c144fb12c84f913fc4b213f44f712c84f514fc4b614f454312d854117cc4ba17c4d5b34a8d59355cd2a3554d5334a8d51353cd2a353453b12d853914dc4b614d453312d8531) (ReplayFast.packedGroup 6 0x31853d422ce2a14d493724d81a242291c59fec0d214c67f72619c319fcdb4607395f1783ddfa793854a78367ef387a7dd9fac0c614e67e738785399edc8163ff58e307481ca6384acb2b2a7b59d9c4be14885269d98dae0166573229a571319cc6671867e33748f1a3cd595b25889562529959420d08206867df14e804236e67db3348cba95067d75ff904260067d3260896a65e67cf02da7ad9f2c96670c67c738a853908ccd2e34d815a08c67c334b8d2a9efc2ae2ea423309f82319eec24606c67b702e86a69eb59f367c99fe25d98d19ecce1234b8d3239b8ecd9ebce0e14567ab34b8d323b667a702e8e0a14567a305b8edd9e7d26e995cc5a995423302f823145bc6d63b64763055866645b876120cce2a90c41af06b85d520bc832306882d9e6cc8e325813d9e5c16e1b885f9005ce7a18e801598fce6e38a8b1e98f516f45b85d5480c6f217e507f480907d219cc52409902a38a86fa21985419e4cf1e1ef671b021827e9c65c972dd9c959e3cb522d79c9d725cb622e09c959e2cc7a3458f5a6774a8f2a38de20248a159e1cbd68eea4c987fcc5e87f67833768dea3ef510f0be816a01643432ff8c16350910e10e411331f81120d083e59dfc0923788a8e284677b39e8df218f8e999ddcb768ef672b345a4917b5e72a159855a15b9ed59cae72a15a85527bf672b9ca9edd9dce7728b6a24a182a2fd9dce7721838622884677388a86168b1676f9dba24a80c86268bf676f9dba0221889fe59dbc62e18aa2299dae76a891861a80b676b18786167f860078b5a00618ba20d9d9c2fe1f167632dda75f0dca3bd9d6c2860ae8b359d5c552156a219113c44e05a822d9d4c08e9d3cdf213f5ad73169ad59d2c6e614d6687316a6859d1c90e4ae674306582799cfce6e9cec6063a66737891a02e189a2f99a2e68a43d6733345a71d9cbce8617d672b157a1e99c9c37231aa6ed1e5c0960d7442f38a8795107c41e329842d9c8cb023278d419c7cf6e37b99dd9c6c15a06c671712d84b2171671302880aa2fa5bbf3668da63b550a742992716e9dbbe2e39ba55bbd6ee43d670f43d819634296ed9c0d9de9c09f4d9c2c7ba3c98f2240a448f101848d3bbe1ce3bba1d19c1df4e67782fe9c0c0a60d366ff3318cca23c66fb33a84759bdcfde33c4ab739d8acd0e1cc762ac41fb0e181f911bcdda17141fb07e838f0e1847211b838e2ad66a7926903107fc1fe0828059929c09a9a961477e0902f40aa4a640b4a37101846d083ca360838b357fde1467fd87da1f4a149851e0ae86b87e685143870ff838611a43070ff83059bcc7ba3c98f1e3ff505f3168cfe43d823e237a3ca49b84222f48ad6350483741788354a2c1961088cae2df8ae9063cc5a3418b7a0658d424a2927232b90a5007c18e00766ef0c48cfe938e4e293666eb2c78ba99b9c08606c66e32af8b019b7c5e223966db3f788ed102c40a1ef66d70dc836a64e65930e3a59193ccb6e2af8a2293c65972dba5959b4c1967e65d070c58c620fb9d059a0e68248f610f1f3a10d9b3c21211c66cb2e6812a3208ab19b1cc822e68d5d6aacd060dc9aa99b0c3ee5b9666f2b38cf1984c1e299b844587fcd0227ca6117fde0b21f3a09d741c376741a4dd465cbd646587f5420e40e4205fcf7f3a6c287fa2b618b9ff59b0c60a18986227fe61ff185861a8045fcf7f3a21a7f4861e87f5fcf9b09fce18aa2019b0c6121839fd58bbc0228bb450737e85059afc02601183599aec36a74196e59adc0a692466b3340a5972afa5959abcd022f54a932a48a6e3154e173868e1631566ab33d8bd59a5cb6e44a66930da9d0545dcd022ba9ade2f544d3134917624d64b79a5a4b61f5a6919a9cdf219485059a8c3720ea6697875a69686f669f27c8bd19a6c15619985cd9a5c7ce85666931faa14592de1ae1f7a149493c642460519749391958cae10a2f2a3297e2c3721e2896a3de95d692d883545be42a45b5e9f7e29e9e098a0519a3c3120ea668b23784299a1d10e995436303b83a10d5c36200a83559a0c23e640667f8ec90f999ec02604d6677317a595381cf2e3ff418710e8e062f5401f065818627d920200763df2cda3dd99cce5e2eb666f9758b0599ac31a0ea666720da66346790c5997c9ea33c665b0788435992c986992665733d8d41994c9f28ce664f3148475992c1ca1104e5b0fe896e10f479f101879d393ce4e3968db9991cdea990ce6e36e663f1bf8ed598eccae2ba66373a898f998cc0ee143662f480911d98acebe3ac8db9989df4e6778342988cdee284661f10d90a643d660f409902a3a7893a9838b05640c3ee640661b0fb8439985ca3a31566132f39ade2bb660f48e910610f660b436823e48998136048435981c23e10f6603223801997fcdf628265fb3128ab197dccaa2ba65f30fb842597bcabe32d65eb3df8f29979c1ce10f65cf28898f9088c20e016421f11d821e08880591e5c0d21e565cb4438d41971cd6239865af3f4a4233e090251ebc7ae)))) (q (q (q (ReplayFast.packedGroup 6 0x57ac75e57a696b06592a62f967ff260a7fd42bd0ae49469672afa939a58cf9e8d9695f7348bee6f269470738abea51695b0739c09a55ca262e4a891a54c1e29836933320a931a51c442975a945a53ce8e2b3694b1cc8271a51cb562bf694335f8ed502bcc7202b693f3208a262e38aa517bcfde23ca3a217b8e99427d09e09d68ef0e2a8ee5ba693b2df819a2ba68ab7cb8271302cd262af81ce2d5a8aa10d8c0aa4dd06643d69332e38d4da4bcabea23692b258895270644cb49680b6132692741e8101a48c7361d599f9a47c9622569b61a46cb922cf69172d481e2a2c69132d481e2111a5d6a2c690fa439c2e2589c59a43c94625d9c91a42c00614f690712d84ba497a7723c55f0f36689e636989ea7c3690302f822d37fc0aa37f68ff37b8a09a3ec812a3dc0a214068f337aa7d1a3bcf9e3e4a379363cd8e36a8e99a3ac53214d80da00152db2a092da28468e705e8601327ce7a17f4aef12c84ba1954ae72b98c9e2bb653b29fa53928bcdf2140410f28b810e2ab68e302f8131a37d7b627c979137dcdf6027a491a36cf9a40c4c273098cf1a35cabe97668d339e85f5088c20208868cf17a88f1a32cdfa14068c705b87156a2caae6a28aa9a30cdee9ad4ac72898ac5a2fc0c604e68bb2ce8b422898bada2dc1ca10f4a0331d8a01a05c9522519bdd656d95aa05998da2cceaa9b868af008802608b68ab2af81ce10da5d62bf68a71d5874a3c565f7328a5f5a28c9aa933689f2798bba315689b06981aa01668971b386c640d63078bda3062f2a0f9a05c946a0568932ac8aa6378a491a23cbb234090654edd3b24ed8059448d38e4e28059295d1222954a372668a358ddc99a8dd688b3f489b240a68872e4a5a1a20c94a24f986da1ec39226984719a7cd029a7681724f894a65d67df12da7dd9fbc4b69fb4be73428be59a3c3729a36697317a69589accc289a512b31791294b5cdda4b567d339ea8799e3c2c6a056777255a7d19d2cb629e35ad733d9ad597cccfe97c61f734ca1f56adce2a9d2486703688651e7c3926ad44d7264879d128c4a2135526318e9261470c6e64705adb3168cf66b65def31c9ded6b9cc766b9676b3f7a49596ac7a67de4b238fa8e262c88ed58acccf289ac17296a52cf2af92cd88acb7a2bba22a99561fb101846587dcbba2798c963e08c557e1c1223985ef731c8d0e6775eab7aa9ef6157856a87e5f0f3b48b41168c5a213f5ed73a894697aadf868ac854e89a525f7b59eaa497a1f61589f0d9a1c9e22798c922ab60079daa005235c8d633c41873418185979cf9a9a1628725da5e5429ccfa2d38abe429a65588ad21e49e5eab7b59f4288a854e8a1550f36e89e2543904640e9eaa542a78a4a5888a53e893a4d1939ea2093e626b94a60dc939e9dd94e9a20c3160fb96e641794e9a1bc5a64615eab543903a4119eaa36e66ef3258bba2798f8a9a1c38231563af24383f610960bb469a3ae9365eab2ee89e6010950a34c8f823f4a0ba3258c5621983c27aa62839a18439061c3220fb81857aac9e29e294fa51d9eaa0c8939d7aac9e29e28032015835e34c8bba3e089e63258c5600ca0a222383c650485027aa854e82760bb278a78a53e929624e8fd251d93460c6a0ba52998f600494c68a093e582ecc5a24e83724e7a6ee74194c626893e5543cdba278950e82e9492540903e5508d323e092969e29536a1b89e29e295362ee89e63258c5611683824ff94b64efa873246a871a1bd5024d7a86ea2094d22688491a20cc620c683aa43288de48d93bda1bc36a0dca86e4ff687f278a789a1ec63a3a660bb54093be278a78a54d803227a8056279903e5508fd24a5888a908935e124849e0d4831626889b211794d25199bbe2cd89061cd82ca83e550f36e89e200c8bba01589e6010950240f954234c8f829e2929654da87a222935e4ef8352546831682ca0ba24189f2534950e21d89a2323839a315687b278a78a540949254d803201593be0d78322a1dc91a82c68730c88d061e4686f26b94b5a13d4ea27c94f92b1c2022b18b35965cd0a31b83169655def3438be9231c99e97748c32318cb22304e573928e554aacc624aa520332288d13a1c16e3a19201779ddeea139e2e1889de5a13c60ea135def7939dee1859e2173fdcfe793686b027a86737ba491a18d272995685f1869d3da0fc022009824117cc5f217d8026a0f524f058924da16c4be12e88f5a15cf2a36e525b1299259a14c0c604c684f1829df9a12c02e06f6847410952da10c09a9d3683f36084fd461cde602684fd41ac2f23c684ae461906a3cd683b0a686d208e45d339a85d1a0dc84ea0cce1e14d682f3c68799748e82e74c9d3e1889d21a0be82e77b862a77e682f189862e793682b0fe96e5471c08e13f459b16691c5a09c102a08d07a446681f398a81b3648e99a05c5be1e05cff73f856277e681338a853da03ca9a04e680b0f38491a01ce1e14f680303180be1c367cb9f299a59ffc9766f341af06b84dd471ce1e) (ReplayFast.packedGroup 6 0x11c45cf18e877511cc69ea0d8e1e14d885611c8786239887664f9b062569b7512bc7867fd869e38782f219686c61ad86ce2398fb23ee881e40c86326e084ae855901285344af18c878e416915217484ae404a1d112bc78e416915212b861647285ce81745d3863a1c28768616174463318c92b6870478f1e6878e3c688227759dda03652b722688b686244af8669daa769a7e203692b620882ee12b506ba829bc1359caca3ea8f3a85a85f284e87da0bc8fb285f8dd23c68f364ad82ee1e6889622688a285b926285745f317c8d6682845f337985f241aa0ae21087fea96850117ce40238792be1e185f275b9d6a82988a23ec8fba83280da1f5887621388e682aa0b54afe0b2359c5f241a463322688a286345f30bc8de63ec8fba76c9dae1f2a7da76fa1ae85f8f1a3598f364ad82ee1e6889622688a285ba15e1ae863217c4d673598dce4afa17186bce1e036a19f32f8cde3ff5dbf85a9dbe861ce1e0365daf3799dad76ccde621d9dad41acde63ec8fba76ca40241a8876213884286fa18686ca1ae239889e1fba0ab2739b7576ce1661ff9daf19284f941acde6387853e00885029f687fe76d80d93cecfaa2b2a0aa858906a3879db276b8fb23eea1aa03688222108876867a46e1f882f23c6a1a612b8dce2f28f3941ae1623879db276ba0aa3ea8aca8508fb23eea1aa37487f20368822210906a86740db002853e0368c554afc0aa91ba4121ff864618ca16a8599fb64afa15d2b2c5ba165a161136caca136611396389c5838c0360098139835e1a2152a169834e0d28cba12a1fa87ce84460d3834a0d689487e288c60d71f487ee88e60d3834a0d61f5a0e184ae32e84287de84a632f1fc87e61f6a32daacc03600981310cbc07e0cb43e30f88a9e05044af3c684ada08c06aa088101aabc1ea4269155aaac9621a466c7120a6c5aa9c1e2aa8c37611065632e6a561aa7c486931581333e8b7a91f52230a583fe11951fb488a69d303d22608f83ee60449ff34280ae7bd830a27b8c0e10742070df847a08184650cbc32e47e89fdaa6c83e1ed43270bc83256a2ea926a28badaa5ca2a2ab6a933238c862eb6a8f1d6875657c6a8b00e804608d6a871ed9ed20c083e5aa0ccf633e8cfe62a6a7f002853e3878aada08e822128507f2688406977a3963148e8611d49f741f89f5a9ec08ea9dcde614068f71429a15496cf1e1ee44470fe83762598445206c81aa3d51f302c80620928101449cdc649689f647c9125993c02608d62b38aca64d297cc063058a5da31c5f6a3185fd939cc7e9394e8b3a285fda9cc21290b6a6f14286b1a9ace7a39c88f1068c06e10681a1a32c816a326a6702e8672145615b856a09e2f2a151985c0069856a633a285f5412c3121a4432b4128329948cabe2d581d22c0a4d7935a521a37e8de5e842fb0be834d987cabe2d581ce34281960fba61da97cfea4096a5b00a80221ef8d9614f45332138531173c1561736a572338edd14cc6f615f85312e0c2462e08b867196a533458f5a8d767470fda7453a3ce8e17e6a4f0c5a6b9a92d03a7236a4740e9bf5a90c8825286a073948e467e068b3a2c89762519c85a2cdc262589c4da05cb52a2c595ba05995989accea89a52d732392d59aacc5a9aa68e7316aa051ebcf921eb669f317a69d9e1ce8ea396767341a7859accb5e9ac6627345a6254afc61e4af42ff0bfa76596ccc5e96c650f318a50d4b8cc624b86a3f3e1aa3b3918fbd304cc124056a373978aada8cd04640e9651a8bc9522589c15a8ac8ee23d86ea2716993073a9922c04ca70788ca5a89ca2e1955a4b03c9a49a88cbc22ef87bda83c1e2a836a1f40e9b999c8cb620788eaa9c88441a86d9f60789a39a85cb8a98c450f03e850d95ed22608f81ce110843e305a579a84cdf21388e99a52c1caa524ac72e48ac5a83c95a1106a0b2d89bb5997cbba9974b832e08b8a58f51fb42e91f9a81ccf62f36a031c1871214b8eba36e69ff03d8a5d8f5cdee7954ca7409902a3a7893a9c8843e3298cae350a3d62c058132af81ce604672343f823e48c926e9c869fb2449c2d07fc76e07f82cda7dca3231569f30fba4dda7bc76a0e569eb6e3890e70969e72439b29a78c9120e551733a89889263c98e45c69df0c58bd5a76c3166e469d700b80520d369d38d881bda73c912a5e4ad32b4a88da72cb822dd9c5da71c0a20d766df267a6dda70cc2a2cd69bf254896261b69bb1da85e21c169871daa985a6dc4be12d8869a05c962a0569b30fb83129ae69af3d387ada6ac5569f369a7617831a63169a312f84ba239699f247a979296ca222d28a59a66c0d214f64eb0dd897a93a69970258351a64d23a4418435a63c96e6d446af3aa86ad960ca22960698b02f8059a61c5e2195529b06589f24a669831a685dda5fc066136697b342819e10a68aba2a843da5dcf9a26a90298a1c3fa8a169730648429a5be3622b365cf2d2a5cd552c75e1cd9549303cabe3038ae1981e606474660b0738abe9828429)) (q (ReplayFast.packedGroup 6 0x9698d1234a893a2ff8c0231b8c62249944250f9aea6bea5626b98e5e2e38bb63d69aee5789af23efa9463e18f7e6448dba114a455249c9b296b899e3ad9aba8dc91aa2499ad24f293ce63f990a76c8a016aee5ae3ad943250b9abe6ae8afa28050370e5888e21f888624e9f369219a9e6ab96fa0dca4c29359afe26c899e6439ac20fea82a9ae90fa3009035935d03e0e564c30c2831a9569af5921d0460e5644f0c2831a9569af97cdd046570509b246875e33541e71a280ba7cd81e6426913190eca7e69e63b33789a698cbc6ce9f162e3315885aa42478f213908901fc07e1e3484b01f8849573c0a220484f5447c0c20f181313cdc58e9134e430bca82d35ccdd2293856a5739116447a4824738f3635c8e41168c08e1686253024a62188ecc4a3ef623388ca13e18ba18988cc61e186a149876c816167892d86fc606204a479864e192187a1cd86ec61286261b718181b94b0cbca01f82f23c687e24b052e716d814132ce52a2764c1b25183fa768443f4b990f6261a64a10f8ea63068cb240549fb37589fa98b84a1859e1669a7479f1e78cee00461af084a879741c9527414693341831625189061a4619b9648c55863ccde908522f48a922e8f2a4069498bd5459d16648e451f266851d85fcfd61e84727247872627661770c58bd185ce55a9e2a16f029a621859d23e489a5cd855c93a853cf82977613b1018cf182fcfbe395889182dcd06a7760ab344a54545dccae45d60a70c58c629d9605f266a5b97eec08604d9fb700d81b17cbcd060c584217c9e54a1075ec33458cf1698cf5a6985e9708fa619776c4864515dd70de847a87e443f072843d771cf6a939443f261843d488c37a11e84024888109770ccbe3155dbf3448d4d76ed28610a5daf76b9f2ea525db70fb81962d5a60976ccafa96b5daf256a8b576ac9da21899e5768c31a9ae5d6f3788fbd75acc8e5ba58eb8ec90e1636cc8e2ac4dfb2c78ed925bcdfa25b897263a4dfb636898668b481b37e88196c1c80a7b45a7f1018fea26888f106dd1ba90e9f3635b81b516fcc4230a8c4e30d8e1616f8a763985a7b16e8e6169de2da8a6868a8234aff2afa4d62bf5a738b88a4e7c95a6f01a9e95699cb6a9955a6341483ce02b5a5fa888cf11cac72aa9b46b31cb8eaa1ac59477f386560e558ef65189f265358072ef87c15b7c75a5905673a2983961d0874e56e566f05c8235592dfba0929ec158ccd3297940cb0df80c9588e96e33c55f714f83c600155cf374a97d0e0c3820de89b5570d5c25b7a60260155c369e98060e59146570848263b95f65739a5e588887669856230e59146570848263b8c8657d95ce69783ee2548c9a74190fa69da3d26788d0e3da8b9a7d39a6e0c2961331ba6a1573c31224687925739a6157dcd0a69c55cf2468312412aaaa2519a7e63d9a65570e5a6451839e122914635195ce0e58d2a1de9a7206e875e065903e74b9a7e4a58fd2114a5d143bd0ee30755a763daa629cb9025274c9d2870559331883ee0c8a6b9561ce1239b950d556c5a646f52bf016a49ea3352b72dc89f296c50df34195913fcc47a4374cc73258f820de8d3611fa4c632f8cc63328c56908a45e11945d311f85d13d2cdba3fc87a73d287a697a51fb117a8390f7c3de0f08c55472c3d202285b60a4a8e1463c08a0d74f433d0964941aca229845037901a37140cc40641a4f433d0903640f9672451848a2229032584506b266a3a140dd03640f967140dda865888f8232192966a9a532a22a5a624e89a23a7955a57d8b4658c9586241873627691d6477918e94792463cb8f5e58483128da503340c88825885033592888e5708756561891a4a5893a27691d208fa37e569a5323d0d04659b4f3b467882d3c4e49a6a94d670c4a4e1357cc863e08fbd335d1029374acb0c691f9285c39221bc46a93e8475217c906a78478f373878d18cea0640d45cf3788a1511ccaca3ea8f3a11c85cd17cca7e28245d33228d5d173c5ce174a16637685f284e807a7679da23ec8fba85f87f237486323988d923658e1621183021f1889685a885e85c8bca3d0a482445a73a137485f37487f201e885e13791160b9a48224c8f421068bc6a1a9fb518ccfb285f8dd21fc8dda01e9d9e7688a3e18ca16a1e3a17229a830221784de44582e69208f363d08f122f187c6a1a889621b9fb5217c6169f4a15d1e3cbca212a4863d046333eca17e3ee9d9e768887621196ea2a48a6a85d8d5e85c8bf22f29069174c6321748e1e3348cd676e88422178536a0186b600ea7da23c87b518cce1e2f08bbe3378ce276d884221785361f186b623c45d33ee8e1e12b8c5603680de210853a1b38dda86e8e6229b8ef286d45cf75b9d6a82ba0a221085cd11ccaca3ea8f3a11c9d6e75aa0a238784ae3768fba3988c5629b80de82f853a1b38ef283145cf3878fba03644732b28faa3ce85f211c8d6512bcc3221580d911cce1e1e19ff612b853614ea83621580de11c9dc6770a4c111ce8361738632) (ReplayFast.packedGroup 6 0x34a952a225a6ee34493ca3f494bf40f94bd326c34654a94aa7df8c9a34a889634493ca3f4903e5484c9b0fe889640f8abe3478c9a43d8d2a34493ca3f08fd2a23952d54ad04641a952a4d7903e4fa936154acda636b8db63668d8a94c950d52ad04622593fe34a8d124f28fd2500d03e500536b0dea1f541acdae36d8d8a3698d9a41a950e0e794864da94aa40f93ea56c93c552ad03e54e93eb3e094aa864536b34e83660dca1923e0903e54a506b40f889641a9f7e34a8d124f28fd254b86924f15037362950d2d3cb4e40d506b0d1903e27894023f4a78a34c93f6225936a4f2923634488de4ff93ea49c906954bc9e29e29539545c9e2545552b55094be0e493ed549cea283155179e2953553cc9e200c805601380429e293b552ad2961169145521c9e200c805677b937a7bd53ef3e2a1913dacfde89d4bf331e8f6a2fc43470d194f23698dae36d8d9a362950e40f8d2a54b8c864518fd23e09296344a89e4eb845a4f253af63da5e24dd434753c834640f952d0d1e35254a8c8a0d1847e23443472798bba8d4952a322963252a93ae53c89e24fba36e5499dee0c28346521891a1e48d0a545636f53c89e62eea35254a8c8a58c94aa4eb93eea1c888a521635353c89e24eba35252a904254ba1f69e2888a0de9526521a8724fb635332594f22ee89e658ca84589dcd36101a65d864cd2a321a89d85fc5b2a9e60bb0fb905e6405fc73e28d360e4a89d7dfcdae7cdcdb63628da6366950d7a1c3ee9c3a61976dccde3348c556beccba32f8e156bcce7a9e55aef6d889427165aeb7218eaa6d45ac733fa0b96b0c19e06496696afc2b606e5abb1b2a4316acc5aaa325aaf243a45a0c8a52d6a8e1927f14cb73478abe32d92156a7cc5e94da69d6a5c8128d486556a4c24e7a15a8fa328fbd4a3c35e008a64d2b8d21e2b844a71298e0e4a35a837b8855687b4ceb1198cea457591348ca5cd643cf5a3ff4f533d4a17d642c3728db59070de847a8dd58ff1b687792bfc1ce1d7a61e3058afd485d2162ba58f30de846a119821226e58eb0dea375607c0967df8351606c31a95558172569431603ce6ea5092c9141e71214156ff34281960fba68a32656fb11782395a8e48e9854a5731789f22d28a2229550af0c580f29a790ae9d0542f0fb81ca50b467b0fba5f219e8439575ca9a2eb504f3de8fc6575904e405527f0dc927d578d19e8dc55d325d9049570ccfe0fba5ca5a855b363a923550fe9122d48c16983542f1ce8196a2a537b3da834d4ddc042015839aa27520325eaaa5218c9da218a37d2bee27a81f868a8ad473334c908a863a8e9006d42e1cc943e0e5801a570801a3258882222a5ae3e08f164809dda0f6892e4dd937a1e095b23ef925e2be908956ce5ae3e095b150fc73250b943e0e5801a570d046606544300f802e04c543f96b92963e08d323c58c8696983965108b9a50f87821d58fb23d58f5e13e8892214884e4978a723159e5a77a8552781544396b8f8251095b33ec943d510d1469699e9a4a58c863e08fbe3d58f5e13e889226a884e1dd925d50fcc8693f542f0e5903e50b54330fb8c62a93542f1cc801a607542b0f4a4a22ab54277b4a275508c372954541f0f583be31553cf14d908a3e59aa54f2c04e015841299751b757583f624391b643a90dd44ac0fa0c591294adc0f64ad532b2dea6314adcd024ad50cf03b90cd4ace60627652a70fd890e433473321f8731249cd0a76d4733223873293589264a59ab1249c8861cc89260e5a4d64a992b2602980e607893e23f878a9c2a3254acc8861cc89260e5a4d64a992966a89ac6246893e1e2a3267b496fe0c4a1154a9e14e6079ab25bf9aa22468312344a5a62d192b22e3a5626bb9af25788d0a2af81964a9841d4acd1460c4891a6ba8c6e9a390c6432823e237a37e1079912120a5153adc0f22b24d778fe9d0e48d49271cc929694047330e5888e1cc89264ac903e5bf49270e590465be47330e5903e249888621f8eb60e5865a24e8d7645192b2271a44e120981e578891a1cc89da47588de641841d4acd5b267551e74ac91e62764d773ad83964119afe0e587366ab8372930839624e93ca8f4a4064f3932a606823e2468d754f3daae0dc83966b0a37230083a94f2daae0dc839624e90fa476932a6b0932f23f89d94cae512643a61a606506b2d391a540dccfa3504eb70e5893a6a083729359aa23ad90466a74eb796b8e9e3e0941e5088d12451a5a632187363ad9a963ac8ebe2f88fbe42d8e553adcb463ad95d295884826a3980a63c83ee41a4eb76a4a5226024c1b1cc8eae9484927221887e223839640d8d3a570903e3068eb6249932a4cb943e5bf4eb7508941e50f9aa1306d42a6ac942650f49270e5893a2498eb626ca5ae26793ca306943250b8afa6754c1b0fe8c1a9ae830a0c4a55a60553cb4f293ce50fddb26754eb70dc839624ea44e0ea90c6432823e46b88de3ad9ac623f981e94ba4593adc93a2669912986981d249c3724518c86))) (q (q (ReplayFast.packedGroup 6 0x76951fb0218bba2f0815aa62501b2e9965a78e4c272ed8bc20f2c3ca0d44ba32ed8bc2a654b1b3088c2521ecd7e3608ed1113cba2117829a1b4848a1df946a113887a271444f11786d247e8b1a0a684963518c3a1228c8a314877a4068f963e3844e00f80428de546b117829a1b48ba292e946a271aa5e26d546b11786d20a6848a21e877d519cc5e92b4ba3117829a2e88495517d45e2df8b76597545f5958b8a727542f2df942d2c9cd2e30d8b2633c4ba3117829a2e8545b2e88495515cc5e061545339b8ed1406d01a2c48d4d512d5f24118d1257e48db39a868e23654473e28f8227148db9f3a44617548d723688d520cc58a20c53d31d7873657e47bb221887e1ee5303282a5fe75b512798aa5ad2f3d45a4c09f7e04b8d2e2788d123f4a65e0fa8f8296ba5a632193ea9e292968648e9e2d18b962e393d2517893a0d994563408c5e10e89f243d90fe8f2a51e2f38f2e44992454c0d45240f9469111c74e111512744994521ce9315449c7361d7930112bcc5212b406b01a91254d8c4b24d852c337392c1295cd02295504f25a904d4caccfa4ca49fb02089f950ecc6285d541b3e695a5502c7de9f849d327589d11e3c6fa1e34e431f88e41500c0e669b53ef318a0b50f8c5c20f8484b37388494f9c596a0d4fef1bbaa553e4cfee3e453df7c3812d4f1ccda89a53970239ab14dfc646a1b537b194a8414dac17aa534e8f05e8e8d007c9de00753639c5a9054cfccfa88a531f317a6b131fcc7e989512f340a6753e4cf92a6b498f3e7898d41ac9629ff4c9b33f8c99401c91ea5c41130de811207e4feb5cf831661747af3fb87ad20cc0c68cb4387027a86a0e1a6211bfc6fe20c4f6b1bca7a13b8cee285e866a8574ee319d865e8654eaf5fa850a60f4d5b7ea9fa21889f9d2e8cd123569dbe3228489111c19209c4437314a5e10d1c9e22798aa20a58aad090cd163da412f04b844609093de4f99bbe50042430908eae0d19bbe54243477df8d120909f7e3218346353a87e53e8436aa78b9a4d1939e538a59653a44370909f7e3218d4e2d1a87e53e8eae34a812e0d193160738ba230683ea9bb94a60dd94ea2af8d1e10d90f643fa88e48c90069b84eaf090844653142437df84460d1824240f8eae5378d2a9bb933e4fb83665219396532a67ea83a8a25124eaf40f9f7e34a82429bb812e0d19bbe30695224d8a5a62e6948641a4c1b12291452e8cd2a27a8bba344a6f5090c446090949e6ef94bd090df7e04b82422e8844640f94dd2e8cc8634a8f8244b9375090c24254e9f7e28d903e54b8d12951a8725264a3740f93c5090df7e1118242512937e278a78a344945e951a87251142430108d9a150804e04b82422549f7e3218d2a111834636981e228d89b6180a07281e850a1a3940a826888e3b88f824dd4a370d181e23698d9a28d8fea0108d9a013812e09083463698ee22718eae4f14a370d181e22548042366804e04b82427df8346278803236980569e28d12951835e6ef8ee22718eae813952e0c8949904bd4aa111834600c804e3628d367b58a364de94d24c795264d7936a9bb954252d89564ef951a06c8b560658c1a519899a40ca03a50e8ba204b888a50684fe52484c67f6552752a9ed64de839e12793be0e7931e00c805601395162f183160d4951a06ca6d14deca3611193ea40f94de3448f6928dded68318446531937a63a93464c5834600c8da6015804e36680424e7948653e83520c58a3608d899a853950a3b395254ded3160d18b6611194c600c8056013847e4d194860d4939e53e831606c94ea065937a7ec60c752a95017b5ded6810d1467df5ed71209f7d63ac37a013804263a5def3238aad6efcda63668f8296b88c63b558eb63a823687e4a370d18a36810a5126ef81d27b5a0c558cce3e957553b3e088c554dc3de1244feb3fa8ed6908552b0da83ee996537b3518f693abceae25fa0992facd1627880320158bea4de99dd544e2d68b08622883534f11e837a4d354f307392b152acd3a7df534f26ca6cd4cec47a86b53372af8d0aa5a512f34c8d123f4a5324f24cf703c8cf632394e133dc9e227980e603caa365384b070738fc62d98b0504bc12e397a685326e5ca98644471119f7d302cc0a4ef8d065454c0b33f8cf653c4447326834630284467769315111c44694c93e5111cd2a9bb94a622584320738446344a5a64f28b463f08fd22c19509302cc9a0d18c0a44b52eb3de901544bd3e653a889652194fa2ec93464e7831634183f63219fc60158dae1f180320d48d1e0138abe304931606c8b56065a4ca7e990da95ca969304c4824514c0b32683462788c129e28d129698b464d194fa3029316958939e96594e1302c9e29e294fa340836a2af83fa302a9923f08fc63a7a422542506b4f1953a9659511302c36a3024c1332694e92c1d1064ba90fe48c8ea225d8c122c14c9b278906a54a94aa0fe9f7e32695364cea78a4fb934e21d83664cd912e23f90f623790de4c955373269f7e) (ReplayFast.packedGroup 6 0x1ea4a6778408b01e9de20229cee0d6c08e16a8a2d022c1822ef8bc21f09e2678a808201e9de20d69e02022857e14680a2a8995cd146c07a778857e0209e1e78a862a0609d7a106980a5faaa2615b8022a019e3d022c07a778857e022435b0188082787826278a8bbe2f087c2789807a7788bb614687d20229d7a028888e0d6451b0209e1e155807a7788bb61468dfe78f8e0a0209e1e15580b678d8a4e040907276991ba526451b01e9de22ed8de614685ae3eca8fa78d9a125429e45146c07a77884db2ed8dfd0cdc082787855602d807a7788bb6146913241e810228f8a4e42f9e35025c7be20f88f1020c07a778864a020408b01e9de21f487d675e881a791408301e9de2020a47601e859e778408301e9de27918082167807a5739de1020c07a7789d7a167a41278d808278f91865569d261ff9e2a789841a4b0408375e807a778859e9049e362f2808273b8c363088e3a2938aae022937a749408b2ed9ae2726819e626408301e9de20208df2168408301e864a778407b01e808a75e407b7698336755807a0209e3e02584da16d82be20c9e021548e0a02e9a6e44291ba370851520cc0960209e3e20c9521136c0960f68336755807a0209e3e54984c2787865615980860a99a6e44291ba1369e02164a851136ce0aa9943370209e3e2e8809613095260cd808278f85b61df86da54843370a4827e1954107024a865020c09654986062ed85c22a39e360208dd6041808a75e8fb27918bca3d087f2137911a36f90622b6884a28f8142838839e0cd81969b99d25022c0960228c25041c10676984c254980960af8655041d49e025c0961369019025c4da0419e3a73b8fa2755825a02c8c363368b363c19e1e3ba85ba025806669b95be571911a2d6a925136c10678e9cee3e89d5609680b201984da28f92fea099a6d4bfceea3088c3604184da2a98de25498f06787876a16e9cee2ed854e7808e1e14e802292444db5498f06787810678e9cee3e89d5609680b23ba86061369e36292a8221539e02173cdda3cd44db3ba8f067878fb27918dd23e89d5673b80662ed8de21738f3669e80a67808e1275e854e79087f21364fa33c19e1e57e9cee3ba8f06787869e780854e0199a6e44291ba60f8fa1041cf067878eea16e9cee01981060a8869e780854e69b910a46e983e1df410773b9d5602c8eea3c19e1e16e809601992fe1df901a7699a6e446907a0418a3e2eb41070198ce23368c3630f81060e7849a2ea84761b58b414bfcf0652d9e1d406dcee3c19e1e3ba85ba595877d3badcee78f95a678f8eea78e901a5484eeb3ba9cee3c19e1e549826663a501b78f8eea0919cee019856a69b911a41e80964069d5602c8106769839e127501b78f8eea09180969ba4eeb73b806615a9a6e446907a3c19e1e0258eea78e8ee6790901a04080b202d9d56780858638a9ab9406ca3e52d8bad3baca5204080b202d9d5678085861bf8eea7904f074069e3a3c18efa7904f074069e3a4bf8f0678f52ff73b901a78e826e019856269b911a41e8bb638494ea12d802e78080b60408a3e29285ce78d501b73b80661589a6e445a48240695a64bf940a78f52ff73b901a5699e3e28f9bbe790501b73b80661589a6e446907a52a9d564069d26098810202d9e0298f94d1406dcee158806669b911a41e94aa75580960a2a6ea534409773b92fe0259e3e2e8cf027874097787946a54984c275b8ba2790901a2e68656019856269b910a46e8ba27909ab2780911a41e94aa75580d212d946a2ee8bc2056805a0259ed675e501b6ef9e1d2e8c5620199a6e446907a52a9d5651a8dbe2c79f0e78080b6040810609182620e79d262e89d7a7ec90197b5c0661589a6e4468dbe7b59fb329f9e362128fb27915ed7158806669b911a41e94aa7b55f0f16586fd75bca3e75b5ed77558ba62c794d175bde1e019856269b91169209bbe790940b38494ea12f8fb2789940a7915bbf019856269b910a46e9ab2780859638796c56acc676a6a546b32f8c2235352ff73b95264bf854616e87661619e3e78080b60199a6e446907a5498cde30e8cbe3088d4e3b99e421939d2656991f20409d5651a902a37e55a72ed8a3e293a8fe78d52ff73b95a64bf5a6f54986068d58dd23729e463ec9e3d60fc65a1b686ca790a7ce78052ff1df952659592fe60f98eb1939d2560fccde30e946a0929e3240a9d561b69e424049a462739e294bfccde2ee95ba4bf903e5729db29088d5e597ce1253a56575498cde30e856a1539e3e780869ea2586ce1b19d567909e32404864e78a9d26273824a59455a732f8c2256955fb0a69da501aca4e01a55275498f2e86755a735582ca35355277918dea3ec9e3e4b295233b99e41546c3da769550b2f29d79526ea66145949a75554eb2ef8bba376a641534cef679054cb195801952fce6e3b554b70b29da552ac0b20958101527c2a6769549b117865a26d43cb2ed8bc202283c9283cbb6283546b09282627559da61139e1d309cc26)) (q (ReplayFast.packedGroup 6 0x5e6520b4829c02776932e5e6520b62aa37e43e920a8f48d129699dda9588b462e5979a7269cb231b96329a39a4e2219ba9426d09a09184324118c1a72e56cf4119cb9426d8aa0fb8952222909a6ea532f933a8a263d893a6d59c42679823e474873621d932e6ea509f073a57a42754ab52a96cd73ad36a235563331b80fa58c5ce74da8cf1738d86e6ff9c0e701a596705566f322847e0de83e52c9c0f27c48279035c0d630d8cf22c9966d3c9c05200b83ce0d34f1734d87be1edaa223c9a139195dfce1958f15727c09aa9d5c3712f84b28345bbf61197266e29b966e19b92684c31654950b3a76972541cd0b241c9685544e0d2525d4725239042525460b5449a121858609684da128915ae3008803606f46838b7868281d5abb8b1a022187a2fd6ace2f6806861e8af5a6f184862a8b645831608e1ea665a13544860e889460b8b5860a8be59f367b99f2185862286059f3850860e84f59ef852a18a182a1a12ccc9e627a8b3204b594760d97da07898b964fdad2640976963acc2a88e56db69498e65ff94325b6546734094653d3cd163f58f4e3ff583f42180460098d169c08bf631da621602c04aa125807347a92d5b5d6d67939d321879e215b5d6d678b862a74a56d7184860e74f467319ca26d5b4cbb67b0565700b80520d7403b00e80220d755fb2db89f22b945078a385052fdcd162fd55cf0c883125ed450714199dd571ce6e8e955bf3f5a4723a255a702384f5549c9f22da9ad9548d0860bea66d546c5e2006550b0da8c6a32654eb31695c1534d5b667b98d65fa942e6825053414835d52dcd96742496f25b99f152ad6d227c96d535ecdc635e549f324a359526cb923b5528faa2928d51ac3168eda4f5514c37632654470c8818d4b0c19643a91629708be53a3d28640145f717e8e8e17d840e33c4eef3bba1a146ecc3a8ac4a0f7bda3fe02b4a072468322437a3ba9a74083315808228148db372856a8d540832a9829a31582a20a48bb637f8a0e00b80827389d9a005809201e869e59781527679dd215388d9020cbb637f9d9a18680160204a0f2eda8922834e67186861e77d4aa70a682a23158aa67734d5335fa8192a9cc5628182a232f82922a9829a3549ce27728a4a2b59c5e4119c9d281c2860a69d19132cf463ca406301884c9110c6d21108e122c794bd110ce121b494be46e8de238485ba39886d23998bce11381c624e8d2e08594464b094524078eb298aa57e2ef8a6a0d98fb22148f2a26d83023d28222281940a411991e6d2982a6d09b0a11083ee518c322417540b6d399326c49b5e6c8a87260d52c3513a57e4b052ff12e8feea1552c34119461415cc7a3155023415946105ace1239b8ed2408901e9ec8de24b08462033a8ae05aa72a33c52c329a8c5631ea8fd46ed1ba2cb8e660a48e1247d8dda69e5057411944d033c0ce4154e6716e8e6547dcc8e2a951bb38486d252f4fe704b8ed68518ecd22ddf527c688b67d24fe33f88fe6599a6a5461d0da3019e95433c312433511b220961d21cc8727c050bb15aa14942cc3220c49779421c02696d4f631728182186a9ee65142070819f69377cc7a3778f623ef50770f3a0d141cc31a6234ddf3788dde67750633cb9195406cdf22a34fa30929f013c1c95a250993d3bac7361d795e521cc8728a64dc304283e536fc31a5a64a3b2c58a39309c31284288b683d446b0de847e11a4ba395884892d6c68a1a6a29d2a3c6567f3801911bcdf211b49cb9a38c02642489b7cc855e8bf487315aa1ed212c392084847520ccbc260147c31f09dfe7778a821579ce51f0c55215a9e162a09ce91e6cbbe2f088ce20f87c517ccde217c43af2a083ad19bccde32fa7b5150e75273e451b3ec8ffd13cc4ba2ef8bba39e866d13bc63e00640932ed8c36308a866a3f80922ac433738488865b1432712c865636342ef38a86fa15041a32ef8bba99140ff1178491025cf0279d408b13c801901ec07a778808a2049d7a025808a78a807a7788ce23378bb6194937aa1a9e361ff881616a85ae78988f67919cee78f88324b08bca293885e70d40970209e1e78a9d2618a808a01e9de2025802213c808e13b8f160e59cee15b85562729e3e7809e32213a805025cbb62f080960d49e2a7499d7a106808a01e9de22ed87fe2059e2679192c237f9e35025c0827879e2a749862a02287ca01e9de23388cde30f8c220e7809675e806e10687fe205887278988f679182f20c98f1a42c90ba0bb908641d879a47d889a7559e325469cee0f9826211781a226d800e1bd80fe1559e01025c07a7788812022cbc22ef8cde338808a02588f5022c51a2f0807a7788bb6a719d2678a8bbe2f087c2789808a78c889a75e841a1f49841022cbbe2f087c27899e2a0209e1e01e9de202288221469d2618a884e780833602380a273b9d7a155841a1f4980a13997e90cddd260209e1e01e9de228b884a16a9e3e73b82620188335022c08a1469d25212c5aea9d48332ed8c363088dfe2ab451b) (ReplayFast.packedGroup 6 0x4a5893a2208f720fb8fca2319b6d3f2c3ee4a5893a3354f734d3888a4a5893a54e998a6548a1b0fd88c50c7cc960498e52aa184ca36e430f2229b7d075c18a41188820758756222888e687a87268541d71d590464d3888e639418b06281d6321831e0c3a512946954a4fa920a2868e03241891a5c84a1b96b929624e8a1a0fd8d7a3d18f563a788c655397024cca62a5cca5225cb4d7b9698b4696b8e9e4a5893a3218f824799245286d5525c8832227691d6237841e065975d0c3cc860c3831f12288d10c3da86946a5123218f8296ba5a63a78b460c78d7a0c389062468a1a675430f3e08c8696b8e9e9698b460c3929624e89d935ec73657a4a1b3d79b650c7c31631883729a89aaa56c90d23cba51e491875e1cd95ed0c3d1d6477a3ca94793ee3cb9245075c31e0c390465af81d65ad431f0c3818a411955e1d7a5125d98906946831d231d286437431f557849e868877a1938a1a5e7430f0629046231831e0c398f635e869250c895a6cd4d7b64c998a25096ad0c3c8c60c388c64f4831e853893a50c93fe5c748c7411831e3e0929665a96b6231431f1278f82978a51a1e7830f0c58c6234190464f4929624e99626f696369a890ca237921a4a29c45062cf723048f724118189077cc8e3ef418b5a9a51a5c587364a5893a3e0a5e25d989064a196a65c283225ce8f5e0c7830e94697161cd8fd24a5893a3e0a5e25d989060fda5ae4d5935e341842a5c391d247591de46b9226486a51e0628ebe5ca801a8de979e3ff84ca330878645788ca5e38caa27c8b6e2b7418b48697163a797660fd935a4d48d065ea979e39b9806a058b522af818a3b58fca3f381de3c38ade3808d795cadc425e7570f94697161cd929624e8f829789d565d9570b94697161cd929624e8f8297897662418d064b756b33688ed55a9d0466a1a51a3e0a5e23f4929696b893a5ac9bda5a99b215acc31631883729a89aaa56c90ca3cba3ca3ff8cc239b9c469a79c3a323915e3ef8e463b54f733dc970a5c3972a5ac99666aa8f2e675572b5ca974aa1c972e9698b9a0cd572b1a49d0650ca1566f4570f3218f82a2898f65c396b26609926318831648d83f6241873635a90e696ba5a63cba51e3a78b46491570f2f1972a5c38736451a5a621d8b960b2829e0d5972e5e58322078a0455cac69250c895a6cb570b3dc970a5c7d04666e570b41196b74a5893a50c979d5abd98a64c96a748d8906419c7364a14f7396b8e9e5d18f7241196be9698b9a2e596ae0cd96b685983225a94f735d1a5ae3a78fd23e083ee075a5a62d18b9a2e583363dc971e5c29066455cabe078a60e305a5d9419d78628197313dce37ea1c9729075c4924a5893a96b8f82341904663b976624181d6196873626d88765ce8322076d2868eb41d724190464d4935a0fb8d263f48d062ec971626a8eca1bb97525eaa37e0dd87922af8b5243d830e0c7a5da41988de07581da3f39c423dc9156175a18963bd0464d5935e0fb929624ea5ae63d953a5d497168df8376a1c90f6a44973a23797aa3d7a5aaa678ebe8de80195d1d29624e8bc650c996a451a5a62e68b960b283360d583363218f822f193029698b460c5929624e8d0675b992a648a8a25d1873684089f263b997e23f92869365d6f0c58c6296b8e9e3e098f654e99225d1a6a21cd9aaa43499af3cba51e491596b4a5893a50c8f8241188c664c87364ff996266253ff4fe93fe0c58c624a5893a96b8fd23e098f665c83729a89aaa943a3d23cb99ae4768c8e2768fbe2468e52358995239b8f49231c8c626a998a35d997150fc1e250f596348d89064a1572b43f973264497290cde5ae3d78336357570ba2888765c28a065c0592b0dca50e56c997d648d96a96599615d1d92a96599215c7d71e281974511ac9b292a8cca11a5d5724189d974fd42e4265d330dea05d10ac3f6241842974ae57610752d324780192e8cba24b45d279ed85c5746c22a9bea399742cb529b858ab62a9c1154ae916975952973bc54a891563358c80fa435d0d648452170089fb5303c1963428abe3039215428e74242888de486a63a932497b25e942d72fdeb27ee9fa9574c90e5745cbb2dd95c118dc63606e5cb3a2e8ba9726cb4271cccc23398ffd710c3f6a735c0324882792c1cb068a1427b107a54a09e5bab32a8b016d5c1267e15a7f46ba459693d0466d259e72219a3d66dc50e68f596f11e9179527c1e29605043410949d62ad0466fb579b2d0812d5b3d96e9a3994d41fd07e69f549f4119c8d46ec1921075043410aa49426dc7242696cd10dc436914509b4269cbe40f9c71426d1ba66d909a71c51bb3f4801271c98aa70091ba6ea920b3d799d546ed20a66d8d125279c423f791ba40f9cbd46ec40634d89a297891ba8e5549f246893e5e6949e2769cbe48299b61cda51a6d5549f4119cba48299b67e2949d5e6c93e4119cba48299b647491da467a3d2272949f94c97994cbc126527520b5b3909b40f9cbe4828f424269c024cb8882))))) (q (q (ReplayFast.packedGroup 6 0x2819791307c3ee3418426438a3d27bb4a435b099be66ca596671482b4518fea20a848a558962a58690328fe891a00690ca2379ac2107482b9698bc63048b9a2e5882a738975520ac82a741a8725cf482b5b099be49199b11d2cbc60d5903e3fa90463418bb259d97ba6f28c62246913a674903221baa720068c320d98c52706874a3eb8d5e93d8f2e8f4906e3ef91da224859616e89da39785c28399d8272b9eae20a8a42307533322292f64c188761a4930f58e962a35d95611a4e5a62d18d062f18c122e68b96656930e4cc86925e89756a3797ae64f8abe43d921a2b753335b099be64a99754c3d76a50c998d4c1dc5a5ee9236438a3d28fe92fb21d9c194bde0aa9518cca4bda5be70652f773097ba74192466749cae266886e32385ee314a7814aed61a58aa87256b52b3241891a6df52a36f299d2a1c9c191e9cfde1e9529b6748692716528f10a9235298cb7e31780f638f89f29d0a56e29851bb4b491ba006401f03c801d4a2c406266a39d3fac3223fa4a172698a1544ec3ee318891a44e52470dca50d21bc406266886d488c1967c9a381479d02a24e943d477ce3e29851973179299461c1e22888b5e983513b6069d0e43750072d7949d2d3d2722d34fcb127879d047c11e1714d5f341a4f63cf943917ec5fa00984fd331e38e1ef4c0f32f96e92d5e0b28718bca8754a1b6a98e9292645d381f9f768ad446b63595b66829a0e2d58c0d075c8de8eb418b2f1818a075846a22292961748cc65bd8bc611a8d323f48d124f2875e4a5893a3e090263b28aa62868d5e241891a51b4d5f0fb875e4a5893a35e8f2e3f294f25204a1b4f593da2468a19331c18a07585d222292963f48bc611a8d323318d124f28d5e5bd4ff32a496a13f2c3ee3f24d5f7768fd2a288aa64c1a8724c34cc717492963f48bc611a9dda4be92f65bd8aa73e08c969e0a5a6451902634c9db25998d5e2ef888e0f08a925f845d3222929624e8f823f490262f1846a3258d0654e98f617482461d78aa60fb91469698b4692ea782223878e0f083da0f3877e87d8ff23319b020c8891a8119eae0929db9331c3ee0729dae33192b13fcc2461df8b460fb875e3e08fd24098e9e4a5893a341a37ea1c90f643f8ff2237a51e38e9006491801a3d194d23a4925e12ca46e2f89126aa58ba53fcc75e4a84cc7106a0452a9c5d21d7824663d953a3e0888a3f490264a5893a2f1846a34c9146969a4ba223878e0f683ce1df8aa60c8891a7aba046276824a74a4aa7091a4ba645993a635850a781a06a0f781d22c59949174c88a1748aa677699d60fb98f654e929624e8f823f490263cb8f4633196022468fcb43791864ae4cc78dfa87243f9306579930a48ca62a58381e2a0596092a9cf82325a781174d8f654e8f822228fd240992962f1846a223878e1749dda451959a565959e1df958e0f38322142a0e5206cd965ac45d31cd875663445733b2812e599446b3258f8234c837a331847e11a85d292aa6c62e38cbe3328c561198a72222928e59b430f7e0a421075d046075818a3f288820c3881a2f1857250293d22a98f73223877d2a9c496868891a6db995225e9bad0c3da860c348c71429426839430f944881a4f48d060c39bda6db9b2224183221cae3ae10ac9424a1430f944881a4f48d064a5a5ae24e830e3a7888e1e389da1df91d2475915a46b88de10a83226ab9b3668a850a93ba16110ad6166df9b12685842a3dc872a092a1620f69efd206e51a220953a12585721d7929696b893a0c38eca1c086d6814881aa569971206c9da47491d608f91ae237a37e6549aae662457356a9616a1c96250f9c3f624f88c50c7c76600641d741181d60628fca4a585725bd8f8215c830e4a5838287d8fd29088c9634c8d06223847a1e787320c783222a98f2e3d18f563ec8ff244e94b2687912670283e60f4881a4978e6e3b58e263158082462cce211943e752c847a34f83e66fe922238f8b5e84c513b3d58f463cba1f63258f8234c8fce44e94ce449513b68a850a39b8ed63899e0a3154ff36cd9b223f3c78a8da91964628c0630095e12a9c47a1e78c964a583823f48f822f18fbe358a7826d5aa860f996563e08fd21329586908431f11e879e325888e1cca9223e085724a5838287d8fd29088d326c4948e3dc9a160c78f463d591266ee8fb22a9830a34f83e66e8922238f8b5e8aa4aa711e8e6e3b58e263158bc23389e0675da4be2a984650c7c47a1e7888e5238c9687da4223e08fbe358a7823988e6e0c745734a5893a3f4a4223e08bc63fc98f65028572247891a006949252399526db83ee0dda37e6eb90faa44a4068f18ebe8de84ca22387863dc882d15ccff263d8bc650287364a5893a15c83ee23187364a5893a2189b6d15ccff263d8bc650287364a5893a65499720c88c963e08d0627691d247591da467a3ca44e888e639850a20ba5262f58f2e1f78fbe38e85713f2c88a0624f73a3d9b6d075c18a075904654e8f720c3c906246830d3dcc88a) (ReplayFast.packedGroup 6 0x4b43f314283e72239a510edc4b612e87050dbcea2859427b347a5ed09cc2726f789426c94273253893e6ce41db2dc80f69d0418b30c8c523ef40d724181d9007c3e609c818a007903e09e80d6776a5a60db87360fc8a160ed832221a88821e443b7655961a3c183b50fcc36e2208fde7768d1296992ba0fc83222468ffe3cb87f50fcc83265583b750b9bb10dbd9366c5a8722209b2509ec88a035d1461228a42451848a21da0aa40f8691007c3e609c818a09e882a1cd903e304a5329698b463418fea0358a16131882210a801e5da89424b7401f3418fea1ca8a160ed89da47591da237a3ca8f4923610790de4fb943a93d83a253583f23cc836e00743b70e48a1624e894221f83b510aca166f7842a2d94823285973e4a39b811caca16586872a58e44c728588223078d763579639035e5323fa8bc60d58c123448c8634a8fde13180d66dc962a246883a83e864e70188630659fa920ec01a1de819206e9fa1035c4063e2839290b80d63159d7e21f877d131cfea25384c624689da47591da237a3d2107a3fa55881965e844c7131973d20ad03e94c8c12341971a6c595fe3fa891a20a9b3a0fd8d764339b2621f99fd20acc1257fa5325c684c66c9a42e07192226d644c73f78d123819aa909ec3e6062903e82a8876304a53209e930d111c21677543e7062844613183e640f904620a43e7131844609c818a20e903e1c990461cd88827169bca0f99c1920ed03e20e8446131818a4119bca0c88882706894e246873627691d2475915a237886210796760659cc1218c88e7759a5a071821614286b2733483b09c818a1c9d03e1c94833256894e65d44c72228447062844640f84c5111c44609c818a40f8726411981667447274119b61111c7261118272062903e13190462859c5a6d89aee41992351c9c44609c818a40f84c63fa8bc60d590466f29b621c9891a1cd894e32ca3f91c9db62706873690b917a12782160a68eda7338eaa841444706284461c9903e41192f91c9c18a40f90465ee8d7671644470628fde101a85a111903e135904670644c741197b9111c272062903e1e98f5e4119b6255097ba253a3fa730a3d249191da72b8726323801aa8fa37909cc18a131903e09ca5a63448b46111a53222288322468a166558fde6ec8ffe0658afe3cba1fe6e9483340f8272111888a94ca5a620c888240f875e65687920c899562189b711e4d95a2d18d061e499762d990da438823e95e91129869c0e3018b8e2f49c0627c9bfd1e4cd061e4998e0f9995520ce532344a5a63f78ffe3cb88821fd83226559b725bf9bb11fdcd061fd83ee1e48d6a7018c5e2499bfe2e39c0d1fdcb4634199be065a1fe10799b24398b8e487883a671444709c914640f8246122827a11192d240c8a15111d03e09c827a3fa8246451848a9698b46321875e3418bb211188323578d663e289a60e4a9b621f9fc60ed83f67ae90da43888de46491124758a063cb92aa35a8bfa5cf8c5e5e489da1fd9d1a22e97ae97b97a1281c3f69698c8634a8fbe3808a0646c80ee6924e033918a922efa3790edd76a6e09a2e43380ee0fa83a20ed8475359d03e2d1875e3418c1e2d99b726f78c6223783f635991b2475836603c89da6ff893a7469c0e4cd9c05357cfea2088c1e8fe837243295b2237841e0659c4920ccfea2f18356091801a06481ba7ea444709e8fea0919146122a5a62d18d1234a8d063f7840640c899a00691ba43890e68f490aa4878446071a42e96e836630f8cf22aea93a20ca4f65d5483335797a109ecd121d78f5e09e89064b48ffe3f5883109ec8763d7a5a62d18d121d7827a3ff8fd620c8e0243990aa42b97567018e8e9d050af24f9285380c3f648d8be65e848333a4a0aa20c976909ec8769698b461d7801a0648e025d5831609e8e8f03b88866884e03006a0aa1d78d06357976a0fd893e3a34d5f0c5a3fa74391b909cd04640f875e3578272716888a6f283e62209c190f9c9060f94273222882a40c827274c4d5f0918bc65ee849e0c58d5e7169306241835682c4d5f5ee8316091849e2f192f60d5a8766f24273071822a09c4b676dc9bde0fd90dd09cc75e6bf9bca733891606483222d99f2609c4c1f380973e5d583e65da4a17241891a6e048333a5a0aa3d7a5a62d18c8653794da712a37a67690ae3ef8e4670f44c7062903e41193321318832776a53221ac8824ae483334196766f28322246883220a9c5a6f2837a4ce847a0849c1a1198cca33b8e063f34833641882b22092a1131d03e41193323418bc63fa8356131882a34a8c86451a5a6290848a558963a5868c62359a7460d983723cb962a3e289a621f8fbe572875648396622a48ce220c9d7e11d86ca21a482b3fa8d0671697ba4ac9bca0fd8c624a68d6635a83723cb9c1a285874b332a415131d03e41193322f183563fa874a451882a290848a586903221f801a572a8a61e0892e131a0cd290e5a640f8fea3048b9a2e58a420fb8a0650c89ce3074a075cf97a2)) (ReplayFast.packedGroup 6 0x87c2f69698d12451811200788ba1228ba22e5909a0e2a5a62d1903e0878336a8b9c165ed9c5672a9cca0dd890631b96324129a562219bc50cde5ae0cd82fa3a783f21a4974e5e297a68dfa5d697346930fb96e641290fe6e799126ed421f82a8fde1a4aa2e5ed821e6f146930fb8f820be953a107821e114d78a5e991865c4441f6e79bb64619b0d0e2d146122909a9698b963448ba25ae99c20e283e740f99cd0e2d9aa31ba5ae0cd8e9e5b3a54e973433f251895a6cc42fb24e8946254a14e6f542f7044801e0cf90460bd8452220841e1a4a55a9e280a62788f5a3458c7a3e2a9d6421a7060be838a377887e0fb903e6f297ba696891a1d583e624ea90ea478fde3e4898e23e8e7a54346939568692220a9d5107d3fa1078693956a78a02989e23d68d1631e8bb634ca5ae3f4a73222092ca3a4a62260fa8ee548445341182f66f099ca24683ee40f9cd24a5893a26a9b5e1cd86920f9d1025b9433f00781120bd833e41183e5102c222a4643e7131a55a107a92a0f9aa5226f903e7b49bca7069c5a1e283ce86c43e7131841ea4a8492a9492b226fa1c10cfc3e6410833d0f9d0460bd929624e840a6f099ca704891a0fb8cd61d583e5102d0460d584926f099ca70497b224683eea6c8cd60c48c6e3c088927298e5e83042f741188760bd840a3458bee124841ea4aa54626fa1c2241903e716441f40f99d1102c2f60cfd03e73442f73f4a4963f4a5ae3e09516672953270483ee8df823e47482f6241891e7149af63a587a654e909a98a9b5e4799cc50bdc88a4a5893a276875622196d909cc8e610288f1087c91a41241d728991f5044c01e04482f610781d69e28f5a344a5a63e283928fa8dde2998a0d075ea52956a78a02989ee0c2a5321148f5a9698c8608781d652187920cf903e20ca78a27ba55a0c2a5a62d1827253689062768752547421fa94a55a9e280a627b830a94c84523d6a5a6321821e075c34e94e8fbe3dd81d640f8a1620e976a5d5973e1d7886920eca162d1875e20e88626dc9c06342922203581c624ea38d218c86a24f9bb22768d0a4b091e120eca162d19c4a06589fe2c99c4e2e39c3d075d03e58e956258a961a59a83728dc8d0a07591a1087d03e0874833956a78a0298f5a521a5a6321a53a3ef8f868f5a4950cfe55a9698c861c7874620c801a01284ba6a5421f94c8452a948792956a78a0298f5a521a5a6321875e08789069258dee5368fda94e99e9087e55a9e280a627b830a94c84523d694869698b46321821e94e8fbe92589da3f68dee47599da6b2951d087e55a0cfa78a029a5321148f5a521a5a6321893a20e893e52e821d20ee55a0cfaa529e280a694c84523d694869698c86536821f94e8fbe314a49633b821d1e4d03e1e44833956a78a0298f5a94e8fbe3e18f7e221a37aa294793956830a58e962a241893e1e489da47588de7ae8d0a59a47931d58886572441f94c8f421079a8621d879224947f740f9bc5107c7921fd8f429698b4694c8c8620e8f824fa929696ba78224e8e9e48283f220c875e107934a5d8974e5c4878a2768d7a4748f4646791ae489912620ba45a23097a61a29ba9107c3f20c489da47588de107819642648330fc8f426de8eea0fd88311e4e5a694ca51282a903e0d58f423449bc61e4875e24695ce83e909a19388611fdc7f69468f4294c883a21d892721f903e0fc97b67159bc669583f643388bb342909920ecf4240f9c16715875e24f88391fde0aa946a5a640ca532344903e1e4cf4200681921d18b465ed9bc60c48b2646e9caa439a932487909a7328d0aa5947536b291d5114e51a3438bb634d8f828f88fd24a59026114845a39f8b2233c42f740f811200787f6411879213182f62fb8a16956830a7169676a578882706875221ac93e27680d64748ca269f42f741184c634d82f671647931e48f42411929624e9c521d7883b0fd890620cc9da47588de20acbe642648237de85711fdc01ea9487f51d4c7522239a591fde5121e4d046734417b0908179044d03e044469322097b10fcc9061a44113304801e0fc904654b8d36734953e730a55a342830aa949c5a2419eba43688de46791d60bd837a223847a2fba95e0ce88826968402044810a7069ed224e878a276882e1559ec50bddcc2342a55a0c29eba23791d6438a3d2436919e241a78a0298f5a3458c7a2ed97ba1fd9bca9c087920bd9c1a3e28fbe3778a6a28447f721d9c1a9a8893e94989da0e885562219a5905ecfde101a85a34d8d161018bb63f78cf2956a78a0298c7a0cfa622915a71e676926a016817a200a4411e4c93e272450f2da850d1cacc521658fbd0fcc01e131909a342929626ba51262a893a946872a41192b26f09c526d7878a1cd80d60fc89d91cad0463d78d0a62a929624e9c526d783f624187362769dba47491d6067919e237801a7ae830a22193ce694850a20ba27a1e1864a20746932469b79131cfd249943f3474831246797b20fc882d10acb36)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,8142874722520726),(2,26757124263),(4,34291150495),(5,46487183),(6,88108),(7,22315549),(14,28501420679),(24,969752721797568010761),(26,3699591022661129),(30,55399466),(31,8049860569109),(32,2272956330990003364495),(34,24336730668),(36,31193931973),(37,31193856049),(43,32808217236),(50,4439367835569164935),(51,6732192562617994),(53,849723348786400475668),(54,2273100658525699920039),(63,15418840658063),(65,55675529),(66,3500503712831706249),(67,8177644760814215),(68,41714205),(71,4186424630343977093),(75,105667),(80,13766483845257),(81,4439367835581750919),(82,17486885510315),(89,4602202692573283469),(90,578968793720317680354402447),(94,28637489823),(97,1071499418283345197590),(98,64082071),(99,3418735590516753),(104,16868410238626),(107,501494122758100917425156),(109,13689750181400079),(110,45162637),(112,65653468),(117,14321487022216),(118,4902630614204955153),(119,33081643209),(121,941559976954068737546),(126,3501489495608205956),(127,469891193818824646767743108),(129,469829719989945189635007108),(131,14321487258247),(135,14592996573725),(136,3735817411837107844),(140,29968112265),(142,14179607584911),(143,211743),(144,28639590047),(156,4512127327263090858),(158,7444245411029359130),(185,204605),(186,14315832778760),(187,16449638321798),(189,58753565),(190,4601143225036865055),(191,1718777945089346180228),(193,23932512403),(195,8988401048061090),(199,23802499628),(201,23666968204),(202,203411527983025379720301572),(203,923853091921182337554),(207,3825608745699016223),(208,1750639124755791386),(209,8177644760539791),(210,3843905110712587398),(213,28501422229),(214,47270537),(216,19246962976785),(219,4474267034227220),(224,13150430245527),(225,8177094602594952),(227,3501489495608204420),(229,45121580),(232,37587527688),(235,28509047433),(237,13080368858766),(242,28362222217),(247,8670639495398041),(248,31329689737),(249,8951420268085790),(252,3825609158015875613),(256,11016496292491),(258,2198898610675049374340),(263,161935532333469162389922613575194),(266,14320815146638),(267,32125832847),(269,34274623647),(270,19662099985430),(271,28604360310289),(272,8425102249369134),(273,14250072158865),(275,25682068111),(276,161935532333469162177304547046424),(281,11016497343630),(282,1903263153175319826461),(283,15760426880136),(284,16033151737894),(285,13078081645710),(291,7894171539812496),(296,20075359784997),(297,7335878853892539431),(299,8107689534115479),(305,130773),(306,33619044018),(307,16447085301389),(308,923492275016110721564),(309,25146780319),(310,55413413),(311,10280715588487684),(315,44911148),(316,31333131947),(317,12392635386500),(318,15692245061797),(319,15691170269828),(320,15692244011652),(321,7755433902168229),(323,1750638918863966745),(324,61461164),(325,10351220965264902),(326,65655516),(327,15487026937497),(332,13147877744262),(333,15829952975015),(334,15828877659782),(335,15829951401606),(336,7435744852604936),(348,8988677133917858),(352,16036109568655),(358,31320526473),(360,15691842407049),(367,16042291978889),(371,31325250215),(372,4293630996130062383),(373,10492233332577802),(374,595841864647956746922434186),(375,10492234943714826),(379,15693591174810),(380,31328412357),(381,2310066204542032763051),(382,4223403268374352037),(383,16105367230090),(384,16105367754378),(386,7330466882428973),(396,2356399801350524337314),(397,23801438349),(405,6204154390321192),(408,28641159828),(411,55405221),(412,3068292482136298511),(414,1749582213826227220),(415,4294123993434185224),(416,4293417954743442986),(423,31319215759),(427,5443132182320927758),(428,5443132182185135118),(447,32122162831),(457,17484857508398),(458,16796587740823),(460,8986882762952871),(466,125083),(472,978832084474884268047),(483,32128192679),(485,14592727393421),(486,28370101931),(487,34273575071),(488,17212682104501),(491,32812922551),(493,12806297577106),(494,32529540777),(495,16654588274322),(496,1949759336627537485865),(497,16655125669522),(509,8951423220875828),(513,64317079),(518,32677665966),(520,4602273061310914210),(522,5123554044072440849),(523,21311373730854),(525,384448640364048011400739828758),(530,6697629890983057),(535,23101470237),(537,34291142295),(539,7894173419909270),(540,4185192348230111782),(542,34154072750),(550,4185542257601958439),(557,3429010235613804040),(558,28478580765),(561,230697747957693179908876685844),(564,34284613792),(565,4006951489216804523),(566,10281058110280196),(567,213789),(569,25550480554),(570,5660817893912503325),(587,24204365989),(589,302795018896666596217860),(603,4582213494395928104),(606,2712982538435089),(610,14592735259268),(628,25543344689),(637,9330740770671108),(638,2960444330364965),(640,8601096731071148),(642,30657319109),(644,30654171780),(646,8988400770701986),(651,24203315844),(653,34142454300),(654,8424898512916102),(661,4088545417140809),(662,5911824375046506504),(663,11547631627283976),(664,1533938092931824145),(673,32132126375),(675,23666968716),(676,4439755275993715350),(681,4602483200906577049),(682,15970888681608),(685,54105738),(689,27835835019),(690,2995972839059976),(691,31461054090),(692,3848347209169083053069),(694,22280833894933),(696,7659361836674353164),(697,22825623914508),(699,23667754636),(702,3176526907431739439),(704,11759150178276366),(705,8737992228369),(710,17209454072986),(716,62496963),(717,14321487285390),(718,16383207117966),(719,16383207117454),(720,16383071587470),(723,28600344550989),(725,8598477320792636),(726,8385296055686671),(736,15420027600913),(744,15491462937752),(755,51207214),(757,11970670340647444),(758,11970670339852308),(760,16867739141282),(761,9997661133616145),(762,29046965912),(763,55929497),(764,28639849108),(765,32805062804),(770,58820189),(771,8670571583607446),(772,59063953),(774,30240485520),(777,842151875548788106213913),(793,7472843820673088),(799,32805064857),(806,1750498386051349014),(807,25009673866),(809,1206513731101948720733727),(813,1126911603785847813132),(817,4366182001142480526),(821,1173121464749014554),(826,3736063566748918414),(829,6872574745387529),(847,13833995626641),(848,24202299093072),(851,30256771280),(852,118444),(853,30256771232),(854,3176314563976243212),(856,34291176167),(860,4123796354124297),(862,8988812651034672),(867,88227),(879,4040579899173648405),(880,523173590245163783388996234),(893,32939018893),(894,17486880005263),(895,55675557),(901,8213862748890262),(912,21043878585877),(915,4367733621030212258),(917,8530729726726818),(918,19661701529102),(921,14521833117197),(929,32123213455),(930,17273598334602),(939,3284965267565465116),(941,2995972839059985),(950,34154060974),(951,16448965138058),(952,8385585190298159),(955,16386420195388),(964,8988401584932002),(965,3970287446398942866),(969,24202003093),(970,17212950832818),(973,16042292241063),(974,28389479834662),(975,174873),(976,28491950096),(978,4223477350927264418),(979,124629),(980,63794869),(984,3158299949107268109),(985,8636282440346274),(986,32126883471),(988,23802229392),(1000,2995179355451432461),(1003,4087720776577558),(1010,8987432649044112),(1011,548644595755258077800980),(1016,4602518591441034914),(1017,4313690222970371234),(1019,16449637537418),(1020,1163855207281272557227670),(1025,22962927590943),(1029,13449173917031486),(1030,30782084236),(1032,30110467630),(1034,34291182782),(1035,4602483407068946082),(1036,25144679071),(1037,8530729331951266),(1040,34146927188),(1042,1659510224232135193),(1043,4475982331013661),(1044,7928874739770500),(1045,8670639901215894),(1046,204595),(1047,5173551107811849236),(1048,2261386575766258738196),(1050,12806283623967),(1051,221977),(1052,14588946967061),(1053,8597240910524981),(1054,207625),(1055,34274629791),(1056,5279768801946375172),(1057,24199113355),(1058,16448428265639),(1059,199439),(1062,55617612),(1063,1443935713211720200),(1064,435196974986486385743880),(1065,6677218499084),(1066,217873),(1068,3825396124950215189),(1069,124588),(1070,5781246247457289),(1071,28506688165),(1077,22620525571080),(1079,9998210895723034),(1082,219933),(1083,5138261802572352534),(1084,16042560671909),(1089,221983),(1091,3500503850672786564),(1092,215893),(1094,10533424098320),(1095,11565176787588),(1096,3283766948358286364),(1097,8988675652027554),(1098,960764735757178124825),(1099,2996179539890708),(1103,217897),(1104,221993),(1105,115360),(1106,3176385745946169873),(1109,1206513730503195508882970),(1110,211759),(1111,14252096437905),(1112,219981),(1113,171823),(1114,66972862),(1115,17486879227569),(1116,14173286989852),(1117,1071499419523515951116),(1118,25146769567),(1119,211839),(1120,23399061130),(1122,14521326185614),(1123,14592727393417),(1125,1533938090377750545),(1126,222005),(1127,211767),(1129,24202295917081),(1131,211771),(1133,4474264344095261),(1135,16035842445477),(1136,16448427742887),(1137,15691170269833),(1138,23795670665),(1139,208745),(1143,5911824443227787784),(1145,2356472129820057943578),(1146,7927568107846684),(1148,9293627406424585),(1149,14320680929416),(1150,14521590422153),(1151,4087236653235737),(1152,19664387989023),(1154,66962101),(1157,37821063),(1158,213837),(1161,211791),(1163,3091922545385173437460),(1164,217935),(1168,31324459652),(1171,45700749),(1173,7444104811786046486),(1174,16861284100275),(1175,8174891275718697),(1176,25684435627),(1177,128213),(1183,10915890115400217),(1184,12673602937704487),(1186,17205013863071),(1188,13658765631983656),(1189,130750),(1191,1792762621681473227908),(1193,1659404186856728584),(1197,2093335253306593809),(1199,1182384384219665763208324),(1201,4511425704497862283),(1202,62769324),(1203,1984826306456751172),(1205,60137673),(1206,4115038294071675529),(1208,2092913033848825864),(1209,13767691804809),(1210,13449173914909751),(1215,310080955790626680631388362378),(1216,16934037983429),(1223,5851778945556),(1226,3418182885061137),(1227,15970754441873),(1231,3418735600738828),(1235,17546996429457),(1240,8174892080762984),(1242,54105771),(1245,4439367833563511960),(1246,44124813),(1247,31319214733),(1253,64309897),(1259,4602342260217837208),(1261,3824198903642761244),(1265,32136337039),(1266,8811378325157022),(1267,17547939893415),(1271,34142510222),(1273,31322889383),(1274,34284603039),(1275,23380213643801),(1280,13491065852421),(1286,17548074113195),(1287,8670639495393941),(1288,9857678891561489),(1290,4421705279584416405),(1291,2713463574772241),(1292,5849485163033),(1293,2273154701721233337481),(1294,11969020128410137),(1296,11566789501065),(1297,3418735596812817),(1298,15210396015632),(1300,1750498386057641501),(1301,1071444952875351685654),(1302,27959573648),(1303,15420044124744),(1304,5173551107818142234),(1305,23380213668425),(1306,1533935066317859857),(1313,30254925464),(1317,17484859131444),(1318,4313690220418915473),(1322,3826100923719241752),(1325,34155126446),(1327,32138435758),(1330,12117487982636),(1338,1750392831999753757),(1346,3418389980396057),(1347,8530729333014690),(1348,2347139904290214200980),(1350,25144677932),(1353,6677217972756),(1354,2784863111100953),(1357,4439438616642011806),(1358,66942639),(1366,16035843758245),(1377,8531073333051554),(1380,2994939356789273),(1385,12392635386505),(1391,8844083423172779),(1392,1750498385116020253),(1393,34154074798),(1396,2291069634507192857),(1397,16041757712521),(1398,4185190698962670092),(1399,19323213068825),(1405,1050361396995831907029638),(1406,22826295005708),(1412,19251265810964),(1416,2310066204542041142413),(1420,1588087257248838166),(1426,3176173276195987983),(1429,28501427861),(1430,27701354577),(1431,32139224738),(1436,23129563185),(1457,31333126312),(1460,17209721459866),(1461,15348110268461),(1463,9905821999657),(1464,849867391540517940244),(1466,8670227180917398),(1467,10104240880494604),(1468,4223547861681407138),(1470,7261129466519695),(1510,16382399448718),(1528,32139219112),(1537,14680278366460442),(1538,45172365),(1539,32132127916),(1540,24202295128593),(1542,9857682921242137),(1543,14591654439565),(1587,65661153),(1590,15970888682632),(1592,3716887931460264463),(1594,64082119),(1596,2346093590056094216849),(1597,66942647),(1598,11759150178277958),(1599,16447756640399),(1600,19670830431773),(1601,12874072011409),(1602,5588619562386745881),(1603,65648853),(1617,4042485225194797071),(1622,8949636802314815),(1627,12875145753233),(1643,7664789581203021872),(1645,513378801413098102885215769),(1653,66971873),(1654,17005177570466),(1655,16797136956100),(1656,59091664),(1657,14592844529704),(1658,4403762352959358114),(1659,6204153852360749),(1660,12117487992877),(1664,6556685278930984),(1668,3418735602055705),(1683,14591908423726),(1687,2309849960150467700378),(1688,59091609),(1689,24202297252425),(1690,30654171789),(1691,8174470607165965),(1692,1921998196476869644842),(1693,4185333223974271023),(1694,16042568028337),(1696,2996169743511343652),(1697,66940575),(1698,8178195590357128),(1699,8671327487609476),(1700,2887238926039522824),(1702,32931139736),(1703,1533938089839831048),(1704,8174478147244077),(1705,66972910),(1706,7982882241049),(1708,3537026258465480749),(1709,16448427479207),(1710,4185544604816269357),(1711,28096676493),(1713,3418389583510041),(1715,19662107340319),(1716,38401764895),(1717,7984500744212),(1718,6677218756628),(1719,174925),(1720,45161095),(1721,60140233),(1722,8951010109742656),(1724,23130361487),(1726,16042700419222),(1729,12806297307797),(1749,8213794818171529),(1775,4042698121101213748),(1792,378279023623945672988680),(1805,32791930933),(1820,125131),(1829,27701330513),(1830,16799550508174),(1831,16035841395341),(1836,8389301824462990),(1838,1750498178957590045),(1839,1847417813135128533000),(1849,4511425704498910874),(1850,4006951489753675435),(1851,3752770632618889767),(1855,7858231651104809),(1856,17205419664531),(1858,22967089928718),(1859,146201),(1864,15348108695597),(1865,2310030102691645312136),(1871,3822012238189574673),(1882,16933231366806),(1896,1588262008191202329),(1898,1173121465285885465),(1900,17556400856738),(1901,17281662946454),(1903,59093200),(1904,8670640976530582),(1905,29583829657),(1909,12871922950798),(1910,59060881),(1913,15348110280749),(1915,15969948371080),(1923,7858231926880297),(1941,17279518606498),(1953,1389292250501490705),(1958,7367300252774537),(1959,3176173414194881038),(1961,5921439235773062),(1962,4295601049061874729),(1972,12806297577109),(1981,32808217284),(1986,62771884),(1991,31328407749),(1995,9998206727893516),(1997,63553731),(2003,16797136956052),(2014,34289608370),(2015,114883),(2018,4472477100292633),(2033,29042241183),(2035,12117487982637),(2045,12254120585269),(2049,7330053753970733),(2064,100000),(2089,2092666194026312209),(2090,59078325),(2094,1173118641306393655828),(2095,595945996951233097886680216),(2100,16791486146613),(2101,6203878411358757),(2115,1755652461492973095444),(2116,4582389966818061454),(2122,8597238736513573),(2134,4402420664750877220),(2137,3876132708717076),(2139,52529813),(2140,109256),(2143,31320001161),(2145,2273154701721228365991),(2147,66968787),(2150,595841864647958121852769412),(2157,37820973),(2158,5992346437310989),(2159,43330093),(2166,32929831077),(2173,34276717206),(2188,11704364718605),(2196,52529801),(2208,1750392832935080982),(2211,26488166565),(2232,2051487104606995819654),(2235,14592728181383),(2241,4402421487757457456),(2250,3537095112298625074),(2251,16447755603590),(2263,64075963),(2264,8811378329066123),(2265,4439684908055106198),(2270,16661034392226),(2273,7894104281219645),(2274,14320680391304),(2275,25543124622),(2276,64078523),(2280,13081845258906),(2282,16383070510219),(2283,9998691797842452),(2284,31325260429),(2287,3418735993172502),(2288,7118946850904203),(2290,213845),(2291,181077),(2292,215833),(2294,2347050046295766572186),(2295,2208536560722821863054),(2296,59095200),(2297,66952879),(2299,181017),(2300,217929),(2301,25010198159),(2302,19252876425753),(2303,30654171797),(2304,23801450149),(2305,215863),(2306,10106032023692310),(2307,203557),(2308,26486067365),(2310,16861283575442),(2311,203589),(2312,66974958),(2313,12599194104974),(2314,201515),(2315,25146769038),(2316,15828877659791),(2317,59857067),(2318,8213794832878257),(2319,52529829),(2320,25145463962),(2322,8178677569393288),(2325,16178931147930),(2327,32130567823),(2328,24204364420),(2329,203559),(2330,59093152),(2334,24204364437),(2335,24202299088921),(2338,16455287541928),(2340,30657317508),(2341,65645237),(2342,8989020060222626),(2343,6838640511356036),(2344,64326293),(2345,47270541),(2346,30256742041),(2348,213819),(2349,16791486152757),(2353,30256742553),(2354,9997656972077073),(2355,66944183),(2356,7982875949593),(2358,9998691797842457),(2359,19662106279450),(2362,10915271640109599),(2364,22969371630153),(2365,19252869607958),(2369,9893142582298644),(2370,66974910),(2371,2995972832768534),(2372,66942623),(2374,66936479),(2375,217969),(2376,1984368699292531217),(2380,59063961),(2382,31327619716),(2383,7982875423254),(2384,65648821),(2389,19253272785428),(2390,109204),(2392,30256763537),(2393,59089097),(2394,66968766),(2401,12004203831792708),(2402,3536461789303968276),(2404,6836922120737924),(2405,2996110820129305),(2406,8600822928737442),(2407,27835847313),(2408,14321487286926),(2409,115408),(2411,130798),(2417,8989226084438184),(2421,171807),(2422,1206513730503195102030862),(2424,34290103967),(2429,22831396067852),(2430,8706511870202504),(2438,19662099986966),(2440,52529796),(2442,4602202692574348450),(2445,11760318409382470),(2452,3753896878814827068),(2453,47270111824),(2456,159513),(2457,9894925791159318),(2458,9857682921239062),(2460,16041757725328),(2462,7047339142091398),(2464,23450401652253),(2467,9857678894709273),(2468,19734309122580),(2469,3665026206672904),(2470,10488935200347663),(2471,23376050819604),(2472,19253279076884),(2474,23380216818196),(2475,11970669802986004),(2477,30657317525),(2479,14592728181387),(2480,19662099986969),(2482,8178263236629137),(2485,6415946446025239),(2486,25550480538),(2487,17548612034221),(2489,19364385929),(2490,16454074572943),(2491,29847547545),(2492,15143297181875),(2495,29712021162),(2496,4403268670215762066),(2497,4403268670215775896),(2501,15966585308808),(2502,37558921),(2503,30793642197),(2504,1750498317336067606),(2505,3416945937627673),(2506,30659676804),(2507,16448965138603),(2509,3753198628265556013),(2510,61458477),(2511,62769197),(2513,4087445900257821),(2514,30117241423),(2515,23129574020),(2517,6203733590430247),(2518,7297072978272909),(2519,3418735999990297),(2520,3418735597337113),(2522,55932597),(2523,8174891000975405),(2524,8174891812573229),(2525,12803062398519),(2526,87717),(2527,61180553),(2528,64604888),(2529,27295046827),(2530,109252),(2531,16039736072329),(2532,16860746704530),(2534,14934711012484),(2535,55323175504),(2537,10351427123695119),(2538,62766766),(2539,10351839440555526),(2540,62771935),(2542,18960943121),(2543,15421268368009),(2544,29985413769),(2546,4582212389222514231),(2548,59859627),(2549,8952246238990364),(2550,114357),(2551,4367733418490417319),(2553,16035036089990),(2554,15828877659785),(2555,4367733624648847527),(2556,3717098077903404559),(2557,4582205921134403103),(2558,12530342776463),(2560,8385998717784711),(2561,16036109831814),(2562,30107057301),(2563,4204719950711295108),(2564,16448426692230),(2565,22962928639502),(2567,16042292238504),(2568,665327331016819347974),(2570,19662107328025),(2572,16036111405223),(2575,14179607584389),(2579,14594720696896),(2580,5922471102452356),(2583,7855743767434789),(2584,55860046416),(2585,55675524),(2586,55675533),(2590,12599194369678),(2592,8949346196026908),(2593,14252096430734),(2594,34290097823),(2595,7516303142908367898),(2598,3500891359399975558),(2599,16934844335766),(2600,66940591),(2603,11978433175173),(2604,8951011707747871),(2607,7048441742037636),(2608,55675541),(2609,2199384611858842474150),(2612,25010198699),(2613,1206513730503195504684046),(2614,34288008375),(2616,5921439236297348),(2617,23380216818244),(2618,4006810749039628455),(2620,64316075),(2622,30645766805),(2623,55677125),(2624,6132957785691273),(2627,8952248663047711),(2628,1425850945823847446),(2630,16383071298190),(2632,7893279110627889),(2634,4583551040603061791),(2636,30256766665),(2637,5174431337616544794),(2639,15489718126728),(2644,1206513730503194569358874),(2645,3898583416878469252),(2648,4169151857939541654),(2653,34291150511),(2654,9997661137811994),(2656,5372203513187933706),(2657,6591526751773324),(2659,4581787969412429343),(2662,15829951401615),(2664,49903267),(2665,4583128694715855381),(2668,3100492473055769),(2669,16930540701334),(2670,3429327243553874574),(2671,8949346196012572),(2672,14940098106510),(2674,26869015104),(2676,4511425704489982596),(2681,3356804609754815517),(2682,3717522766153415197),(2684,19662106279453),(2685,4439684908055109270),(2686,4041776165008202269),(2687,3027142627265470812689),(2688,300133739003431613170694309006),(2692,31454483109),(2693,3419213677212177),(2694,3717099727169273359),(2695,17478931742772),(2696,28367743155),(2697,3248796092524992644),(2698,2347246688996941182095),(2699,4583128826527383071),(2700,34129101328),(2702,16937801068745),(2704,21917630518),(2705,17479200178230),(2708,109243),(2711,34290130107),(2712,17273598859435),(2714,31591069338),(2717,16035841395332),(2719,1995876162727504056454),(2720,55624285),(2721,1995605454032688198280),(2723,11976529173545),(2724,56992400),(2725,8178677567555720),(2726,13150431831698),(2727,30256738961),(2728,19662106279438),(2731,5389052698605392902),(2732,11565311006345)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33063,get4 s33063 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33063 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x218c8627b2425b815825a872486342ea1cd095c25621848d733c88d605d8edd4cdc24e8155333223849d424d0928be4cef33ba1a1442c1b6442530f57c801e55b53077ef824a81552fb4bea02e092a0894bec2660969f952bee08a1a2a2d5197c65e2be489b377a1c9032cfaa3ee911e50d80c9156c89a15685567d750af3a390ae88652f77b29fbe099a1c94b7c45a12452d33e0a4221b5902935ec0aa35e8dfe90f8c766a352c76d4903a6d352c30b2921d4aed7f241197fd4acc8724aac2be46c52a36d0850a6f9529b420928f96b86d64a55083420801e690903a6915287125921d49ac87237791b1491db4e007983548dce2a6ad853a00d98f63b74de7379a4893e4ea923e49a893a0ce123b68ed221e8e82968a489488cbae3919a89474d1d27d6521f85a9eca153a149176d02e176520f2e1945d478c3c63e996e9476e29e893854e7d847af1eb8891475e066153a06d474e246153a295470df5a7a482527a85103440a29546ed1ba8cf8a527d551bb2918a4a7d751b3852a16a154a1cd468e34e8b6869a823519380d9ff21a39ff9461cb5a1a8c68611386a1415cc96224487321c9056154855e7b8513b7c69f621a69ea1415e24a7d7854e8a648c32ed90551a8c8c285a468744e86a28a786868b7513b8b3a3361a3a2911a8c6a21a5a26d2d6cb5a8a7a26e1a6a06d2d6d13a2d691731a3a09144ee2de1a9a075440e3461a9a08943cc6ee03550e7422a279433c49286850af1539f31218c8628045093096a07d420e7d65fc5067624903a625504b00d802604f46034da9cea180503317aa5910bac2620ba4567159854a156a249159e1ee159a29940bcd36866467350691c1199c672093866519ce0321569ff1199e08e156a06d197c66681d865e81b46671998671098c26e098a02d393ce4e7d6825e7a84cef33ba055409c08ea144feb5f08aa655b4fe33ef8f8a2244f9f26aa8d93e4e4a23ef42eb7a4826a0ba42570959e920939ea1095c2560989f95032c13a0508c960324f7715b85568a64f3311784993c1de7e79a8bca7624cef0959ec91a0ce1e3ee8ced19ac68219a86668244eeb8b6866a8d34a7303180860ab8a713aaceaa7b8856e8924eab15985627d74e8f6a085621529f0139fca3e2844e4f09b82568224e0702182aa44745f7a348fde17d4e030b186da1df45b32a685b1378c6fa3f94ddf0f6849d019c0664208751370c2ba19381b935eca7e90f485b2168c552a5ca9a3594a73447813a29c8a968b84d7702182aea0345a337c864a1684d6b06d910a12845b338485b243c4d670b18bad357cdee69a40b302ca69a055aaad347d56a59f80f25fd4cef3ea80d92c2cb0a3154cd76fc9b4e1429a4132ce922690872e6d34ca371d9c8a27c9c65307e92a72489826fc4bfb021a8e12f1d17262549572f1a88261f895661845d739a9096424a46690aa7ae17585462f4c6061e04bc761c989625a98652dcc1d262249432dc8942257987d2dcd8262529839285ca163a88ea660b4b6b9d29ca22db9cb52d9dc762c9cb7e5934b23555976e03d96c9072cb229fc81ca07896452c8d5a266681d26474aff2a99582078956d2a9c1ca073982d29ac31a318a6ad290c5721b58aed285d83a3aa98bd283ce7a9e186034b1860127fc9fe61c89766254a0728798f927fc962251987d276d6de68d49cb2729c7a2519c49272c96225d9c21269c3faa4d498f7e69fc22f29fc9254c19e71d491f181891d253db8a27c9b8524fc01e064819e5904927893a036186a2dd247dfce9c7a435076c75a076491b3a89d09241c90656e80fa58f490703c80ee68c48fb3a98ea26d148e38f4a68d236c19668d48c3874868e86248bb159a14921ac74a8e844eb13a8019218df32092a07d212d032006483b34188b920cce928de8e4eaa5472b30c87291fdc8e256f47a70a8a6e91e4cde290e44af30f84ad1d4c06623644cb3df84c91cdc9a62124693192a1d918ccd0650e45330348531114c09e94e441f33393c50edc3b6a8043d70f594290fccc6276843e73e086310e2cdda561433f34c93ad079c15607943377a7964a0959a910becd2e3e7a9f50bdc37a11e8402370421f27989ea5e640d73f8902d007c2f60079a6203541132548cd5035c2f60078d0e044a55a9e28ba285b401f0bd8112007821e451a5a63e288762208d1222e848a2e88b9642680d60be833624697366f19bb66e7836a258a4f2975a6190cdd03e0fb97b66f19caa0da83125b842fb0fba8a263d8fd2114833e0fc904a10740d75ae994e0c483e6a2898f6933992e661893a1cd80d5087c2f6044801e08783367768f420be86920e2888a0fc438b776838a3d0469382a838a24687f50e2ea2e1d783ee40f8cd670542fb7768f421d783ee3448d2a4a58fd222282fa0e289b64f283f22a98cd652b438b0be953a0e2891a74f9b0d0e2c75e0fb9d3e3359b1d0cdc3e67768f421d793f24fd8c863e0a5ae3f4888a2a9a7823a7994e64b891a35e8f4698a99c29489099) (ReplayFast.packedGroup 6 0x2ab8b9e37445673768f1109ace7a17d417709a817619d425f804825e80b417718d807e005821e18e826a39e84ba42da77a4ac90821db888621f83c6460a8d201181763f787be23b856684482ca37445673148565374d1d2440463701f801618e87822fa85b618d8fa24704beba8c964e40f967518dc63601f4b1300da6791c9d336868456730c8c4e3a38fbd0d1cb124da426b01fa77a15985c215983461c98f322a68b9e0a596c63868fb2726424f09a824e8224727159872601f863a5758f311c9c72601f495377d9e4a1899d391c9cdda90d45670d180c2376807e39e84ba4208e4a159870b36b950d159c07e376834603090823978e4a221888e39e84ba36e8f4e0d585661b4d0661a1d0726ef45678498ef683e43e339e84ba42d950d0d1c07e39e863a14442674759ea1098c346099a2fa0989f59099c26609a9f310d1e0120989e9109bcf7e5434213023933907fcb563d0407f0f8807e25481fe1c986d216a820b0238df212c84fe28ba79a3a4888a6a3a8e204f834667641ff01f8952464a5ae0f88df212c8726156908221f8886223856609b8e9213986861c2a55a37f80fe0b88ee20f1820a084821a26f812e2e78fde927aa2a07f8c8e1ec88311c2c3563d68c7a2fa99e91a1c70a1a183c509bc726006826e3dd83c5159c07e25483e237c84b23cc85663a49a8a2788dfe6768f92956456701f83e296b89521569082221a28e6a2a38a461455b156856689e495301f85ae254a5ae01f83e21c98df2a3e8fb29568dfe3cc829e2d59042734903e72249530f8872601f8952023a17e222a8e1254c9523a4807e0f88df2a3e8fb23eaa55a37f8eee3658bbe3f58e621328ffe1ff8cba3cc8a9221188920f08dd13bbc4b23bb950e48891d9254c07e16b8951461ceee2eb91d9254c01a0f8872601f937a24b826e0f1888a2548f7708490ce124a1ba7ef4953127967286843e33dd918601f83e2464864a96b85a24208952576519392988864de43e301f864a96b8f764df83e20b28ef33bc89532549067007903e41198c93bce0363bca02d0f8c07e1928f7616987765568df23d784fe028937e904a78a0f89fbe2d593ae7224953006935e419903a2544f7701f859e01f864a1e0467719da3023b9a2fd19dcef63c0a34d159c55a3dd9f010bac2ea7cca012099a2f909bc566464861219d407f01f85464728a8e09b87260a2828209f85c63ec8e5e221888e2a38d5e4a1a78a18189fb0d5a1ca871a14a7b28b5629289f919de26e19da2dd3b8cee2159528767b80193ccceee476426f472807e1c9826e0f18686159888e3cc8ee13bbcef23c2a30109bd1ca1c28a8e1c9807e22686062238f3209b85c23bb51db8be8ef68d1426f2238f3215185c63978bae3579eca85aa14a871a1ca8688a4a02d826ea0851cb01f91ca461c76e46151cb472918746183c5474cefe3bca34d472c07e4cc91c9399c07a3999d39472c07e1d9801a4728b593e8dcb23e88cc247451cb37091c9474cce607051cb42b933201f50af87490133bca1c93e8ce9a39d9cb13a3ce362f84e073c2a1a1374e1d23bda1a135dcee62dfe24a80c861a8b64b6788fa2ce186a0252d6e2327ef4a1b0a9a0d6852489b06e8a8d01fc07e96b908101fc07e2a3872603086d209f86a11c9c65e1c383c51b4c0bea00865e0f146a30aa80c20218d760e685d73c280cb0aa80c27839e4a032456789ea2b61a3a3010e6e2fa73ba2950aac56689ea7568bf40c342b8e8e89e407f030807e1a883c501fc07e4a680c20aa86d295a929a1e0839a1758baa08a926a1c6ca964a145d722691d10e6cb462cc839a411903e2df9cc116fcbe2966407f4a680c20aa929a01f92690aac29a0a4921d01fc6d295a929a0aa807e2a58baa08a928501fe332474a3468919012472a77e3ec9c7a847a55a8cea34a1fc9c8e27c807d0aacb462cc82aa2e28b65030cb5a03083c796b81af1c992c5030cb5a1c6929a030a06e81da09281991d639a85527a8a08e3ea8dda16f9d5e7588fba3ec8c568258e060f188523749f96224861a05480721f281ad0e6ce960e640c303083e3007904640f928e632439b411903e4c68a1a59d40c303088724aa92690aac7823a59351030c71a37682aa0918782193839a476a03616f8252030a1d20f693490e6c2aa0918782376871a3bc85d616f8a96030c24679c9e6e0f88faa315a1ca030911e0f18852116802a0e645d71938f62175854e0929fd5175c64e3d880ba47082462d69f1a05585d63e88af207d84324a14fa30918ba93d8cfa27fc42ab376821e4d492c2476a24e8b782aa3d8a0354b0c21e37693521da801a3bc935a9e392c14ebc76a40e928e4d7c01a71e819e419535b47482aa8015357376a91aa0753531e093125938a1aa8c425b0969ec94d2ca9a7a6466b008aa7d052ce2a1b98149174c66a1744eab3aaa21a7cc856a8bf50938bd8a4e8bf4e4f39390927cc530712792fb4c19ec9470d2fa470523748d81494cee79a6a350bb3e693cd)) (q (ReplayFast.packedGroup 6 0x1f85c2221838e0138ede26881e50e3ce9612e8e6e2f892fe1c6804617aaa990c0d2963e08d3217182ce13c8fba22382eb4b78c5506dc1fe01f8e6e0ba8ed63658e1237c84b22e7812a06d42eb37c84b201c8f8201f8e6e3afa59e2c7aa129de92ca90f865e139a78a2f38be21c6825a6cf9b0a6d09b4a60a89f20c8898a846425b007904660d41ff01f80723b2812e3b08fd234c8e6e9468f8254e92961c086ee26a8a8e12c8df215c8be22ef90b63d384ca1388dfe6c187b60c0825a05d82ea51681fd0bac88e0a1c4920b6425b2e78a921ba424f69d8efe08acafa8a541fb39b8e125f88ed62cb91f5077cd3240788d5045cc8e35e810f4e5aa9502fcf8207740b339b84b237c8fe501cc25a02c820e01c887e22380b202f825a01f8e6e043812a04582ae16a82960b08a8e07e8ed24f78d5207984ba0e3a11240c89b907ec2ae2a386ee12e82c239b8b9e3b1822a00692ca9db8d8a07e8f02433422b3a5950e36b81fa079d0ce3c0a1cd043c07202c825a171a71611b807e39b810e2c78ece36581b704b8e6e4b286ea2e78fb63d68dfe20c410f02c8072096a716171846e02f807e39b810e9678c8e3b386eaaa58f5a37f410f01c80b209685c690fa78a01f846e4b286069de80be221a4a60b3888e0918546124843204340b301f95c602f8e6e3848ece086a7b2376825a01c80b2221887e17085ae3ee8faa0b58a8e2c584ba1bb84f20f88c56543a9ba3f584ca047c3021ed410f41983561a1a04a83ea0f683b876235b81e502cc07e57180be39b8e123b3821a2bc865a37682460968072221888e21f85c23ee8fb23ea810e0ad84522c592ca9e2860619081aa06983561c180b20479c36525411f3848dda39b965e5438dae40b40b326f90ce225a18a7b280b2815410f170888e22195c639b8e123b3821a39782de04381aa988a78a0d586d283e8f0a847410f3ec85ae2218e123768e6e42d950e12f8f2654440bf096807e04395c616c825a02f80722fa825601f810e5718e6e3b48e2205d85aa2a3888e3b68b0e9eaaa923ef8ffa3fd81ae1ce9e4a8048a0e33c848e1c940bf01f8e6e0438ed23888e263678d9a571a7aa096807249381ae197815a464888e17180be02191fa04d8c8e176410f096807201f8bea04386f20478a8e16aa6ea0ba411f043a71a01f810e047a6ea1948bea096807239b85c63848e5e2238ece08a849a483a1c9047c10e01f86f20968072221a4a6226410f2fa825a01f8e6e06d825605d810e3a58aee575aa922ea8ec609b410f0968bea06d825601c807e16a8a8e1bb825a01c8bea095807e05d85aa2a384ba00685c222392caaa48bae3628dee9e0810e047874e314929e804849a1c941b72fa825a01c8546221a4a606e8606190839a17082862eb8a3e2a0824e3c0a27a81fa2f68ad8e0a06d8dc64a4424f8a6a08e8b6910a093428701c825a2fa888692982860e6c5c699c8e4d0a1c5c2083425b01c825a005839a1dc829a0a1801a1678b590e6c07e09686da37e807263f8bea19385b6223849e4bd425b01f8e6e0968ed201c8d5219387722fa85b62239305096c0721d9876e2fa807e7c285b6223839a127825916ccdfa08342670a2820d098e6ea08342278d09f5a293a33904fce6e32392d66368e2609b407304f807201f9082099822615680be08242274de8e6e5718e123b3821a0898b1e2fa826285f808e2228131099d08239b82aa03095c638480be1bc8ece2a3821a1a8413f04f9081083c6363c28efe8bf413f16c826601c807e0aa855a37c808e19984fe18f865e37c808e13f84b239b8f5e22287fe71c820e1baa88604f8042676871a3b181ad1c6de563caa3791bac12e2e799da077420f71c8df212c8e6e09799da3ef8212323820e17586378be8f028d045d77258b6916cc26601f8e6e38497e23b384dfa218cc2339851909bc26e3ef8f4654344a30958cee3939a8aa1a809e95683ce42181b10e6da8a37b92c9099c07201f8e6e4208bea09982aa15684b237c937a023866618d8f5e222aa923ef813201099d9099cbea01c807e099937a09585b205d42672fa908201c80c257581760e6808617541f77c6861a7b8407301c807e07d8df219292c907dc1f64ac9081094e2da186a24907dd0821e0864a49a407301f8e6e37695c69ec8e125f8865a1b68ece28992ca181864e192876a2fa90823ec80722a59c722cd40733ea8a262bc8c8e09991c23d880ba1e4871a4878432094814e09281f67b89cfa7d5909601c8dd65ba83de903839213787ca22442537f5854e7a4424f89284a28cf417705d824e09446670aa855a023850118dc176199825117dc61280b456700796ca68d9a326909a1268f442b00794fd097c9e627a842905dc25e7e5407f05d807e39e84ba95a856605b86ea460a3f6a978f8e3e58e96543456705d856601f821e39e84ba6a9a49a3768675094e07e094a2f9159c07e12e8e7a05d863a005821e159a56a49886baa9787760f1918230b8c4a926a3aa37b85b6) (ReplayFast.packedGroup 6 0x4ae801e68d9a4268f98de686816b2dd94e9045c09603f80724a38776192816a04592b204a411705a811603f809601c928e1dd8e96192863a01f8e6e07f8e263af822a0af826e46c820109bcc8e02f824f2a88f5a041422b01f807239b80964a380fe1dd8e9607f8ebe192863a21c813e080d2ba175801e08a99f507fc25e3b596f22f8828905ac0fe02580724a3807e39b8e125f884de3b5412310a93b9045c09603f80724a38776192807e0b1811621c812204ad40e4119415048c09603f80724a3877619282c601f811621c8b463a58e6e0488ebe2e786ea323aa963cb8f5a27b92ba007883a68f9a366909a3aa398abe961412302580fe01c928e1dd864a0b1807e04588723a58e6e0e68ed5045ce6e384949a5f8409702580fe01c807e4a58122107a6ea0458aee083812a3e08e6e38497e25978ed63238b2e5ba816a47d8462a2b911d048c07e01c92963e080960488d7e37c8dea9e08a8e71c8c2aaa486ee8f7412301f80964b28aee048820e01c807e39b8baaaa48ebe09b412301f807203f92ca2bb8f820258e6e38497e2048825e2f89c72079a88a9688ed5079c496381a1c9048c07e01c80fe4b28aee384809639b8baa5758eca0958122197863e03092ba00795b9048cbce0f841173a1901a4b24097025807e01c80fe045812a083841e4a58f823f48d3239b8dda38497e27c28ed63238aee085820259781226d5811a079aa263da88d63fb833e13841e721d89b64dd8f49048ce6e3848ed60858b2e37681fa0b889e2048411701f807203f92963e0809634c82d60b6820e3768e125f89f0a6d58a9e29d8aee59782e9025c0fe01c807e39b8f82025812a2c782963b58b9e35f8e1232380be1568116aa58f5a195a4923daa5e2a0f409701f807203f81fe4a58f8202592ca37ca7822a38c961bba72e41f8492079409701f807203f81fe4a58f823f48d3239b8e962bb824e025848e3b58b9e1ba8ffa3d781161808666195448f01f807203f81fe0258e6e3a58aee0938ebe2c38b92123849a2bb8e9601c92963f480fe34c807e39b88d63fe826e5439f7a325904a3fb449b01c8fd203f807e39b8a8e023850254387fe132448f3a5807e01c80fe07f8e6e156848d025c096792448f2bb8ebe0e6cb920c0c26e3258c7a15992b9093d2963b28a423d186e907fcf8234c8e6e3768e125f88b9229b8a9a04b8ed64b282ce9468aee048c12216f412b3b28ec21c086f202c8a8d03fc0fe04a864e06e80fe04a876e01f864e4b2980e37a9c729d681df30a8c4a9e0412b03f807201f81de04a87a64a5844e8728efe873412b03f85b60c0812a03f81fe1de863a07791c2093930d0c0c0fe16d807e04a80fe07f877a2ea80723af81de0b7cbae3a58f823e49a8a02fa55a278a4923d1802e8de41ff07f80fe1dc812a01c807e3e092ca6038dea9e0828b71ca9c107fc0fe0b282c61dc801a077812a01c807e4b28fd237a8ffe3458cca37c8dee3e09296223887e221a7820d58c3211989b62d6a1ce8529eca871a1d6233a12a35c41df16e80fd04ac0fe4a3807103fc07e07f812a03f41b73b2812e12e90f103fc1fe083807e39b828a3b580fe06d81de2cb815a01c8fd234c8f824a580cf0338fb23ee9dc23ff41df03f828a06d807e39b81de17080fe493865e01c8fd20e68fb25128ffd0a2c28a07f820d0a2c07e01c8eca06d8e6e03f81de07f9f0a18186420a287024a5428b1518e5e8ec965a8a5a33a891a08a35aa2d506dc1fe083807e39b81b63b580fe49381de07f9f0a18181aa0a2865e0a0827e15192429e2888e2218fb227e428b96792429e2825a6d39b426cf9b4aa72a65106dc1fe083807e01c81fe94692961c085c206d82dd07fc0fe01c807e39b81de07f8e123afa7be17141ff03f807201f8e6e07f8baa9ba8bae3b2924e1978bce3e0aa92397a78240896f107fc07e39b80fe077828a0ab82b61719f0a114864219781fe221888e3eca78a09683562d59b4907fc0fe01f8e6e07782ae17180723b28e5e2e741dfa84a4a503fc07e0c0812a1238a8e01f807207f80fe1268f6a05ba512077a90217141df13c807e3a18e963da8e6e3b58b2a12e80723e0929623381de1c284e33fe8719126c07e39b81fe3b5848e2a384ba01c8fd20c0825e3e092962f89c722cd8c2a9e092ca221838d123c5ae0c0820d0f8d44a16f430303f81fe01c807e0c08a8e2ea8bae3af8b0e12e929639780be3fe81a2077430301f8df24b284b203f81fe01c807e39b863e2eaa6ea2eb8ebe1978bce3978be202f412332f953503fc1fe01f8e6e04880fe3b5812b384820d03fc0fe2a384ba04880724a58fd201f8e6e3af812a0808e863fb8e96132870a449412b3e0825e0b58be271c8b3630aa78217096f103fc12201c812a4a585aa03f82e106dc88e12440ff22380fd04ac5aa0b5412307f807e39b81b60488ed638485c604a8b9d048c1b62a381fe01c807e3af8b1e2c583020b081220f89f0a9cb907e07943e30488a8e01c92963e08fd2))) (q (q (ReplayFast.packedGroup 6 0x3339c7214b83de6a640872158859002c072020807e03380de04f80c605d80867a9a8be9e68882002853e38b8fbe3d6a86a2a8a7c229c8cda72c417701c808203380de04fa5ae2fa8dde1c99fbd04fc0c61b9a8122209ea64098a8d037c0de01f8675037c0ce01f80de4de8eaa05d9081037c0721b98e6e02082562a38df20378be9033c07216480cd036e37a06e40cf01c852a02084b6033a5ae2fa822a39340cf01c86fa01f80824a58bea22184a101fc0b23768072387808212d8e62323807e1b3821e1e08e92033a37a67685be2ef8842036407f02c80723878dda398808212d813e087830e2fa807e08a8e4e031859a2209ea508ac21e3e89cb23a4820104fce1e3768e6232384b639b965e9ec86fa3f9870a67684ae5ba40b31658071020c08202c813e08a864e1dd422b02c813e01c86ce0ae82b242b42032f89c7104fc08201c813e08081e6080808201c878e4a5420302c813e49380724f780ca17483c504fc13e05de5ae01c86fa4a5414b0778b3504fc14a02080b201c813e19d807238a8e6e3b386fa02c814a133808204f937a42d90823aa80c602182aea04a79a0978f8a9e083b504fc4b63878dda42d813e0878dba39e87122139ae2a01413f3878e6e04f8ecd052c0b2190808201c814a087871205d867507ec8ba87341773a48e9612d8e1e398a37a16f8c8e676884e2ef80db32e80d9052ce9202c81aa020937a01c8e2a3b3813e01c8e2a3a48e9612d870a42096f23aa80c69e6413f34b8e2a12d84ae04f412b79584c902cc0b2020807205d812a95a86c6079412b05d80b2087808201c908208087760f1863a1928e9205291a207e856a44e82c604a414ba0c8842052420305d80b202080721ad876a006820208a8d76249422b24ba74e21d8022354853d080c1761da801a01c86b602c80823878dda3988faa3ee93560808e6607d84ae3fc8ef107ec1fa893420332385a224b84fe904887619a41fb819869a88041f777ea85e78b41e742e9aa505dc08205d80b20f185d239e821e01c84b619d8e1e376a8329fb9e5621084c905dc0b2087808201c817619d41a70318c9657d417712d8e1e3768e623ea8fb27958ffe32e8cbe33284ae1a08a921cd88820a1415b39e863e37c85f9052c4b63878dda0338e9902cc07238a8e6e02080b21b38ed21b3908a3e6878e45a40b301c80820528a8e37c8e2a39b84b64b2815a1be80b234b84ae04f870a5bc80ce32588421ff8891056ce2a422853a9f78f52008aa25052ce2a1b9923504fd7e25978faa3ee96e9020c072161808104ad1d23b9a345045e076186a065025c1f67a44083020809601c40ff2539b91037ce2a12d8eca378408301c808203f80de19c8fd238a8f824a5888621f838e01082ed037c07215f8e6e38a808203f8ed62a3859215f85963f4886638a8e6e34c84b63e092969678886223887e0bb80420378be22308d5e71ca2ee2cd82b6871a1d6852a1ce7b2a0b21fc8d7103fcfd201c8e2a39b84b63b286e61be8fe602c902a37b8e963768c2e312801a9dc85922ab8b9e3bf8609020c07202093de0328095033d9da2f88719032c4b639b8e2a21e94b636e408301c8082025c59619d4083020807214a84b639b90b640d807214a8e6e3b384b6020814a15f8a8e42d801a2f88dba71c81de2cd82b667b408301c852a148852612d808219080960878712a268e923a59e568de8be216f84ca1ca8cca1ec89be11982b63cc4097020807214a84b639b86fa3b3a59e3a5870a06aa6229e28e9619081a601c852a14984b6a269e568de85be8e384ca9bf82fe1ea888e12490ce82c89d21a1408301c852a12d80822a38e7a1b986de0878be23a59e561ca8ffe3328476164888e12482cd020c57e01c407f05d8a9a095407303f80824de807201f813e02580ca0aa812a0988115032c09601c80fe020813e4a58f823f48d3201f8e6e38497e20798ed628980ca05680cd032d24e4de811619780c2aa3808603241e701f807203f808204f809607ea51a07941fb4dea6ea2ea95d63b280c2045409701c80fe020813e4de80960aa812a099811504ac0fe020937a01c813e0aa812a01f8e6e3b28ec204b8be202f8b9e0834117493865e67e904667d409701c80fe020813e4a58fd201f8dda045809609f870207ea86a027822904fc64e4a38775025c07e7c2807e03f8082045825e5f88e123768e6e190865e0258ed6096a8865138cc216f4097020807e3848dda03f937a060807239b8eca0258a1a030409704a92ba16f801e3458095045d7e24de81820ab84522e480c29e292ba007809768d9a4268e90a668f408301c80fe02580824a3877d020c09601c80fe01f928e1dd864a045829a0a88292020887204a813e08085d6872420303f812a3a5807201f8e6e3af8301020c2920a8829a03f80724a387763a5864a4a58f823f48d3201f8e6e38497e207e84423b58c8e2898216020820200ba95608ae72a6434203278807e03f8e123a580724a58e6e36e8f4e214921e) (ReplayFast.packedGroup 6 0x791a66b192762389bcd075c922002418f0078d3a1188c6a033903a6e6831207591a66b1927670ca3d2a94818e0d5839290b917a0a7821621b8eda020a135075d03a2dd9c79063c01e6e6a68e6fd417b2e481d5033cd3a033849e05e82da1e7801e3d7a51a12383960639bee3d0909a4ca99e5063c01e0c583aa063a76258743ab33f801e5909be6a85888668d439734e801e12795565dc97065de8196063873a4cf830a2f2a1aa27b864e26342db34e801e33f82da2fa842e60481962de9272237921a2ba8ae632b89ee7cba78a41040cf0ea839605e801e21d8fd23d7a51a96b848e71c8e9211d84526fb909a71880ce679447702f915e3588ed5114c316007a9ca11495269d79be1114c01e9d79be50eac39631a801e10b8452410a55a21d830aa9183720ea8b765774453007842e21da762a91442f40e9c790e5cd3a002817a346801e0b6a5125d683f63d7a51a96b848e5dc9c723a58e925de8b7699592720e5841a549842e5db8d964578ed50e5d21a57ea5f60e5976d10be5ae4d19342449838a5dd80be10ad31e5db4397a2398062ae915e5dd417b221842e05e84062668d3a21b8c5230c8f5e3ef8dda17b417b114877610b84d6007839634e817a944842a06b9042a9190821c8850a0c58d5214da0e6204981e87a862e7fb445310b801e94482d910bc01e0e5842e114801e0e5847610a89126f383720af903a8ef9c3270a848f3f4a49511dc77600783965b297065d0975a11887421428912439a5ad10bc42a244801e946842d114c01e0e5845226b842a244842d118c01e0b64453007839610a8912007929610bd03a70c442b34e80090bac73a0ba441f16586810ebd2da0eb420b2d282090f8c01e25043c7007a9bd0edc01ea20439b31184ad0e3cfd6132438323f8fcd0cfcc6e58c430f1d68a610c0cc869e0406315780610bfcc9e7f341e707881e50bbcc520e090290bac1d21ab42df40e99a50b6d03a5e042bf2dd9c210abd3be00795010aadbf200798690a5d7de00799a5023c94a0234293668801e5f6428f3168c650a2c52a171428738f8a5509fc01e5aa813e666a596035426f20e801e6e297726f9909a7088c629a39d0e93642676e396060749b09098c94676a420b27c8d02082425f4928cae2b8420f0838d1e03d9689096d00e43b424f22099026f942331ce9b4908ae42e3314227721a59671a421303e8211087c30a956a9a5086c30a9569071084cc6e4358a59080cc6e080420f0e780ee347420b28892cd080cd020c689f2941981907fc3fa61c41fb0dc8fad079d0069758e5901cd95a01c41bb260a9b105dc01e05d41a738f967d05dd03e5a7414b38f9ebd050d4e600793a504fd99e00797d504ad62e0079575037d5a20079565035d99200797c9034d63e007957d031c3ee65e408f25d8972647408323e9ae901fc2ba1de407301ca7ca6fd407341aa776657400b01c800a01f86ca0208292162877d020c08201c800a01f86ca1a7808e1bf877e079829a2189081023c07e1618071020c072002807e15e864a1b2877501fc07201f800a1bf808e079808203580d29f9a7fa42080c62208a8e8fd80de0a38ddd037d17a07e90cd035e43238b80d29f98211023c08201c800a01f86e20238a8e031c27e2fe888209f8bfa12d91fa08c81a5023c07e020808e28b807200280d20828876160408301c807e00286fe03581e6034a7e60208eaa420408301c807e00286fe03581e6034a7e6020853242083c619f80c68ada2f21a5a301035c0d63e28072002807e1bf8f9e14b80de4de84b64208eaa73f8dda3988c8e04a88422158fb2a27871a06e412b01f80de4de807200286fe0358f9e4208eaa3768f8a14b86e212d8282086812e2108fb21c69285035c07e037937a01c800a1bd80d212da99aa018d7e3668eaa0359081037c07200286e22a380de14b8df201c84b604a8dae369950d04acdf201f807212d884221d812a8de892d037c00a01c807e034a8061bf8675033ccfa14340c715b8ee902cd1ba089408318f9af101fc072002887e165842e19d400b01c807e02c858a00280821df40b301c807e031800a02ca7ea9f98e2a19d40cb8d8a6e502cc072164807f002808201c807e1df80b24f781ae2fa80ca095924e17440b34a5878e079407f002808201f80b2193877902cc0ce02c820d033c07e02c808201c84b66a28baa2788deea1a8f4e161888644984a22fa407f002808201c84b602c807e09791c22faa5ae39b8e2a3b581fe080814901fc0b201c8586002808201c84b60958bea96b8e6e38a82de42d86722a38df2543400b0028072033858a1b3821e01f808212d87823a58e9267680de04f8c8e5bc8fbe38c824d04fc072020807e00280ce16287823a58e921b380de05083da42b40df12d86ce08799da1628d66aa49cb22ea96f23ef8cda478852e6a640cf00280ce193808206e40cf01c800a1b3821e1b1807e02084b695a8bea47092fa16187823a58e926a2aa922eb9cb25bc99da2998cda)) (q (ReplayFast.packedGroup 6 0x3158f8a4e3801e529404f3698dae36d8d9a362804e0078cf60ead50e04e812e27880320159486a4f8352538a84e7ad404f04e812e2788032015804e01083aa127848a5218c86a4f9fc64ed93a24e380f20dc9a9e4ea43ab04e812e2788032015804e01083aa521a93e0d493b64eaa58a4e843ab4e790460ab413b810859604e422f275800904ec49604b89ea36989e60138d9a010813a08b8b423b483c287d413b04b8d2e9bb80323698dae0158d9a36280429698b8e3518e9a0ea859a18f85e21f193ca3fd9076223853e04e8e62497888a501459b166888e00c888aa8943ab2788d8a04ba5a6369a78a3a68b8e34ba6ee00c8dae2ee8056279864a1d9888a1ef83aa0f78fa6834930a522947e51e93860c39405166c03201381b1165cdae11f9f35164c5926469b3a2589b29164c592256a7f5164d98e2579979162cfd264345830dca66915bc75e3d044f341da4b5138da0213c801e138456771d801e62b455b00798a514ed5063a894ed14dd472007938114cd40e007936d149db962439c2d148c922242891661c450f637801e5ef450367d801e5f944f35fc88fe5fb44e32439a250becd920be8acd137c61e8ae440f10385ea91044cf8f288de7cb8ad218c44cb0fb96ee9b044af2db8e3e44a440b102812e2e48b31128c4768de449b3fa8aa607497d1123d176829447b3378cd23859e5511dc04a00b81b22bb44671f5882d118c1ce246445334989a6a0a444727989e22a8418f323818d0f5e81645986b10ecce928de99daa8e42e399983b10b3d13e434411b04682ce0b88b92a0f42db28a8a322e942bf36187bd081c04e00d80260118205099e23e1f6a325090e706740a701081e9a24af410b2438679033da668f3946500ee3ee955401300eaa52004403b004a51200e903a0079c8e0429b9a5119c79004d03a004801e70c80ce1319c29033c01240e801e70c8f8200e80ce3258cfe316888a96ba51a6dd8e9e6ca83221ce8b8a3509ad666b927900ed03a00480ce007803a09984069e2a55a090a512029833a5418206594426700784c670c403b0338c9640e837a004801e00ea5125948266775847a65b99062239c860b69bf66d49a461428b626d48eda020872e8ab82a28a2403b0338c9640e837a0048cfe34e801e5309c2a58b9c3211e8882222888e4a5a5ae9469bce6dd9a2624e8e9e6ca832214282be00e812634f8452aa19c2670884463cb8fb20f5922e28144470e3a5ae0e2c38a02f403b004801e40e9c329469b2a033888e68994c222294c62209bce142a5ae32587323e0837a34d9c1e00e8e3e315965e78644032239a3d0ffc322549427b03d91dd081c37a11e8205099dc321119651004c01212d84be033801ea90888a51c878a10084c694694f6595944e0c8a0ea142888e503401309984c60044267033801234e801e2fb83fd004c10a09e84663f4801234e82d20fd80ce0de801e32592963e0a51a24e847622393ce099890e1189bee4269a4e68f878a2f9850a3ce90d9118c90e0fd8461099c2461df9b6a6c29a061ce850a4529e0611796ea099a06911dc3f633f8d3a007828e2e08d4249c88de11d890e437882911dc01e34e8b823e082466e49b0a1ce8bae2539b8a4c0819680f864e8c3446709e810a0fd801e410aa1e243846311d90dd09ec4620428fd2004846634e88960fd80ce0de8cfe0079296946a5ae24e888e4f38e9e123847a114800a2439a026e49b6a6e29b0a142872e2ec8b7609ea79d123c8960078f42581961e57c95ba1df872e0c8878a231427b467915a20b86aa1e288be6e2827a6e3446303384663248d3a225810a0b4837a34d8bea220847a34f84521189ed204b8ce20e3818e8de4467100810a3f4801234e8896033837a34d801e119934e002a8fe2439b9251d894e6da9b0a325888e3e0a5ae4f39a0200e850a7848c55119c4023f48012033801e3d080d25878c964a58f82946a5ae57c888e1e396424c095ba1df89f21cb850a89f44030428d3a00783ff002890ea8742d32178009042c88a033403b0de847a1008e2691784660ff810a0bd879600e8a3a0b4446311e98f1114c21633a43ab01589e29e2835d0b6cd369fe918aa3a418f3e1a365033c3aa0338d3a063849e118848e10d82da2e28451123c3aa0338d3a063801e1278cfe55584365d6821a131a3ae5de84772378b8aa1844630ea8d3a0638fc9114c01e04aa72658743ab033846231a8d3a063801e33f84522fa83aaa91445311880ce34e818e127917a2fa801e40e8b8a6b19c31033cd3a063801e12780ce5819726114879e0079b6a2e2a75e1319b91114c0ce007aa1d0eae68e8f492760e5cb8a91f418f063a51206384c6033818e3f480120ea83960b68b7609b43ab063a51200780ce0638fd200497420e58cfe5d6890e1e2845241c977a31692960ea9772a72893a5dba69e48f91ae23a8caa44b4453131818d0ead0623238f823ef8e5e224439700780ce5c9818e3f480126da84c66e4a75e2dd9b890b6cc6a) (ReplayFast.packedGroup 6 0xcf481f2dc98290d4c35220748271549f05083c246213801e083480b2099f39038c0e2016466b2028669213c9062c848332229b9920ac62289848271889ee91fdc62289747df00497f1055ce6a055a9811f1dcd67368cf11eddcf673c8cf11ecde5a7978cf11bec5aa1be47ab1488732244890261147a76fc80126194797593801255e479365798f665e45d74158fbd164cd36175408f164896e1d5808d1e0c08e164477b32385bd1dde47e8fb85811dcd04662143af8ff8a8a0418bde0eb476b8878f023bda256384a2591d9cb762c9455b2dd8b621568b762d89c6d1d8c58638d4747007969d1cdcc5a6018b4d1ccd8420079b751cac93200789291c9dc2e007987917fc5fea7e98911c8c40691088f2264a791069c1a65a242f732582f5149c01e0048526002471b16588c1181e2f280986128b345db3df8f860c9401b176801904cc60604c407f181807d00dc60600d440f10380190bfc6060bf4507181850511dc47600645bf16f80190b4c6060b442070818019168c5a2006426b18182691c4c606471470b1819f091c1c86a00647034a280191bfc606a7446fb18195a51bdc60660246eb1818d511b8c6061fd454318185411b7c60659c46db1818c9d1b4c60646f46b31819abd1abc6066bc46a3181980d144c606144469b181a28d1a5c60663f468718195591a0c6063a2467f181a8c519ee9860064677181936119cc606918466b181a479199c606a34465f18190b5195c6063634653181892d193c606904464b3a48019191c65200646431928019139c4e6006463f191801918ec64e006463718e8019179c5e600645ff181a38513ec60613e44ff18184fd13dc60613d45fb181877517bc6061de45eb18185fd178ce9600641ab06a8019176cfd63fd85bd0eccd0e31ca55a3d6a78a3d385d263380a63f6a6220ec8a01175c392a5843270c98019174cdee3db9ef5170cfc611445bf3a583b116ccdbe616447b11e862a1839e8911ede8e1879f1500cc03211e43b300c83b1168c0321c640db00c80d9166c0325bc42f700c82f5165c032676458b00c9125088c03208843e700c83e514dc0323d244f300c8e55128c032443444700c9db10fec03298a43ab00c9e550d7c0323d9434f00c8be10d2c0320d2432700ca3790c4c03236e405b00c80590abcee67d7403735f8d8217f803614f4263665801e5f3408f023a98e66941bf00c8c5640b84568f041b3885862e80341432938061044c0320638be1012c03282f803f0128142528947200f84b2014802e12f939a00493e20dd81b209894f60d78c5a0c881be0ab95064a5893a04481850abd39a0c880124f8a0ba539426306c804a51c84b212f8f5a13c41bf00493e20dd84b212d84be956a0ae828a09e53d87de2098c5a06141b3012939a00f80124f88142528947234e805200b84b612f834e08684920eaa0ae209a0a1050c04a51c803e34e84b2014802e12f88824e6834e00484927fd41133cb9075012d04600fc122012805200f802e06c801e050912214d81124c883263f49a8645198f693393664e4893a0c483f209893b21c781bd050c02e01481120d384b212f853606c801e4c8a0d23cb804a00f837295693b63eb8d02050411306c801e0c98fd2451847e4d98312220938a77692ee0ab81110c4c4ba12f83ea0fe88f64e4411300c81b214d801e0c98db236784be044891623f801a4e484a29b78f710abcd121c787460ab801906cc32653f94720c493124e6844606c93e23448596530aa4224383ee259a4de43d88de16290de53d459763da9a2528899e513897a539444751c84b2014802e12f834e7fd81b2122431353f831253f84ba12f9dda0ea844624e88e6530444751c939a24384ba014802e12f93420d38c260ea43270e981220c983134f881b351c805200b914611f834e4e6848211f93124d0831212c802e01284be05081b20659f9e7e987ce7ea43270e994720c9812212c805200b84be0ea844670d907641444470e983260eaaa420dd939a51c81223d6914653d84860c893127a194e50ead39a51c805200b834e4d0959295694f50e9d03e0e5426323f82610c9c3260e5d50600793c10c9c4ba12f893a2398326530896a25d94a24f883923e2a9b50c9c4ba12f893a239801e252939106fc14a00b804a67881be0ad84750abc03236c8d9eaa784a1052c4ba0c9413b608801e6c241373ab982104ccfdea98412f18ba211015c786910404f344a93100cdf7e00c812e2e5a5a500cc13a00c93460079325010c31a0e840333698dae36d8d9a362950e0108032013939e04e914612293ea28d404f0c289e200783160c494fa2fc9475010d2f2007931500cc13a04b89e200c80563668d8a010804e04c81364dc80ee0e8a3d249d82ae521a93e0d493a239881490abc2ae302839504dc04200c813a01381323698dae36d8d9a362801e50480ee0ea404f04e812e34b80322ee89e6010804e03981363238e5e1118b462e382ae3028c6a35092768f483a60d98372)))) (q (q (q (ReplayFast.packedGroup 6 0xaa5887e223851aa30846a059a51204487ba072c1ca0cbc32e76187e677c432f1f487ce75c4187223848905fc2da38d41670cb9295037c4da0378c863448d4e0698ba63f483a209699d63d18f829e0832635882da0ec8df62aba3e234ca5ae05980ca0f28bc20f684464a596fa3d786463cb848a9449a863c5846a06183ea05f84aa1d7801e79288fe60944db3218f829e099d60968f4616240df0378d120e899d609684da5328e7a34c8fd24a5844618044db34484c63218d4e67583a2069825a068d3963eca5ae3d1832637f8ba63898aad037cc863e0a782069825a32f8bbe8638d4e0fe80de0d68ba5037e18e32199d609681a20698cde9428bbe3e0a78215c8cbe8f883fa5be8e2a5978bb62f083a23cb94ca1e68f5e037887e171888e463846a06183ea05f84aa007875e5a098320c69d7d12ad7066c6881e6aa9b4911ac4f623381366e49aaa6da43eb05f873a7929dea1f99d7d05fcbb63d0815a0c69d8e3c09d7d037d9d63d78cde942879a0698cbe8f896fa0faa5320f6925e140846a061817e63880dd0fac8926a184890e8cc860c0cf829e0a73e96b427f22e895218a862e77a41e709f8261069c54232199d63cb825a3e08d323f48d1245183020ec929696ba5a61118f5e3d18c127768ba224e8e9e9cf8b460b082b60a78b960c98d6238a8e2606985c621f84e613b89b60388c560d9880623d83ea07984f615883a215b983242698b6a44813d0e8d68e59e96824559691079c01e07988d65db96aa5159725079c01e94f81e5069e5ae3a7929624e8fd23e08d3222498f62148c56069801e0a183a2079d09a136813d069c4aa13d8562079856e59f81a61d59e59079d83262d813e079987515bd1fe0c697d28598261158c0d662691fe5a2454345182ca969428723596ca5dc976e0a19775136d4326d2952a71f44ab5f198865a1982a622836a2af81e22d4a5d90e8d43209880d612b98dd04ec4f604d813a6e2960650b99410cbc45a122432b4b4877d096d20a00f41cb7999df61f69d89061dd5e75687ce754417f072801e2bf415b555801e551412b4008bea013cd2240f93120ec8f420138f5e21da0aa633961e58b888a3f095560dc957a0fda4f643284ce590404f40f815a555911a04a8f2e344903e056955692a80de55e96064c483b23d0a5a62d18376640898243f818648c8bfe31780d2013964698d964104ad03e056955655e96064c483b23d098ce2208fde58791b604a415b40f96064c483b23d08c860e78c62056957a0d5817e04a9f8a9d1961e3cb8f8a0e498ce3efa78200c417f321957a0c68fde10198ce3cb8f564fb9252466906e160961e90b89929b6aa6a23c8786215801621f839e56e83a21fe884e1589d7e164415b0e78c1903ac36a5648a2209690dd038cce2336817e038405f017859e4de405f167805e1948641017c59e2ed835a42f8ce233787ca20487fe205864203a807a23d805e00789060569e6a3c19d3a7999d8a1508dce68f819e0bc9c6203e832d056c01e2ed861e2449d427458bca70a40eb37c864213f80263388cde05686da1ae88ed017cdf213f805e3388bb60d690be33784aa17288f61369e6a3c19d3a7999d8a15089de62697fa05482f203a80fa0ca44db2ed861e7509d167539d362f288a261d42333d0856e08c435b1368359146c48a9b284910d6c66e0d68519241dd96753841a79f49033388cde2ef8bc223c88f626487bd23ec01ea798139146cc2230d8aae3378cbe14648eb1d5872e60a471316a8711238c07a2389d3a1839d2d238c61e1849e49235d77a0079695233c1365c946171859d1d22fc8ce881862e22f48bb22e8951233cb6618788bd229dab2184862a8b444df22984dd231dab2183a00121ae00a21aa031230c606229a01522fcb667ff86167f648bb74b862274748ab8be862e88948471889fdd17de2d617da2f906cc92606c861e1859fe9047cfba315884604748a718a860e7ff489b856862e26340e330f8c362f080e1045c11622940a337c80a213f412f2df812e1878899229df927e386167e5489b1859fe521ecdea9ce486b183a02113dc136611412f04ba0090afc4f613e802a0af473f9db873e2199fd215a9e8d219c62e818824a7b748631948a8d217cfde697a6d911ac46a5fa485b9a79ade57e41d339ea73904dc01e04d95721cc9046616a5a696b84c62e58b9a3a79856614984e082984904dc01e411985a091873234c81d200f801e1d799d63e0a5ae45184461228e6e0d38e2a389888222383de1df81367814733007903e61741d3007885e0748b4696941d300f801e074985240f985e3f48f8290899d60c08f460fe41d3007984e007885a304957240f985e3f48abe2bc8d3600f8d1296983b26759296944a51a90891469bc8ba6615845a1cc98223a796fa1a8864a07481122c09d5a757922a22988aa601485f4119859216c01e40f9a8661742fb33682f9126c246126427b2e18279160cc62160485712f8f1e0c445a317885a10cfcb5e) (ReplayFast.packedGroup 6 0xd98c5673792e675f410f34192a503fc1921d39c01026c08a00781a60eb803603880ca6e19b926e2808f0658859022c3ae00d80e2032a5a60078b960229b866e49b8a4c79b8d022c0360eb8356038808a023a5a645182b60b28a8e0328b9612081e620e801e02680fe71f977a723952a5749b4a19e9c2903fc3ae032a5a62e5914612081e602282b60b28a8e00d8356038808e026801e03f842a5dd40ff0eb80ca9698b964518482079808a0ad82ca2a380360d580e2023809a00782265648c620fb8d2640284ce03ad0ca955409b20e801e71e909a5dc95d25649c22261951a6d0408f96991460ad82ca2a38e7a0078d5a9ce819e3d59b8a63386e2834408b0eb803603883560329146969801e42f808a19c809a02384822e581e634983ee03f819e6e29c7a4269c5e71b97722488bb231880e903fc01e7eb9faa24880fd023c036022865219c809a0eb80e20d5801e06981921d3859e7e8408b0eb80ca13080360388356451a5a6007808a069808e9299e9a0349e820659c5e5dc9a36276836238f82ce15d40e3007821a42c408f451848a00fa5a63218d2a13984ea16a85ae15f8ba60438f463e9832605f82da2c78b0e92984ee03881bd022c03e451a5a632184822e581e6022887e16b808e3cb85da3ef408f007846a0239c62934976d023c01e41c808e5e088d65dd836e5dc408f0078c6e9349c8e06e9bed022e5a62e5914612081e600788920228f2e0a1a4d20da9c7e68f833e718408b3e2a5a645182c20a782ca2e5848200f8c8634a801e6338fbe3378fd63f784ee0c98e163878e12214870e020808a8c0a28a820a2ca1a288f9022c08e7dca2a68cd85561384037032a5a645183ae3218d2a00788763d7a3926339c723378fda00d84b237c88860ea85964de888a3efa1860439e9a3848e1a9ce808a13b86422e981be0a781e601c89be1c580827dca30a8a9a09a155aa1900dcf5e6338fda337874a8e48876032a5a64518d1234a88862229e9a056818e06c84822e582ca1baa73a26f8a8e8f6803619f41b300781a603486de2f481927a3418f0eb8f5e32188768e4888a0bf88866338fda33780ca969914634a801e17883aa1658fbe8618e120438ba612082ca0a781e601c89be1c5876a020a30a8a9a09a152aa19043dc72633a5a64518c862e5848a3f6810e0ea415b3d798ce3f68fd671ca5a64518c860ad8dc21ac8ba612284761788326043c59628c8fbe76d8e121158b41032e5a64518d120eb801e95881a606c815a1ac80ca3d784fa1788311032e5a645186b2344a5623218d2a00f810e032801a63340cb00f92163cb8f460c98a2a3918aae0f6a6e60d59ea6011887e1ef846a0728ff6032410f00f8c8613e8f46112810e0c9415b0eb801e344a56206981b206384fa3d7815913ec4b237c8531056cc86112810e1128f563d184b20c984fa223887e056444b3d184b23978e461b48325063cd1295883ae0638e523978e460c4803e11285310c4cf5e14c888a0bfc4be00b80520d4418f0eb801e344a56206981b2321818e0c48f5e8e4888a63398ea2218aaeaac82fe51080190bfcbd20bf431306c803e14e8d12958914634a815a0f0888e0f69dee30d98ea0448f460c4453b344a5623218f8a21f8fbe112cf460d383130c98bd239e8a8d056c03e344a562321801e224831263398ea3f7801a2ab815a1d387aa16da0110c4c35600f801e3cb8f4611a832641c89220569fa9063cd12958a932451a5a63218d2a35f8d963678f8628aaa9606385320f68f2e3d78ba20d58ff60c48a8e4da8cf22f0844a14e8eda1bca42514ec01e05f853a14b80810c4c5b61df8892909852e3808e3506ccdeea19802e14c8f46027a5a629f8dfe15883260c4a73e39e812f06c8ee604b4563a198026344a9322ad8dee00b85323fd8f5e3d18f2e02780a600aa5a62a08a6629f8dfe2d18d2a0638cf2158888e21f844b1ef81ca11a418f3e191463448d2a338818e0f7844a2e8456334a8cf21588e2a14e8ee67519d8e1069e75158c01e15b85627639d161f088d915bc01e74e88722364563007841a1f19d1e751856a1f99a0514edd4a79e841a764453332198ce0ea86ea00643af3218d2a0078bb634399e23d69f4e67780a60ec85d21d28d9e12d84b200fa62222183ae94ea93214c853a8f69ea9157c9f257e9ade18c454328394c90e8c8be2d9431b0e88319146c8aa8074503069961e0379296593893a1318f4255e85020c895a20fb837610e905e590450304a9652037879507ecf2e07e44ab3cb8a69083c8a6231415b24f84a9034c20e213815a034801e03e8d1d13ccfde1a044db273800912ad57a06698850fac55e87943cb0f2a2721539f290f2c56a1549ef90e8c3a28a8854e7db43a315a88250c6e25687c855e7b9425b1f79a41069c12a59441a300f859622085d5059c31a0d840df03784da05940df4a380dd059c0de06999d63cb825a3218d3217b877e16d8fd2908881a45183b29698f5e19283260688ba613c8e26)) (q (ReplayFast.packedGroup 6 0x69b9ab9032c60613788c1031c0ca0fd80c5032c1fe5f1409b0a48b76098408b619850a60a40734a89a35016c84215f82bd00dd06600d903a015c01a625403b690801e5ff4037624801b00c803a00d801e0068f5e0759b9500dc03a00c801e0068f5e6e58f5a72283223418f4600d829234d81227248ff61928326002852610187026d38ea6016837a2238cb2220888e3259b4e0488f5e6e58f5a7228f2e0aa897e335805648f8bda27b8ca23918112aa5835aa8883d20cb4057456919e1aa882e1728055016c01e00c803a0068ff600d82923d785261c09b4e0229b963d69c8a0c88f2e5df8c624fb923e494922641b805a9a882a9016d17a90b849e0718216a059c81006c03200e80360a4805a01c801a048888a0de88823258d360079c9219285e214985962238fde1c08fbe3ff9b4ea0c8cd65718cbe6be8ea68ab8a925b1401b01c808a007803200e9c92348812200d82925df801a722809a19285e2002859610580ca7198c8e1de8fbe39780d670b85263f1887613382aa432a3f9035cd9603a40cb00c801e00e80360a4812201c801a722809a02281961e5977e0c5805a724912e12ba5969a78caa4209c8248f821645f80ca70b8fde1c0a42e6d382aa3a9897e4ba40cb2258886149401b31ea78a345a55a03280a6284801a3ff409b007803a00c977e01c808a016812200d82920268c8e19285e2006877a1658d963ef8e5e03580eb14d87ad035dc722ec8d0a0079c9270b85260fd8fc61e88cb60aa9c820dc915e51a81a5026c01e00e80325df8316022885a7194073022803200e801e0b4819e70baa5272280723258c8e5df855e719407300c801e00e82d270baa52722808a0678d0a01681d66e5807243a91622ba8cae222801e7cb977d01cc03200e801e0b49c2e00d82920759b9613582aa0169c9246a92ae22190821d080722228fbe5df8c5249f886e6d340731018e3a3768f0e9ce8ea6a9a899a6d3405b00d803200e8292007808a2db87662d49c667209c72457403b00d801e00482dd00dc01e00d805a33f904240ea55a0c280725e08c6a00e8d422dd808900ecc6a00e407300d805a410a55a0c28d163d6903a10c801e77188826e6aa460dda35e01c810a70c405b00d80320079c927228f5a345805a7208ea20269dc62209b960aa904e8d79c2d026c01e00c80367228d163d68c7a048977e026a171034e3fe956405b00c801e00d9c8a9e2a55a029805a28480cb37ba789016c01e00c805a5df80367228d163d68c7a048809b022809a24ea90e3f7a76a090409b342a55a0c28f5a31e84ca0678f4e16f405b34b80320078036722a78a95680a60c28122220833a30782aa0dd809a6b98a26223808a7a181a62b18b924cb840a088805a3a0837e3ae8719026c03200780367228f5a31f408f27b817900dc01e00d8032023977e724808a22082aa0268bfe0329c823a88b5263e923a4419901032c01e00d8032023977e0268c5e719808a22082aa0dd8c1e3419c922229b960c89e8606981263de83ee640817a43d90fa27b88de8f2a40620d8bd9026c01e00c808e72480365df88820aaa682007803600c808e5df809a2229b95026c032023801e00d977e72488820aa8f7a0dd8c1e34183222f5800a1f5a40a640408f02280360fb80320078b76316903a995978249b927208f88de8f2808e220aa466b495c29379c3206b893a1c1a97a2488831023c01e3cb8f5e9ab83226e6403700d808b00c801e10b856500dcc620c5a6920da83ee3498032007a6c200d88de8f284ce7cb86324028ad68ef9c9100dcc620c580e900cc3ae0078d120328036022aa9e069803202383226e2801e6e1830e2239a05023c01e723801e718808e43f90aa42681da100408f007a532026999d00cc01e344808aaa781a694c8036032a5a60eb808e034909a94c801e3418c5e00c8fde6338f2e2f5923e08f9c7a093999500ccc5e3418d12aa7a53245180d643891122f58f2e22080320f3888e01c89be1d38bd283f40d7341a53200780d6650a3ae65e40d73178d069698b460fb8422109819200c8f2e2f5923e492823e8fc80d622384e1035ce3e03d8a5e272a61900cc03e4518c866338fda17883c2223803206840d30eb8d1296980ca022a532007aa9e0699c5e023cb46007808e71a80d60fba4ca436823e64088826f8408f007808e6679c8e0fba4ca436823e026d9022209bed023c19634291969a789f2097408b00d80ca0eb801e038808a069810e065808e235885a5db408f007808a069810e0658d0a026914612283ae00d80e2032a5a62d1808e3f798ce3cb80d271880f203f870208c90a1034c196318848d023c10e026801e02281a60eb80360388356032808e71a80d2718408f065801e03c808e70a890e72f410f026808a00781a60eb80360388356032909a007815a71740d37079f8a0439be221f80d1056c01e5dc8d06451848a00fa5a62d18c8634a801e03c80fe0439c223f787026339b4219285e23cb873a0d385964b882da) (ReplayFast.packedGroup 6 0x27c862a17ea1a5046c08e00da5ae39b888a1f280fa019a9ca131aa820a3a8fe4a5800a221887604380e203f89f2350927248695fa01ba73a085861e18b8df2882406f27c95fa2b7841a01b8ac261997f25a1aa1624d410f71888d666d9bed03fd526038d8826f8a75e5db408f03e806600d84c602380726e184f66e480e2549408f019a9ca00d84c603f98f654ea51201c808e6c240ff3258f823f4800a06887aa3ef85e2223a5c503ec066a728036131aa820a3929624e8f823f4800a6218012098950a32697720dd8c962229be602698f6a5d8195019d046007803603e84c601940fb0428b6e627406703e811a047830aa3f801e00d810a04898c24a5a5ae27c8e9e019a1de11380fe08298b903fe5ae3ac8ebe0d39c7203f8b363619a7a63a406700d928e96b801e0028bae2e782a20b182ba09182ca3ac8ebe8169fc27b3834e053815a854889a178806669ea1e103ec11a047a8fe08b801e00d8d3204298c23e0a5ae27ca1a68c39e522eb8b9e2c582c20f79f3a16c969a12480fa221810d047c01e627411b007989e00d822e007810a04898c23e0a5ae4c7a69e3a798ba49292523ac8ebe947906e0d38f0e38e8e3e3ef803a325887e5a696120aa40cf0ea8ffd026c03e34b8fd24a58f8296b84c68f9893a3ac8ebe0d3a7823ff9c723ef858a9cf8cbe4f9838e20f808a22396c60908a2650783de02689a20ca813a01c85026d39bf24529a41026cebe6d5a956457a88606a811a110871e02380723358471023db966e284f66509b9205a9b69022cf823ef84c60d5889239785ae02297266e19b8a077a6d613da50e6e4408b131a8fe00280720868ca283787ea84b40731f2800a3f4811e05e9296908888e24e80721488226316808a61998726218b7699581a249b8ffe08f85e232f9ad209089b25f1408b24380127089bce0798b76514407301c953a4a589a2047888e1f28fd224e8c963e0817a00f800a5fc98665f1982a13183766238c5a02298860f080ce078a7226208ffe303988901cd53a4a589a2225811e2238fd2908878e24e817a002808aa0283da08984963f4832201c8792143991e026850a1cba0f20b2a0e501cc3223e083ee01c9b1a6f991e62dd83fe6fa9ada0239be101cc3ee0c8a4de518807208c417b220811f0479a86124887e022411f4a5893a00284c6089aa82316817a2438012047953a05f97725aa974272e970505fc01231695921e4809a1dd417b3169886619817e5a1411f316aa821f2890e09b9bce05f9759022d046089800a1f29296022893a22489961e781e603183f25a1890e5d6408b0029046089808a1f2803e96b8f8222085d63cb8f563d184460fe855a9959ad6068926e0c8843608f986660a97c64809889022cfd234c87ca00f8dda3588e624a5a5ae3e088823258fb21e3a73e59785a2022953aaa18a76047408b1f2803e96b965e376a73e3f48d623988fb22208f8209094be10d9d6a0ef808a0c8a0ca82887ea01ca09e511aa7672786420468501022d7f205e808a11c41e396b8f563d184460fe982a022988a07883d5090cf8222485d60bb8c96358a48a5ba94bd08cd0f643ea3ca90184669aa422700284c64a5893a623aa824268b76243801204f9c2a54e98f66d29beea7c90fa08fa40649b91a63508c02235888e93a9a3d088c50a11c40cf03387ee54941b33bf81b1085c6ee19941ff013803501ec07a399861e18541f30f8878107bc1ee099a11507bc1ee83687d288d41ef1f9a10d079d97a24397c5077c4f604d80126e541db37285524a041d71678bd218f41bf21da80506eca4a2b589f647c405b1ff805906ce736146862218a9fe106bcd165b48b1a9f6850677941a300d8fd20028f824a5a4223d784c63d58f4624e803e0fe8572aa08196042904660a988a06881ae45597c5068c0363d7803e3f4a4223d18f560fe800a3e0929624e8572131aa820659046622982a61c988e13d810a3cb80c622ba6566b580ce49b830a41c98824568d3e06841af3d7800a00d8fd23e0929624e803e9088f463d583fa15c84c6aa0819613d904661c89ae496988a60a810a3cb988e9959ad61cd926e0c2907222c915a0c182f6068c2ea55e4197007801223e80c6063819265e890e65041930d0a951063c01ea7a41872218bd105fcb761dd417b23a97f1056c64216785f9049cc2e97e404f0138e7a21e804e00f83b203798ce1b884f20098672056a6be8348125056c04e63384f200986721b891460379076049c7320069845013e5a645186b2013914696982ca2f4887e0378126006804e451a5a60b285ee2f4895616e859e04b86d60e84127451a5a601382ca2f485ee1978fde21f82722668185013c86221f804e3f78a8e19c802a63387220378df2218a5a6197914609c89c6061829e9cf857e1c3404f037801a2a386fa45187aa049895603289be1178482095804e562412721f8861044d89661989825f1410f00e9046096410b1dc856503fcb3607783f9003c1ee00381f103ac86a))) (q (q (ReplayFast.packedGroup 6 0x2c405f00da40202e86c6239857a37c84fe00a802600886529f686ca2f4805e0b286ea9ce814614fa456a1e8411003c12e00d9e9205c80967c684b237c8152063824601d9f0215e80a219484fe7ac80228cb9f6239a80ba19686c61b29f527a8814e2039f66056909645381562259eca0b280b27d68f362bd83e62cfa8b2003415b7ac812e7d580369078ada2b58159053df1a7d288b617791524168e421a49f6502ec03615e85f901dc18e05c9f1a0259e920539f4a064807686f9eb101ddf663c6812e7d58dce37c89de01d82f21f880ba2f2819e0cca73e4309f6239a84a5064c172025869200d414f0638172025812e00d81922038686053419305c809619a9eb20638df27c6812e7d59e9200d9f662f280ba067a73e7d8868e2fd98321db87fe19440bb04b9f567d982460548df200d8ada47b908e7b282ca0a69f5a7a8868a02e81ea2bda73e7d8418f05c8096060c0e200d417b16e8bd105cc13a00d812e02c817200d817a05fc76e04cc036002a8f204c98cd05ec03617b86c20ab9f61053c14e02c41730538bd1056df5a053c2ca7b2412f04b814e029a559053c15a051814e9884083285801e020415b056803606181fd056c0364a385ed04bcdee04b8a09052e26e1869ff104bc14a37b809a29f8dfe00da7d29cf812d052cd5e1ba865e195814605380d9048c3aa1bf40c32ab807100dc03600240ab15685662d49c8200798b900dc0aa00da5a60ad914502ae1b600d409b959800900dc15a2a3814a90f814a01c815a00d80ea0488172293809900dc03603080aa049cb9a00240ab0568a8e37c816a05685ae2a3409b7a486127c6403702a870a05685f6049814a01c80360268a4a05ce02a184a2d105ac6ea398414b030814e051cd12002412702a815a2a385ae19340ab03082d60568a8e37c88e25b5814a02c80aa1a6a43e37f812631da44a05183aa19884a20d2817206b415b39e813a05680b237ba739056c13a39e80c20028b9a01ca73a9de8dee9db8f02048414f958800904fe5a6002413b37681d1030c10a095813a2a38e7a1ab80c200c846e9ce413b37ca73a39c800a02298cd04dcdc2035412b7b2a1ce293a1c5048d0927cc411f3cb804329a8f3e01040b32aa80b201c411b2a39d2209f8269043ca2601c410b042801203781a5042c01e004812a037958903fcc8201c40fb62f801e72140e31678bd1035d25e171803102fc47a293820d026c47a7cc8efa7d8408f221803101cc08e01c801e01498a1023d03e01c408b3d7804d01cd88201bc01a014c0de004403b38f8b86a7f4033004803a014900200c40673208b9a76f405300e801e0379a4500ed7f2037903e60040378be9f32292a2f5004c0120198c8e0c08035004c066004806e08b84da007800a00d810a014929696b84c66308bb2340807261e88fe04d888a3d7888621d85e25a69c7202f877a0e3880200e8eca4a3a51a06d98ba5f684922af845222ca18100ec2aa00e924626d881a142915e127847101ce5ae3e08fd234c8c8e94498f654e97da0aa92460dd80722898ebe3ac83260d385e22ef80be3158e5e03583be0f0822200e40735f698ba6518b52a35406f41180130198036014801271d989296b84c63239c8a01b8af28f9809a03f808e2228f5e94487a65df9c721c9837245783f651a964d01bc066004803696b989271d80520029c8201ba51294685fe1c9881a2439b963d7877901bcb523e098923f499a20fb806e4559b4d01bc4c6722929624e9892002953a1c9890e50c9b96222977d004c03601b80520048eca3a784c69468072022888a6e499426e284f615680e1022c03601b805200484460198c8e3e0a782208a73e4a586ee4a384c63b28fd2a5d808a1ff94ca06080fa621988a429988d03ec03601480124a5893a94684c601b8eca3f4a9763a7855a03e810e5dc40fb54280fa657410f13196aa038977903ec372542a3be04f40533f484be00b805212c803e2228f5e9258351004c06e00d8066004988633e92963e08c8e03e809a3ac8ebe2228f5e22188769e0968671c97f26198536a8589b6457957903ec03600498862dd982a01b8066206988a03ea51206886a21de40fb131988e3168f822dd8fd232997c5004c03601b801203f929624e8f8233f8fd215680fa71b82626d083ee06440ff0198c8e3e092962bc809a3ac8ebe02389b69e0853503ecb7603e806e00d806620680fe3d7838903fc01200d807265040fb00d929624e806632384c63e08cfe01b8e9e3f483ee54280e22359b4a22281920269c7d038ccfe4a5893a0fb83425428066323a6568a0926e0dd922663e808e6fa97422228099023c066323800a63d8876026818d01be5ae00d4067019806e71980361319c8a71d929624e800a624808e6e5890e0c887264c7a51272099a20269592325977d023d8921319c8a222977e12b888600e406f00d84c6a3f8066002828eaa0a9ca03e808e1f2888a04698f6944953a1248886350810e49c921a03f80e257e806e) (ReplayFast.packedGroup 6 0x1b9885019c1ce118a5d6aa8400b02f800a01c401b0068052019401b400903e0069871048c07a451411b0918235045c2461df410b0918489041c24608e41032e5810903cc48204240eb0008849038c00210340db0008649034c00217840cb28f8a0901ccab201c40bf2a8807102eca7e01c40b72a0807102cca6601c40a73918071028ce5201c40972a68071024ca7a01c408b28a8071007dc7a00798b101dc7465e0406b6fd801e61b406770c801e61f406325d85c1016c002176404f01c8b9a042404b3148c320918002012804e3ef805a3d1803e0c9404f01385f296983c2127404f95680a60eea53a969849d012cd7e0128e460349f1d012cc4e3118c3e30c800a00d804a0f080320c680860168891012cd9600d83c222187ba21f804a3cba4a23d681ee11a404b3658d923148c32012403712c8dfe0ec8011005c0020c9400f34c8f96315400b8948a8204199e20044003004800e000800a0058e7a17a8036aaca73a37a99d622181fd00dc0960038002002801639e85ea00d83da35540373208c8a2c4401700580a200d8a8d002c0020328fde02580160288a8e39e81c29ce4003005801202880362a38e7a9ce8dda025811a37b8002003810a37a8ffe13c816e0cd8d4a002873e7bd8066013888663a888a1b78aae52a886601c80f27a340370048df2025a73a3f6808a3ff401786d800f00480aa120806200d80a201d88622388a8e5b5800e02580de82aa5a601aa5620a7801501dc13a003406300385ae00d800e37680a20748a8d00dc096003803612c937a9298e4a37683aa950403700380aa0ad828200d870a3768b3a39da73900dc00e02a82b637680a29ce8e7a018400f02a80360ad82a60038d5e0278dee0e180923108a2a1bd8096048400f02a80360a9800a0ad80a22aa8072003860e02c80b612e807502dda722918a527c840b300280a2003860e2aa807219d80768baa2e62929f2901dc0a2025816239e924e13c80023ff937a929835e14a9d25003caaa01c807602c800e7cf40b32918a527ce40772aa80ba01c40032aa8072002800202d80762929f421889ef101dc82a8c440032aa8072002800201d8a521fd800d01dc80a00240032918a4e000403700d8011019c06601d8846806406780aa242189a2f500dc0b202880669db809604680aa06c80729db8a8e0b08d4a035891e1b9a8fe3c08ee600d9f45019c01201980ca028a77a02f80e9032cdf21c440bf002807290fa77a02f40bb8c69f42292a31102de266188a31902cc06600440a3028809a0b280ab4518011028c012061804d026e5a60044097344801101fcb8e01c407b1218109017c5e6017407718a862e888406b09a81f227080c9018e5a6018405f0178011018c0aa182405f3219dbe0178da236a8d922a382b667c8325017cda236a8d920368a8d016cf5e06240378c78a4e8c540175b18e1e379870d003e30e293a319002c036002812e003937e02c82ba075400f002812e00d800e00586ce016807e02c405b1b3858e17e4017003870a002812e04d80b1003c00a00d8016003817a0aca1d1003c12e002800e00d401704b803600580b205e800a00d82b240440170028dc200d400f37080b1002c05a04b800a890800e01a8016017a005005c00a016806a018800e005a066092810a01d803501ac132018800e005805a002a066092810a00d8e7a1db86b601e8031002c00a0058062003812e00d809a0428bd217b8096092819a16e8586196a06e01aa08d026c09a002803605f8031026c00a39e805a00d854617e86b601ec51221c400b0188016016800e00d811601e81f6092810a026854615a854e17e825205286ce1738e1ea46839a1078c8e3e2800a3fc9dbd026c06200380160168116092810a186812e8b48dd6500803606ea00601dc2ca88c4017018800e04b805a00d801601d865a1b2813e0a8810a2f4819a028861a052809a8b440a3066a24287b809b01a85ba094407700d8016018805a17b829a88c406304b80360189f9601d869e1b280b20a885ed01dc0360189f9604b807602ca0320a886963b9a03501dc00e0169fd67fc854e02d80360189f960059ffa04ba02a500870a80d8e0e1a3851644c907a05e82460a88102292a02d018c12e80a800e00d80620918bd201d807229385ba80c407700d80620918bd228f85ba00d805a7f580620918bd217b865a80c85461619ff29e9913647381d9018c036042813e0b29fbd016c18204f805a003812e80a80ba80c8a4e0498071016c05a003803601880761698bd202e8036003805a018807602685a637c816901dc12e00d80b237c80e209182a2821a08e81ba7d29cf814245ca075018c00e37c805a04b8036092810a028812a02c82ca01da73e85a80621a9868a8b7406309280626a8407700d810a04b807602c412b003824a042813e02ec03637c85a60498169028cdf29f48035025c10a17b824a1afa08501dc2ca04a405f292809a01c405b016803615e8df213f8022194812e01781be)) (q (ReplayFast.packedGroup 6 0x8801e05c800e02340170028016004402b004800a03c9145009c0120028d120498025005c102026400b0028015009c06a005400f084800d008c202003401f27c800d006d03e005c01200580de0154017004801604c801a4008c8a009914611f814a00880b62c1814200a9ace10e813e3018c1676f801e21f807e481803a00c402b43d801f003a3ca92c8026006914600581320528b06050847e02d90020088c8a0518fc676f83b2222807e04d81729a794661f887ee232401b02a800e00780164008132004804a01e814a3229dbe02f9a6205c813622380321d6888204f806e019801a01f8141007c0120038d1200d8016400813204b8c8a00980e291a9dbe3ff926694c814a3cb813610fa3ca2239466045807e0074027005812204c401700380aa0e79002051801296983b204d8bb2340801603c8102013812a05881428598abe08680620354017003801205183b204d8d02005813e00980be00d817207e98cd009c14600490020ec8136005813e3de805e00980322218172642a6621604027400814600483b204d80160178fc604f8f7a0dc8c622eca5a62d18d221d680ee50890c643480ba45f925642a878a4058a1e09d81723a781620718f5e72640170038c86344887e21d8f8a00c817203b81662b290ca005a3ca12a8fbd003c0ca01c400b003888e002401f0208eda05b8106820400f00480de00c800a32280021d78d122229a62969914600f81722d1800611f80ca40f813a0a5801a01f800e03e888203983c6427401b38f80f631789f24ada69609e87f2484914215d400f003801703180a202980cd003c016030400b01a800e38e8012000875e014903e3b983960078c86344a5a60ec800604e8026002801603080e600a802e3d7801a3ff402f04e801e000817205a835601088fe8498f2e8c181563b6402b00d80be633811e05c40270328e3e3ad80322218171006cfbe3f680d2165401763a808a3d78f46044400b03f807e002400f01a805a0048d2a000875e344803632180be969914600f817204298ce499802e37a80da3d18356165800e0118016009845a0068cf1009ea2202ca77a072401b3368b0a2ad401700b803600a8026027834602b400f02f803e34480366338f460059146042802e006a5a6321887e003839200c811602180ee0be87b64d287b101ac05205d405b004903e016803200080de01d83960078d120eca5a6221887e04e800605c81520d5806a0248d0223f83821e2a329016d03e00480de32180760e5801e03b8d120eca5a604e8c6202588763d7806a3ff94223f5801601690d23efa3f202989f209e409704e801e01d817205483563ad88fe7ac8096848400b0438009035c0be05c40cb00480de40f801d031cf46029801502ec3720b8402322580c9006c0220064047011801902dc89603140b3240801902bc85e006409f08a8019024c8969bc40870818019017c896056404b147801900dcfde006402f101801900ac8f2006402723b8019003c99200640070018bb600b8012a30800e00a804e02e809200d8bc230e80223ef8f5e05ca41a072400737b800e00b80ba02d809200d80060c7828a9c5805e166400700480de37b800e00a802e013807e34a80ba02c80b6024803600c802600680da451810a02180060358636061889e0c6845a45b8c567aa85960e98161001d14603680de37b8d2a12d859a14b8006056845a012408700480de00c802645180da37b800e00b804e34a80ba02c80b602480363aa887212d86c6021859a056804a0014027004800e00a802e013802345180ea042400f008802a00b8012013807e02c809200994be3b6800e38888d245a845a04240270278dee00b8012013811602e80b20248026221803d009c0da165876216640232ed802e004804e027807e02d863aa198022009811a03780823b6818d027c02e004804e038807e02e80b600d80d60278c3a2ed818a2a19aa605e409f0048d2a00d802e02d80ba035809202c808601380e202b807e02799d60208eda7d1a31e8c0a22e8c8875237287ea445814e0b9872a22583b626ea309027c02e004804e0368d1200a807e34a809200d8ff691a809e04285422a3840673940af151817d00ac01200b809291a803600a8bb637ba6b6220888a060aa22072402b004802e34a80b200d83ce0f788822228fa600a409f027a7ba057962100ac17234a80ae834aa220f78f221ef802aa19418f7449d660929d49062e86a2a341870f29eda0faa211060c88a05c417f05f9e5a77a856a73c417f021a8e905ec082798402f00b8011055c31e3f840cb055812900bc02e37b8e7d00bc02e37b83b2032411300f801501bc06e044417301b84f505bc06e126416b01b821d058c06e2f1415b01b8955055c06e27f415301ba9a5053c06e134414b01b91e9051c06e4e6414301b988904fc06e619413b01b98c504dc06e623413301b968504bc06e60a412b01b97c5038c06e1d7873a60a4047011a792038412701ea4c502fe0aa0064073) (ReplayFast.packedGroup 1 0x268002004800a01340030068012009801600a800296980de001829603ea78a0da813a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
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
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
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
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  intro h16 h56 h64 h78 h92 h94 h96 h102 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33063 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.sepC 62 (by decide)),(zp false [5,20,33] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨bk109.1.1.1.1.2,(zp true [14,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1336 92),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.2.1.1.1.1,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z164,(zb 14 4 (by decide)),(zp false [9,23,33] [] 0 0 (by decide)),Z164⟩,⟨Z933,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z933,Z933⟩,⟨Z1521,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1521,Z1521⟩,⟨bk45.2.1.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z330,(zb 33 5 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z330⟩,⟨Z1094,(zp true [7,25,26] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1771,(zp true [19,25,28] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2575,(zp false [18,20] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,22] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.2.1⟩,⟨Z1194,(zp true [11,22,25] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2020,(zp true [22,25,26] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨(R Z749 u16 16),(zp true [21,62] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1388 92),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z192,(zb 19 5 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z192⟩,⟨Z988,(zp true [47,62] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1574,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨(R Z2457 u16 16),(zp false [5,33] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z352,(zb 41 1 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z352⟩,⟨(R u118 Z1131 118),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1841,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1841,Z1841⟩,⟨(R Z2652 u60 60),(zp false [20,54] [40] 1 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z500,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z500⟩,⟨(R u56 Z1214 56),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2048,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z2048,Z2048⟩,⟨(R (R Z2972 u60 60) u62 62),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 2 (by decide)),(zp false [6,23,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z812,(zp true [25,38] [16] 1 0 (by decide)),Z812,Z812⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z247,(zb 24 3 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z247⟩,⟨Z1019,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1591,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,23] [46] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z381,(zb 48 0 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z381⟩,⟨Z1158,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1876,(zp true [21,25,26] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1253 u96 96) u120 120),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2066 56),(zp true [25,28,62] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [3,39,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 5 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨Z883,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z883,Z883⟩,⟨Z1487,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨bk109.1.2.2.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zb 29 3 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z299 u78 78) u102 102)⟩,⟨(R u92 Z1035 92),(zp true [7,19,41] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1622 u96 96),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z397,(zb 57 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z397⟩,⟨Z1178,(zp true [11,14,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨bk45.1.1.2.2.2.1,(zp true [21,28,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2831,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2831,Z2831⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1305,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [25,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3105,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R Z665 u78 78),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1347 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.1.2.1.2.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z178,(zb 17 2 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),Z178⟩,⟨Z958,(zp true [35,62] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1527,(zp true [14,21,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [3,54] [40] 1 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩⟩,⟨⟨Z334,(zb 35 5 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z334⟩,⟨Z1098,(zp true [7,25,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R Z1780 u102 102),(zp true [19,25,41] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,33] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z471,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(zp false [23,33,51] [] 0 0 (by decide)),Z471⟩,⟨Z1198,(zp true [11,22,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2026,(zp true [22,25,47] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2893,(zp false [3,18,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 1 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨Z753,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z753,Z753⟩,⟨(R u92 Z1392 92),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.1.2.1.2,(zp true [28,41,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 20 3 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk1.2.2.1.1.2.2⟩,⟨Z993,(zp true [7,11,28] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1578,(zp true [14,25,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2483,(zp false [6,17] [40] 1 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z357,(zb 41 5 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z357⟩,⟨(R u118 Z1140 118),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1856,(zp true [19,41,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u124 Z2668 124),(zp false [23,33] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,47] [16] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1218,(zp true [11,26,47] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R u56 Z2052 56),(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2979 126),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 1 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R (R Z826 u78 78) u96 96),(zp true [25,47] [32] 0 1 (by decide)),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R u92 Z1460 92) u96 96),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z261,(zb 25 2 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z261⟩,⟨(R u92 Z1023 92),(zp true [7,14,21] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1610,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1610,Z1610⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z385,(zb 51 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z385⟩,⟨Z1162,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1880,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1880,Z1880⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1276,(zp true [11,35,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2082,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z2082,Z2082⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 3 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z905,(zp true [28,47] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1504,(zp true [14,19,22] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk109.2.1.1.2.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z310,(zb 31 0 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z310⟩,⟨Z1064,(zp true [7,21,25] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u64 Z1634 64),(zp true [14,47,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z401,(m.conC 0 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z401⟩,⟨Z1182,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1182,Z1182⟩,⟨Z1950,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨(R Z2835 u120 120),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [14,22] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1313,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2177,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z2177,Z2177⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [5,17,23] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 62 1 [58,54,30] (by decide)),(zp false [5,23,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z693 u16 16),(zp true [21,25] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1360,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z184,(zb 18 0 (by decide)),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z184⟩,⟨Z967,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z967,Z967⟩,⟨Z1536,(zp true [14,22,35] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,17] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z343,(zb 37 4 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),Z343⟩,⟨Z1106,(zp true [7,26,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,26,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z478,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(zp false [23,54,57] [] 0 0 (by decide)),Z478⟩,⟨Z1202,(zp true [11,25,28] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2034,(zp true [22,26,47] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 4 (by decide)),(zp false [6,17,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z767,(zp true [22,47] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1400,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk43.2.1.2.1.1,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 22 4 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1001,(zp true [7,11,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1582,(zp true [14,26,35] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z365,(zb 44 1 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),Z365⟩,⟨Z1150,(zp true [7,35,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1863,(zp true [21,22,26] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2677 u120 120),(zp false [23,54] [40] 1 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [11,62] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1222,(zp true [11,28,41] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R u56 Z2057 56),(zp true [22,47,62] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2986 124),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 7 1 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1471,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(zp true [35,38,47] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z268,(zb 26 1 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z268⟩,⟨Z1027,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨Z1614,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1614,Z1614⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z389,(zb 55 0 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z389⟩,⟨Z1166,(zp true [11,14,21] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1884,(zp true [21,25,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2795 56),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1284,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1284,Z1284⟩,⟨(R Z2097 u102 102),(zp true [25,35,47] [] 0 0 (by decide)),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u124 Z3080 124),(zp false [5,9,23] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z139,(zb 13 2 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),Z139⟩,⟨Z920,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z920,Z920⟩,⟨Z1510,(zp true [14,19,38] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 31 4 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z320⟩,⟨Z1070,(zp true [7,21,62] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,21,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z405,(m.conC 6 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),Z405⟩,⟨Z1186,(zp true [11,21,25] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1965,(zp true [21,35,41] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2839,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1317,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2201,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z2201,Z2201⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z724,(zp true [21,28] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1382 u28 28),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z188,(zb 18 4 (by decide)),(zp false [9,39,51] [] 0 0 (by decide)),Z188⟩,⟨Z983,(zp true [41,47] [16] 1 0 (by decide)),Z983,Z983⟩,⟨(R Z1544 u62 62),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,23] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z348,(zb 38 3 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z348⟩,⟨Z1122,(zp true [7,28,41] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z484,(zp true [11,25] [16] 1 0 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z484⟩,⟨Z1209,(zp true [11,25,38] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2043,(zp true [22,28,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2966,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2966,Z2966⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 0 (by decide)),(zp false [6,18,30] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z775,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z775,Z775⟩,⟨(R u92 Z1442 92),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 23 2 (by decide)),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨(R Z1011 u28 28),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1587,(zp true [14,26,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 47 1 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1154,(zp true [7,41,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1870,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1870,Z1870⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1239,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1239,Z1239⟩,⟨Z2062,(zp true [25,26,62] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u126 Z2991 126),(zp false [3,30,54] [] 0 0 (by decide)),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 9 0 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [26,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1475,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1475,Z1475⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zb 28 1 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R (R Z295 u78 78) u102 102)⟩,⟨Z1031,(zp true [7,19,21] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1618,(zp true [14,35,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z393,(zb 55 5 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z393⟩,⟨Z1173,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1173,Z1173⟩,⟨Z1888,(zp true [21,26,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2827,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1299,(zp true [11,41,47] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [5,9,39] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨Z159,(zb 14 0 (by decide)),(zp false [9,18,39] [] 0 0 (by decide)),Z159⟩,⟨Z926,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z926,Z926⟩,⟨(R Z1516 u94 94),(zp true [14,21,25] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2328 109),(zp false [3,23] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z325,(zb 33 1 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),Z325⟩,⟨Z1089,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z1089,Z1089⟩,⟨Z1742,(zp true [19,22,28] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [17,24] [40] 1 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1190,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1190,Z1190⟩,⟨Z1996,(zp true [21,38,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [14,41] [16] 1 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1327,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1327,Z1327⟩,⟨Z2205,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z2205,Z2205⟩,⟨bk109.2.2.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u64 (zu 62 0 [63,60,54] (by decide)) 64),(zp false [5,20,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨bk109.1.1.1.1.1,(zp true [19,25] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1337 92),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z165,(zb 14 5 (by decide)),(zp false [9,23,54] [] 0 0 (by decide)),Z165⟩,⟨Z934,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z934,Z934⟩,⟨Z1522,(zp true [14,21,38] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z331,(zb 35 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z331⟩,⟨Z1095,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨Z1772,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z455,(zp true [7,25] [16] 1 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z455⟩,⟨Z1195,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1195,Z1195⟩,⟨Z2021,(zp true [22,25,28] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2859 56),(zp false [3,18,30] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(zp false [6,9,23] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z750,(zp true [22,25] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u92 Z1389 92),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 20 0 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z193⟩,⟨Z989,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1575,(zp true [14,25,35] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2476,(zp false [5,51] [40] 1 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z353,(zb 41 2 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z353⟩,⟨Z1133,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨Z1849,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨(R u124 Z2662 124),(zp false [20,57] [40] 1 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z501,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z501⟩,⟨Z1215,(zp true [11,26,35] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2049,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨(R u126 (R u124 Z2973 124) 126),(zp false [3,23,54] [] 0 0 (by decide)),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 5 3 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z821,(zp true [25,38] [32] 0 1 (by decide)),Z821,Z821⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩⟩,⟨⟨Z249,(zb 24 5 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z249⟩,⟨(R u92 Z1020 92),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1592,(zp true [14,28,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z382,(zb 48 2 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z382⟩,⟨Z1159,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1159,Z1159⟩,⟨Z1877,(zp true [21,25,28] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1254,(zp true [11,35,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2068 56),(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [3,51,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 0 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.1⟩,⟨Z894,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z894,Z894⟩,⟨Z1488,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk109.2.1.1.1.1,(zp true [38,41,47] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z300,(zb 29 4 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z300⟩,⟨Z1038,(zp true [7,19,47] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨(R Z1623 u96 96),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z398,(zb 57 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z398⟩,⟨Z1179,(zp true [11,19,21] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,28,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2832,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2832,Z2832⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1306,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1306,Z1306⟩,⟨Z2155,(zp true [25,41,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [5,23,30] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z679,(zp true [19,47] [16] 1 0 (by decide)),Z679,Z679⟩,⟨(R u92 Z1348 92),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.1.2.1.2.2.1,(zp true [26,41,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z179,(zb 17 3 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z179⟩,⟨Z959,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z959,Z959⟩,⟨Z1530,(zp true [14,22,25] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [5,9] [40] 1 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨Z335,(zb 37 0 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z335⟩,⟨Z1100,(zp true [7,25,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1781,(zp true [19,25,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z472,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(zp false [23,33,54] [] 0 0 (by decide)),Z472⟩,⟨Z1199,(zp true [11,22,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2028,(zp true [22,25,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨bk49.2.2.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.2.1.1.1⟩,⟨Z755,(zp true [22,35] [32] 0 1 (by decide)),Z755,Z755⟩,⟨(R u92 Z1394 92),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2241 107),(zp true [28,41,62] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 4 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.2.2⟩,⟨Z995,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z995,Z995⟩,⟨Z1579,(zp true [14,25,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R Z2484 u128 128),(zp false [6,20] [40] 1 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z359,(zb 42 0 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z359⟩,⟨(R Z1142 u94 94),(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1858,(zp true [19,41,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u124 Z2669 124),(zp false [23,39] [40] 1 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,47] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u56 Z1219 56),(zp true [11,26,62] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2053,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z2053,Z2053⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 6 2 (by decide)),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.1⟩,⟨(R (R Z827 u78 78) u96 96),(zp true [25,62] [16] 1 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1466,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1466,Z1466⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩⟩,⟨⟨Z262,(zb 25 4 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z262⟩,⟨(R u92 Z1024 92),(zp true [7,14,22] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1611,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1611,Z1611⟩,⟨bk113.1.1.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z386,(zb 51 1 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z386⟩,⟨Z1163,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z1881,(zp true [21,25,38] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [3,5,33] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1278,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1278,Z1278⟩,⟨Z2084,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z2084,Z2084⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 5 (by decide)),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z906,(zp true [28,62] [16] 0 0 (by decide)),Z906,Z906⟩,⟨Z1506,(zp true [14,19,25] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.1.1.2,(zp false [3,5] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z315,(zb 31 1 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z315⟩,⟨Z1065,(zp true [7,21,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u64 Z1640 64),(zp true [19,21,25] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z402,(m.conC 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z402⟩,⟨Z1183,(zp true [11,19,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1956,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨(R Z2836 u120 120),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [14,25] [16] 1 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1314,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2178,(zp true [26,28,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R Z694 u16 16),(zp true [21,26] [16] 1 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1371,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 18 1 (by decide)),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z185⟩,⟨Z968,(zp true [38,41] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1540,(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),Z1540,Z1540⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z345,(zb 38 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z345⟩,⟨Z1107,(zp true [7,26,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z480,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z480⟩,⟨Z1203,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨Z2035,(zp true [22,26,62] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 5 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z772,(zp true [22,47] [32] 0 1 (by decide)),Z772,Z772⟩,⟨Z1403,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1403,Z1403⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 22 5 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.1⟩,⟨Z1002,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1584,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨bk49.1.1.1.2.1,(zp false [6,54] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z366,(zb 44 5 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z366⟩,⟨Z1151,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z1151,Z1151⟩,⟨Z1864,(zp true [21,22,28] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2681,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z512,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1228,(zp true [11,28,47] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u56 Z2059 56),(zp true [25,26,28] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2987 124),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 2 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1472,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1472,Z1472⟩,⟨bk45.1.2.2.1.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z276,(zb 26 2 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z276⟩,⟨Z1028,(zp true [7,14,41] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1615,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z390,(zb 55 3 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),Z390⟩,⟨Z1167,(zp true [11,14,25] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1885,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨(R u56 Z2796 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1287,(zp true [11,38,41] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R (R Z2098 u102 102) u120 120),(zp true [25,35,62] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [5,9,24] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨Z141,(zb 13 3 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),Z141⟩,⟨Z921,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),Z921,Z921⟩,⟨(R Z1513 u94 94),(zp true [14,19,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [3,17] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z321,(zb 31 5 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z321⟩,⟨Z1072,(zp true [7,22,25] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,21,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z406,(zb 62 1 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z406⟩,⟨Z1187,(zp true [11,21,26] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R Z1966 u54 54),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [3,17,30] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z613,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z613,Z613⟩,⟨Z1324,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2202,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z2202,Z2202⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R Z746 u16 16),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1383 u28 28),(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.2.1.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zb 18 5 (by decide)),(zp false [9,39,54] [] 0 0 (by decide)),Z189⟩,⟨Z984,(zp true [41,47] [32] 0 1 (by decide)),Z984,Z984⟩,⟨(R Z1545 u62 62),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,24] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z349,(zb 38 4 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z349⟩,⟨Z1124,(zp true [7,28,47] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2626,(zp false [20,33] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z485,(zp true [11,25] [32] 0 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z485⟩,⟨(R u56 Z1210 56),(zp true [11,25,41] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2044,(zp true [22,28,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R (R Z2968 u60 60) u62 62),(zp false [3,23,30] [] 0 0 (by decide)),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 3 3 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z776,(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),Z776,Z776⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 24 0 (by decide)),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk65.2.1.2.2.2.2⟩,⟨(R Z1015 u28 28),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1588,(zp true [14,26,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 47 2 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1155,(zp true [7,47,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1873,(zp true [21,22,41] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1249 u96 96) u120 120),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u56 Z2063 56),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2999,(zp false [3,33,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 2 (by decide)),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1477,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z296 u102 102),(zb 28 4 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R Z296 u102 102)⟩,⟨(R u92 Z1032 92),(zp true [7,19,25] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1619 u96 96),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z394,(zb 57 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z394⟩,⟨Z1175,(zp true [11,14,38] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1889,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1889,Z1889⟩,⟨Z2828,(zp false [3,9,33] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1301,(zp true [11,41,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [25,38,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨Z160,(zb 14 1 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z160⟩,⟨Z930,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z930,Z930⟩,⟨(R Z1517 u94 94),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z326,(zb 33 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z326⟩,⟨Z1090,(zp true [7,22,41] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1754,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨Z1191,(zp true [11,21,41] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2006,(zp true [21,41,47] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [3,17,54] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1330 u28 28),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2206,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨(R u126 (R u118 Z3189 118) 126),(zp false [5,20,23] [] 0 0 (by decide)),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R u64 (zu 62 0 [63,60,30] (by decide)) 64),(zp false [5,20,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨bk109.1.1.1.2.2.2,(zp true [19,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1341,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨bk43.1.2.2.1.2.1,(zp true [26,38,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z172,(zb 17 0 (by decide)),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z172⟩,⟨Z941,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z941,Z941⟩,⟨Z1524,(zp true [14,21,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk45.2.1.2.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z332,(zb 35 2 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),Z332⟩,⟨Z1096,(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨(R Z1778 u102 102),(R (zp true [19,25,37] [] 0 0 (by decide)) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z459,(zp true [7,25] [32] 0 1 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z459⟩,⟨Z1196,(zp true [11,22,35] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2023,(R (zp true [22,25,31] [] 0 0 (by decide)) u96 96),Z2023,Z2023⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 0 (by decide)),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z751,(zp true [22,28] [32] 0 1 (by decide)),Z751,Z751⟩,⟨(R u92 Z1390 92),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z194,(zb 20 1 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z194⟩,⟨Z990,(zp true [7,11,22] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1576,(zp true [14,25,38] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨Z2479,(zp false [5,54] [40] 1 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z354,(zb 41 3 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z354⟩,⟨(R u118 Z1134 118),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1850,(zp true [19,35,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u124 Z2663 124),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z505,(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z505⟩,⟨(R u56 Z1216 56),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2050,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z2050,Z2050⟩,⟨(R u124 Z2976 124),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 4 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R (R Z824 u78 78) u96 96),(zp true [25,41] [32] 0 1 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z256,(zb 25 0 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z256⟩,⟨Z1021,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1594,(zp true [14,28,47] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z383,(zb 48 4 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),Z383⟩,⟨Z1160,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1878,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1878,Z1878⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1255,(zp true [11,35,41] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u56 Z2069 56),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 1 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨Z898,(zp true [28,41] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1489,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk109.1.2.2.1.2,(zp true [38,41,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z308,(zb 30 0 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z308⟩,⟨Z1042,(zp true [7,19,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1627,(zp true [14,41,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z399,(m.conC 2 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),Z399⟩,⟨Z1180,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1180,Z1180⟩,⟨bk109.1.2.1.1.1,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2833,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z602,(zp true [14,21] [16] 1 0 (by decide)),Z602,Z602⟩,⟨Z1307,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2175,(zp true [25,47,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zu 62 1 [60,58,30] (by decide)),(zp false [5,23,33] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z688,(zp true [19,47] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1353,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk43.2.1.1.2.1.2,(zp true [26,47,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z180,(zb 17 4 (by decide)),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z180⟩,⟨Z960,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z960,Z960⟩,⟨Z1531,(zp true [14,22,28] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z336,(zb 37 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z336⟩,⟨Z1101,(zp true [7,25,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R Z1782 u102 102),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z475,(zp true [7,47] [16] 1 0 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z475⟩,⟨Z1200,(zp true [11,22,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2029,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z2029,Z2029⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 3 (by decide)),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z756,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z756,Z756⟩,⟨(R u92 Z1395 92),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.2.1.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 22 0 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.2⟩,⟨Z996,(zp true [7,11,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1580,(zp true [14,26,28] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R Z2485 u128 128),(zp false [6,24] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z360,(zb 42 5 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),Z360⟩,⟨Z1148,(zp true [7,35,38] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1859,(zp true [19,47,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2670,(zp false [23,51] [40] 1 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z509,(zp true [11,47] [32] 0 0 (by decide)),Z509,Z509⟩,⟨(R u56 Z1220 56),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2054,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z2054,Z2054⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 6 4 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R Z828 u96 96),(zp true [25,62] [32] 0 1 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1467,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z263,(zb 25 5 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z263⟩,⟨Z1025,(zp true [7,14,25] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1612,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1612,Z1612⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z387,(zb 51 5 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z387⟩,⟨Z1164,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z1882,(zp true [21,25,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R (R u118 (R Z2783 u102 102) 118) u120 120),(zp false [3,5,39] [] 0 0 (by decide)),(R (R u118 (R Z2783 u102 102) 118) u120 120),(R (R u118 (R Z2783 u102 102) 118) u120 120)⟩⟩,⟨⟨Z559,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z559,Z559⟩,⟨Z1279,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1279,Z1279⟩,⟨Z2093,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 13 0 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z907,(zp true [28,62] [16] 1 0 (by decide)),Z907,Z907⟩,⟨Z1507,(zp true [14,19,28] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,5] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z318,(zb 31 2 (by decide)),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z318⟩,⟨Z1067,(zp true [7,21,28] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z403,(m.conC 7 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z403⟩,⟨Z1184,(zp true [11,19,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1961,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1961,Z1961⟩,⟨(R Z2837 u120 120),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u92 Z608 92),(zp true [14,28] [16] 1 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1315,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2180,(zp true [26,28,47] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [5,17,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R Z695 u16 16),(zp true [21,26] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1378,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1378,Z1378⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z186,(zb 18 2 (by decide)),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z186⟩,⟨Z969,(zp true [38,47] [32] 0 1 (by decide)),Z969,Z969⟩,⟨(R Z1541 u62 62),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,20] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z346,(zb 38 1 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z346⟩,⟨Z1109,(zp true [7,26,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,28,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z481,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z481⟩,⟨Z1207,(zp true [11,25,35] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2038,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z2038,Z2038⟩,⟨Z2942,(zp false [3,20,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 5 (by decide)),(zp false [6,18,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z773,(zp true [22,62] [32] 0 1 (by decide)),Z773,Z773⟩,⟨Z1412,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 23 0 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1005,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1585,(zp true [14,26,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z369,(m.conC 4 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z369⟩,⟨Z1152,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),Z1152,Z1152⟩,⟨Z1866,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1230,(zp true [11,28,62] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2060,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z2060,Z2060⟩,⟨(R u124 Z2988 124),(zp false [3,30,39] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 3 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1473,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1473,Z1473⟩,⟨bk45.1.2.1.2.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z285,(zb 26 4 (by decide)),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z285⟩,⟨(R u92 Z1029 92),(zp true [7,14,47] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1616,(zp true [14,35,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z391,(m.conC 9 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z391⟩,⟨Z1170,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1170,Z1170⟩,⟨Z1886,(zp true [21,26,38] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2797 56),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1290,(zp true [11,38,47] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨(R (R Z2099 u102 102) u120 120),(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨Z151,(zb 13 4 (by decide)),(zp false [9,18,24] [] 0 0 (by decide)),Z151⟩,⟨Z922,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),Z922,Z922⟩,⟨(R Z1514 u94 94),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.1.1.2,(zp false [3,18] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z323,(m.conC 11 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),Z323⟩,⟨Z1076,(zp true [7,22,26] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,21,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [17,23] [40] 1 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 62 5 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),bk1.2.2.2.2.2.1⟩,⟨Z1188,(zp true [11,21,28] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R Z1967 u54 54),(zp true [21,35,62] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2846 56),(zp false [3,17,33] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z618,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z618,Z618⟩,⟨Z1325,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2203,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z2203,Z2203⟩,⟨bk109.2.2.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(zp false [5,30,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z747 u16 16),(zp true [21,47] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1385 u28 28),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(zp true [28,35,47] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z190,(zb 19 2 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z190⟩,⟨Z985,(zp true [41,62] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1572,(zp true [14,25,26] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨Z2435,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z350,(zb 38 5 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z350⟩,⟨(R u118 Z1125 118),(zp true [7,28,62] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1833,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨Z2628,(zp false [20,39] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z489,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z489⟩,⟨(R u56 Z1211 56),(zp true [11,25,47] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2046,(zp true [22,28,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2970 u60 60),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 4 (by decide)),(zp false [6,20,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z808,(zp true [25,35] [32] 0 1 (by decide)),Z808,Z808⟩,⟨(R u92 Z1447 92),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 24 1 (by decide)),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1016,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1016,Z1016⟩,⟨Z1589,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(zp false [9,20] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z379 u16 16),(zb 47 3 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z379 u16 16)⟩,⟨Z1156,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1874,(zp true [21,22,47] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1251 u96 96) u120 120),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2064,(zp true [25,28,41] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 3 (by decide)),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1479,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1479,Z1479⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zb 29 0 (by decide)),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R (R Z297 u78 78) u102 102)⟩,⟨(R u92 Z1033 92),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1620 u96 96),(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2521 113),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z395,(zb 57 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z395⟩,⟨Z1176,(zp true [11,14,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1890,(zp true [21,28,35] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2829,(zp false [3,9,39] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z592,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1302,(zp true [11,47,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [25,38,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨Z161,(zb 14 2 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z931,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z931,Z931⟩,⟨Z1518,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1518,Z1518⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z328,(zb 33 3 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),Z328⟩,⟨Z1091,(zp true [7,22,47] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1755,(zp true [19,22,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.2⟩,⟨Z1192,(zp true [11,21,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2017,(zp true [21,41,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2850 56),(zp false [3,18,20] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1331 u28 28),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨bk43.1.2.2.2.2.2,(zp true [26,35,47] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u126 (R u118 Z3201 118) 126),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (zu 62 0 [63,58,30] (by decide)) 64),(zp false [5,20,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨bk109.1.1.1.2.2.1,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1342,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨bk43.1.2.2.1.2.2,(zp true [26,38,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩⟩,⟨⟨Z177,(zb 17 1 (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),Z177⟩,⟨Z957,(zp true [35,47] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1525,(zp true [14,21,47] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.2.2.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z333,(zb 35 3 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z333⟩,⟨Z1097,(zp true [7,25,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R Z1779 u102 102),(zp true [19,25,38] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z466,(zp true [7,26] [16] 1 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z466⟩,⟨Z1197,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1197,Z1197⟩,⟨Z2025,(zp true [22,25,41] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 (R Z2863 u54 54) 56),(zp false [3,18,51] [] 0 0 (by decide)),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 0 (by decide)),(zp false [6,9,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z752,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),Z752,Z752⟩,⟨(R u92 Z1391 92),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.1.2.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 20 2 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.2⟩,⟨Z992,(zp true [7,11,25] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1577,(zp true [14,25,41] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R Z2482 u128 128),(zp false [5,57] [40] 1 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z356,(zb 41 4 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z356⟩,⟨(R u118 Z1137 118),(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1853,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨Z2664,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z506 u78 78)⟩,⟨(R u56 Z1217 56),(zp true [11,26,41] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2051,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z2051,Z2051⟩,⟨(R u126 Z2978 126),(zp false [3,24,39] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 0 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R Z825 u78 78),(zp true [25,47] [16] 1 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩⟩,⟨⟨Z258,(zb 25 1 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z258⟩,⟨Z1022,(zp true [7,14,19] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1609,(zp true [14,28,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z384,(zb 48 5 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),Z384⟩,⟨Z1161,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z1161,Z1161⟩,⟨Z1879,(zp true [21,25,35] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1275,(zp true [11,35,47] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2080,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z2080,Z2080⟩,⟨bk107.2.2.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 11 2 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z904,(zp true [28,47] [16] 1 0 (by decide)),Z904,Z904⟩,⟨Z1503,(zp true [14,19,21] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.1.2.1,(zp true [38,47,62] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z309,(m.conC 5 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z309⟩,⟨Z1063,(zp true [7,21,22] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u64 Z1629 64),(zp true [14,41,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z400,(m.conC 8 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z400⟩,⟨Z1181,(zp true [11,19,35] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R Z1939 u102 102),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2834 u120 120),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u92 Z603 92),(zp true [14,21] [32] 0 1 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1312,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z1312,Z1312⟩,⟨Z2176,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨bk45.2.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 62 1 [60,54,30] (by decide)),(zp false [5,23,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),(zp true [21,25] [16] 1 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1358 u94 94),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2225 43),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z183,(zb 17 5 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z183⟩,⟨Z962,(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),Z962,Z962⟩,⟨Z1533,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1533,Z1533⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,17] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z340,(zb 37 3 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z340⟩,⟨Z1103,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨Z1784,(zp true [19,26,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z477,(zp true [7,47] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z477⟩,⟨Z1201,(zp true [11,25,26] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2032,(zp true [22,26,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 0 4 (by decide)),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z35⟩,⟨Z758,(zp true [22,41] [32] 0 1 (by decide)),Z758,Z758⟩,⟨Z1397,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 22 3 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.1⟩,⟨Z999,(zp true [7,11,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1581,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1581,Z1581⟩,⟨(R Z2486 u128 128),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z363,(zb 44 0 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),Z363⟩,⟨Z1149,(zp true [7,35,47] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1862,(zp true [21,22,25] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u124 Z2674 124),(zp false [23,51] [46] 0 1 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,47] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u56 Z1221 56),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2055 56),(zp true [22,41,47] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 7 0 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨(R (R Z829 u78 78) u96 96),(zp true [26,28] [32] 0 1 (by decide)),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1468,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z267,(zb 26 0 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z267⟩,⟨(R u92 Z1026 92),(zp true [7,14,26] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1613,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1613,Z1613⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z388,(m.conC 3 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z388⟩,⟨Z1165,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z1883,(zp true [21,25,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2787,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨Z565,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z565,Z565⟩,⟨Z1281,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1281,Z1281⟩,⟨(R (R Z2096 u102 102) u120 120),(zp true [25,35,41] [] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 13 1 (by decide)),(zp false [9,17,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z908,(zp true [28,62] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1509,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1509,Z1509⟩,⟨bk109.1.2.2.1.1,(zp false [3,9] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z319,(zb 31 3 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z319⟩,⟨Z1068,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z404,(zb 62 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z404⟩,⟨Z1185,(zp true [11,21,22] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R Z1964 u54 54),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z2838 u120 120),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u92 Z610 92),(zp true [14,28] [32] 0 1 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1316,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2199,(zp true [26,28,62] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [5,17,33] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R Z697 u16 16),(zp true [21,28] [16] 1 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1381 u28 28),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.2.1.1.1.1,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z187,(zb 18 3 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),Z187⟩,⟨Z980,(zp true [38,62] [32] 0 1 (by decide)),Z980,Z980⟩,⟨(R Z1543 u62 62),(zp true [14,22,41] [] 0 0 (by decide)),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,23] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z347,(zb 38 2 (by decide)),(zp false [17,23,54] [] 0 0 (by decide)),Z347⟩,⟨Z1112,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1112,Z1112⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,28,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z483,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z483⟩,⟨(R u56 Z1208 56),(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2041,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z2041,Z2041⟩,⟨Z2946,(zp false [3,20,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 11 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z774,(zp true [25,28] [16] 1 0 (by decide)),Z774,Z774⟩,⟨(R u92 Z1441 92),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 23 1 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z1008,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1586,(zp true [14,26,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z372,(zb 47 0 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z372⟩,⟨Z1153,(zp true [7,41,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1869,(zp true [21,22,35] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1233,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1233,Z1233⟩,⟨(R u56 Z2061 56),(zp true [25,26,47] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z2989 126),(zp false [3,30,51] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z88,(zb 7 5 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z88⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [26,41] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1474,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z1474,Z1474⟩,⟨bk45.1.2.1.2.1,(zp true [35,47,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 28 0 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z294 u78 78)⟩,⟨(R u92 Z1030 92),(zp true [7,14,62] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1617,(zp true [14,35,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z392,(zb 55 4 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),Z392⟩,⟨Z1172,(zp true [11,14,35] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1887,(zp true [21,26,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2807,(zp false [3,9,23] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1293,(zp true [11,38,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R (R Z2101 u102 102) u120 120),(R (zp true [25,37,47] [] 0 0 (by decide)) u102 102),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u124 Z3092 124),(zp false [5,9,33] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z158,(zb 13 5 (by decide)),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z158⟩,⟨Z923,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z923,Z923⟩,⟨(R Z1515 u94 94),(zp true [14,21,22] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z324,(zb 33 0 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z324⟩,⟨Z1083,(zp true [7,22,28] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1731,(zp true [19,22,25] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [17,23] [46] 0 1 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.2.2⟩,⟨Z1189,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1189,Z1189⟩,⟨(R Z1969 u54 54),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u56 Z2847 56),(zp false [3,17,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1326,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2204,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(zp false [5,33,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z748 u16 16),(zp true [21,62] [16] 1 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1387 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.1.2.2.1.1,(zp true [28,35,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z191,(zb 19 3 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z191⟩,⟨Z986,(zp true [47,62] [16] 1 0 (by decide)),Z986,Z986⟩,⟨Z1573,(zp true [14,25,28] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u64 Z2452 64),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z351,(zb 41 0 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z351⟩,⟨(R u118 Z1128 118),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1837,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨(R u56 Z2647 56),(zp false [20,51] [40] 1 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z495,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z495⟩,⟨Z1213,(zp true [11,25,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2047,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z2047,Z2047⟩,⟨(R Z2971 u62 62),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 5 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z810,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z810,Z810⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨bk107.2.1.2.1.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z244,(zb 24 2 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z244⟩,⟨(R u92 Z1017 92),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1590,(zp true [14,28,35] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(zp false [9,23] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z380,(m.conC 10 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),Z380⟩,⟨Z1157,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z1875,(zp true [21,22,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1252 u96 96) u120 120),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u56 Z2065 56),(zp true [25,28,47] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [3,39,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 4 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [26,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1484,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1484,Z1484⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 29 2 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R (R Z298 u78 78) u102 102)⟩,⟨Z1034,(zp true [7,19,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R Z1621 u96 96),(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2522,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z396,(zb 57 3 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z396⟩,⟨Z1177,(zp true [11,14,47] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨bk45.1.1.2.2.1,(zp true [21,28,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2830,(zp false [3,9,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1304,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [25,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨Z162,(zb 14 3 (by decide)),(zp false [9,23,30] [] 0 0 (by decide)),Z162⟩,⟨Z932,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z932,Z932⟩,⟨Z1520,(zp true [14,21,35] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z329,(zb 33 4 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z329⟩,⟨Z1093,(zp true [7,22,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1756,(zp true [19,22,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,19] [16] 1 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨Z1193,(zp true [11,21,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2018,(zp true [21,47,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [3,18,23] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1335 92),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.1.2.2.2.1.2,(zp true [26,35,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(zp false [5,20,30] [] 0 0 (by decide)),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
