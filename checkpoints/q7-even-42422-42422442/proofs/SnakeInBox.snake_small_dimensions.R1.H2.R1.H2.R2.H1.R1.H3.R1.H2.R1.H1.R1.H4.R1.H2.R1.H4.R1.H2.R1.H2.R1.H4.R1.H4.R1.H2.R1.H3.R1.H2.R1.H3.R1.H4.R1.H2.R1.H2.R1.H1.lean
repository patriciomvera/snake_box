import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s35895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 6936723446222775697420) (lf 57349)) (node (lf 12550627467) (lf 1008913531129298998) (lf 7674728343549600366652) (lf 12550627467)) (node (lf 11437512784544503578646) (lf 7600959365160463040542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 1080973870188331080) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110511187370119) (lf 3227943) (lf 7010501419716539875348) (lf 110511187370119)) (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 1008919572671741992) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 950356288330924052) (lf 2056347) (lf 2056347))) (node (node (lf 96217938911371) (lf 3457359) (lf 1098976176351641650) (lf 96217938911371)) (node (lf 103915460059277) (lf 8855391997673941401616) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754491495030974873608) (lf 927837185984954414) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911047) (lf 1044951123838697520) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074117) (lf 711647910458277904) (lf 7674638259462424887334) (lf 46730922074117)) (node (lf 35737416622121) (lf 8855337958876459368472) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 918834387998048310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 8560036922513145774088) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597579) (lf 211113749512256) (lf 7010564465713276665868) (lf 1597579)) (node (lf 1302559) (lf 116561319460928) (lf 1302559) (lf 1302559)) (node (lf 1491096) (lf 8855446048566051340318) (lf 1491096) (lf 1491096)) (node (lf 1827033) (lf 1008922873220038740) (lf 1827033) (lf 1827033))) (node (node (lf 10403029131) (lf 3178801) (lf 7010564470111323176980) (lf 10403029131)) (node (lf 26940786663461) (lf 7527046280379342618640) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911243935) (lf 927836086473228332) (lf 105015911243935) (lf 105015911243935)) (node (lf 1013431976446263456) (lf 116011094507580) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44531361898505) (lf 3391835) (lf 8781397866791225835556) (lf 44531361898505)) (node (lf 61026184060971) (lf 83566373699608) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906121) (lf 100059853537332) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145189) (lf 950373883738456132) (lf 16175145189) (lf 16175145189))) (node (node (lf 2080563219) (lf 79173293465616) (lf 8781695105466144456742) (lf 2080563219)) (node (lf 91880723694654925561987088) (lf 1080947481909264408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 8855337977568157040698) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194345) (lf 9002812823478508863496) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 846764700405825550) (lf 13221568645)) (node (lf 10805829785) (lf 112163273293900) (lf 10805829785) (lf 10805829785)) (node (lf 105015911276715) (lf 1008901980485435432) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 950340894631034892) (lf 5973385289) (lf 5973385289))) (node (node (lf 9731940491) (lf 3359035) (lf 855774099891798052) (lf 9731940491)) (node (lf 90067113590792198824411146) (lf 819734301314039824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613893) (lf 1080958476085624876) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1004417077119418404) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015049) (lf 3178857) (lf 8781442902787499622436) (lf 97316511015049)) (node (lf 91277957943850287122169870) (lf 774702707247513624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 918844280247222324) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161549) (lf 6936615357632695353352) (lf 16175161549) (lf 16175161549))) (node (node (lf 10330573011789929414664) (lf 918841536971112478) (lf 8781505956480817807402) (lf 10330573011789929414664)) (node (lf 32439150206995) (lf 8855211861385427648542) (lf 32439150206995) (lf 32439150206995)) (node (lf 132505178595529) (lf 954873077803057216) (lf 132505178595529) (lf 132505178595529)) (node (lf 9224480056519836713138) (lf 8781695088973470040072) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 8560145012202737745934) (lf 13355786375)) (node (lf 29140078370853) (lf 684626312492679184) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658630518499585720364) (lf 1080966172666970152) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761883) (lf 1098994316951322636) (lf 761883) (lf 761883))) (node (node (lf 43432789811215) (lf 3227973) (lf 846770199171924010) (lf 43432789811215)) (node (lf 1417261) (lf 7527172381168909221904) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 954857687458938924) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 950363986388828202) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 8560145024297365651492) (lf 7674566190327676371080)) (node (lf 131403384971407) (lf 837753097870065688) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 1080987063388209204) (lf 13758931085) (lf 13758931085)) (node (lf 62129856700463) (lf 1098966279136378888) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14563877001) (lf 1008913530458210348) (lf 8560226095687728234544) (lf 14563877001)) (node (lf 64325524299827) (lf 8264961087021922041886) (lf 64325524299827) (lf 64325524299827)) (node (lf 8265082710607389065360) (lf 1080987063388209216) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023667) (lf 792721504743063564) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 155655) (lf 16846332093) (lf 6936741460621285212172) (lf 155655)) (node (lf 10403094669) (lf 900827140340645946) (lf 8781587031169715273788) (lf 10403094669)) (node (lf 12282388631) (lf 900806795349000222) (lf 12282388631) (lf 12282388631)) (node (lf 1098995421161226388) (lf 8265096220299510841420) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 110511187435657) (lf 3522857) (lf 9002749779680795328532) (lf 110511187435657)) (node (lf 88859811120685952419553314) (lf 79168327188496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 116556688949288) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 1004406080929234964) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198828687) (lf 3375445) (lf 1071960076145508412) (lf 113811198828687)) (node (lf 11879686309) (lf 1080943083862753296) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147973) (lf 95665967857710) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1099000916437008432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 878301992559493136) (lf 8560090982201348735014) (lf 83418980840614172431630340)) (node (lf 62126769446959) (lf 8265060162915189489688) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 8855446061760190873654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7010528434717234380808) (lf 1974385) (lf 1974385)))) (node (node (node (lf 872488965) (lf 3219847) (lf 8560136003903971360780) (lf 872488965)) (node (lf 10551960982613777399822) (lf 8456265792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 33539064487979) (lf 819749693805658152) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 1004392885984198664) (lf 1728711) (lf 1728711))) (node (node (lf 11476787339) (lf 3195187) (lf 7674692292762348781588) (lf 11476787339)) (node (lf 57727649128487) (lf 774698309201002512) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015844126878) (lf 819749694476828716) (lf 105015844126878) (lf 105015844126878)) (node (lf 843877) (lf 950352990869733412) (lf 843877) (lf 843877))) (node (node (lf 44533509398541) (lf 3375457) (lf 6936741473815424745508) (lf 44533509398541)) (node (lf 34637904994319) (lf 927825091356852248) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262138234951729288) (lf 900822184887795764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 878304192119652376) (lf 7010555475006696325162) (lf 10268893319)) (node (lf 91882494649641645491159056) (lf 900806791724859422) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750395921) (lf 918836587021303866) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 8560136001704948105224) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 8560027918612425900046) (lf 11074183301)) (node (lf 123705863954585) (lf 113262784921678) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001260109995) (lf 4295393320) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 950349690724188172) (lf 5973286937) (lf 5973286937))) (node (node (lf 9731940485) (lf 3178813) (lf 1071946882005975076) (lf 9731940485)) (node (lf 90068884532267569981440010) (lf 7379535378184181071888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115943859833552900) (lf 8265042159511796252716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1098994318561935396) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559503) (lf 3342697) (lf 7231925407792333471780) (lf 114910844559503)) (node (lf 131403519221931) (lf 8855220865286147522584) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344237589254090412032012) (lf 109959619084340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772262573) (lf 6051198663690790535176) (lf 15772262573) (lf 15772262573))) (node (node (lf 84122774184073) (lf 1008893184392585246) (lf 8560090987698906873904) (lf 84122774184073)) (node (lf 92487031301390908245950482) (lf 783713205037154334) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595473) (lf 927853678659469376) (lf 132505178595473) (lf 132505178595473)) (node (lf 1675403390463279156) (lf 6936615359831718608908) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 738678309751390228) (lf 11208417415)) (node (lf 55528088969221) (lf 7822104113566684741648) (lf 55528088969221) (lf 55528088969221)) (node (lf 1423172670715232300) (lf 113254932676648) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 614427) (lf 950352989393338382) (lf 614427) (lf 614427))) (node (node (lf 43433863667727) (lf 3375433) (lf 1044928582776586282) (lf 43433863667727)) (node (lf 33538124898341) (lf 8855337954478412857360) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 95661807009838) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1044951123436044330) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 8560172045895129923620) (lf 7674638256168252833928)) (node (lf 131404458745999) (lf 8855274908481676066840) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 8264979114614571089974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332567834670) (lf 6567779555349635563528) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2080595979) (lf 1080971124630487086) (lf 9002857882564526833714) (lf 2080595979)) (node (lf 33538661720085) (lf 7527109338470707314718) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609772716176) (lf 7822338331533634011208) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577781943) (lf 1044923083876270092) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 8523833455) (lf 9002776796880513089548) (lf 1106053)) (node (lf 12684894357) (lf 1008913531397734458) (lf 8560172060188781084734) (lf 12684894357)) (node (lf 16577454263) (lf 918821193858514974) (lf 16577454263) (lf 16577454263)) (node (lf 729111) (lf 1008918475173527628) (lf 729111) (lf 729111))) (node (node (lf 900803497552822404) (lf 3260715) (lf 6494019607249497178132) (lf 900803497552822404)) (node (lf 100617059360903) (lf 927820693310341136) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705583) (lf 783720896652492844) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 122606553661476) (lf 778271) (lf 778271))) (node (node (lf 7600842271574581174410) (lf 3539285) (lf 1098992669026058320) (lf 7600842271574581174410)) (node (lf 12684992677) (lf 711652308303462424) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 900815591442022446) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040680) (lf 950367285460631602) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14295408787) (lf 79169334018064) (lf 7674692302657953431590) (lf 14295408787)) (node (lf 62125695672361) (lf 8265069170114444247064) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 918836583665762362) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211025) (lf 8781415865796572561416) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7674701295563557027852) (lf 2483134469)) (node (lf 105014166282391) (lf 954873085252239432) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665754) (lf 918828887084204072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023647) (lf 1004399483054063624) (lf 2023647) (lf 2023647))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 7674728321559367811092) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 783705508455759888) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592305) (lf 8264979109117012951084) (lf 4362592305) (lf 4362592305)) (node (lf 876647) (lf 950357388916310052) (lf 876647) (lf 876647))) (node (node (lf 10035389090457605750796) (lf 3490145) (lf 8781415881189735350308) (lf 10035389090457605750796)) (node (lf 25841409253391) (lf 83571339755544) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 102263037575220) (lf 5302231115) (lf 5302231115)) (node (lf 1925323) (lf 6493884492663606050824) (lf 1925323) (lf 1925323))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 9002803834970951778346) (lf 10671546503)) (node (lf 132503030833297) (lf 86869874638878) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 8265096210403906191418) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789224625) (lf 8560145008904202862600) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1105927) (lf 3195157) (lf 7010555459613533536270) (lf 1105927)) (node (lf 15100813457) (lf 1080987068958376032) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150619963546) (lf 131948911951912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 792710505801580556) (lf 14564368537) (lf 14564368537))) (node (node (lf 11610988677) (lf 3408193) (lf 801732003874881574) (lf 11610988677)) (node (lf 102815948431499) (lf 837748703984304144) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 8265060173910305767468) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1004406082137194534) (lf 7852597349) (lf 7852597349))) (node (node (lf 97317584773261) (lf 3342703) (lf 7010609514903689986084) (lf 97317584773261)) (node (lf 105015240155279) (lf 918817891967991832) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432139) (lf 112158642372660) (lf 14027432139) (lf 14027432139)) (node (lf 1974445) (lf 738678308946083848) (lf 1974445) (lf 1974445))) (node (node (lf 10268893321) (lf 13086752808) (lf 7674692308155511570480) (lf 10268893321)) (node (lf 133602945163411) (lf 918821190502875166) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353741) (lf 112158642372672) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662549) (lf 6272559594774731063308) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 855771900063236116) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 711647908646338576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 8456241192) (lf 1548461) (lf 1548461)) (node (lf 1827019) (lf 1004407180038225934) (lf 1827019) (lf 1827019))) (node (node (lf 96216999387275) (lf 3539273) (lf 846773497706807344) (lf 96216999387275)) (node (lf 26941055082509) (lf 8265060158517142978576) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 819750793988456494) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 950362887279837232) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3506559) (lf 9002947946860493013028) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 927825091357048856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 927841584031465526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 8560027915313891016712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302683) (lf 13086752820) (lf 7674728338052042227762) (lf 1302683)) (node (lf 11363464594523139899412) (lf 900806791725056030) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1990867) (lf 7822347338732888768584) (lf 1990867) (lf 1990867)) (node (lf 16443580633) (lf 6567779557548658819084) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1138823) (lf 8523751521) (lf 7231916387398939181068) (lf 1138823)) (node (lf 103364831690900) (lf 107214866989114) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015642841239) (lf 927828393113272350) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 954876379156611150) (lf 581655) (lf 581655))) (node (node (lf 1006739467) (lf 3457325) (lf 6936768486617095995412) (lf 1006739467)) (node (lf 126456052433063) (lf 79173293244432) (lf 126456052433063) (lf 126456052433063)) (node (lf 69823216672799) (lf 8264925065921484406828) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 116010289201200) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3473751) (lf 6936723459416915230756) (lf 9346855575561)) (node (lf 1433647) (lf 8264852997332330070040) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 954858786970566702) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 950373883201585212) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 954846693886673028) (lf 1008885487810928656) (lf 7231979452087373643814) (lf 954846693886673028)) (node (lf 35737416572945) (lf 8855392002071987912728) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 1080966172667019322) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584161841) (lf 7674638242969750470664) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 738678309348737038) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 927853686511222860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399648939) (lf 1080958476085461032) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 936823494854443016) (lf 2023575) (lf 2023575))) (node (node (lf 9887652990688889487364) (lf 3408183) (lf 765702107344224292) (lf 9887652990688889487364)) (node (lf 1400875) (lf 927820693310439440) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 918828887084367916) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 950363985986175012) (lf 1892581) (lf 1892581))) (node (node (lf 88520417992845) (lf 3195235) (lf 7010555471708161441828) (lf 88520417992845)) (node (lf 34637770711055) (lf 7600833261072361553944) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 116553870213172) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7674476113383164837896) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 107212987334686) (lf 8560136020396645777450) (lf 1253401)) (node (lf 131953275027600) (lf 7379472335485979164702) (lf 131953275027600) (lf 131953275027600)) (node (lf 123709085573325) (lf 1008908579568877626) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 8781532959386884407304) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 7231970431693979353102) (lf 2617368583)) (node (lf 319523) (lf 684626310882066448) (lf 319523) (lf 319523)) (node (lf 35738222026805) (lf 100064014286888) (lf 35738222026805) (lf 35738222026805)) (node (lf 1777865) (lf 1004400582834143244) (lf 1777865) (lf 1777865))) (node (node (lf 1171471) (lf 3522881) (lf 1071947981517602854) (lf 1171471)) (node (lf 1053944579064430763) (lf 954842291477413904) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8412634141899923931268) (lf 8855364991469339918380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1004399485335765034) (lf 7852564517) (lf 7852564517))) (node (node (lf 114909770817673) (lf 3277173) (lf 8781496945983028166692) (lf 114909770817673)) (node (lf 96218744414351) (lf 83571339853848) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980237) (lf 113258154016820) (lf 13758980237) (lf 13758980237)) (node (lf 1080992568731861164) (lf 846764700003172360) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14563877013) (lf 131954482479144) (lf 7231979457584931782704) (lf 14563877013)) (node (lf 133053390676114) (lf 1080950779504132126) (lf 133053390676114) (lf 133053390676114)) (node (lf 123709085524113) (lf 113258154016832) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 9002677717688710758412) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 6272631656766815633428) (lf 79791760605864921497911300)) (node (lf 15302230181) (lf 711647910256951312) (lf 15302230181) (lf 15302230181)) (node (lf 35738356244511) (lf 1008916274136809512) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 116009215361044) (lf 2056403) (lf 2056403))) (node (node (lf 113809185431687) (lf 3539277) (lf 1098975076840013872) (lf 113809185431687)) (node (lf 11068316686594672459788) (lf 8265069165716397735952) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 57729259970569) (lf 8855274920576303972398) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 950367285326413872) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 123158389325859) (lf 6936741474914936373286) (lf 12013756563)) (node (lf 26941189365801) (lf 83571339952152) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858267791) (lf 100064014368822) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 6494001586253917896712) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671579283) (lf 13087260724) (lf 7674701321951836094524) (lf 10671579283)) (node (lf 1499191) (lf 1008893184392560670) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8855392028460266979400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135256306680024) (lf 8560027917512914272268) (lf 135256306680024) (lf 135256306680024)))))) (node (node (node (node (node (lf 155653) (lf 2056379) (lf 8560036924712169029644) (lf 155653)) (node (lf 10805797013) (lf 1080971125167358006) (lf 8560172059089269456956) (lf 10805797013)) (node (lf 11437512784544503480342) (lf 7822320294045380313118) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098997070630109380) (lf 7822347340931912024140) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 84122371432581) (lf 3260711) (lf 7231862348601457147924) (lf 84122371432581)) (node (lf 30239724216359) (lf 8855148803294062952464) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 113258154016808) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126021966727823514) (lf 1004399483859370004) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 113810124955787) (lf 3490127) (lf 855787294031331388) (lf 113810124955787)) (node (lf 12684992683) (lf 954842294296150032) (lf 12684992683) (lf 12684992683)) (node (lf 99135754527527676485877768) (lf 954858784151830574) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1044957720908464176) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 878288798419763216) (lf 8560081975002093977638) (lf 46732801155093)) (node (lf 26941189333009) (lf 900803496814116888) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 927841587252805686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913600174) (lf 8781397851398063046664) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 1597587) (lf 3162371) (lf 7010609501709550452748) (lf 1597587)) (node (lf 17044242358287) (lf 123158389325888) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 1008893186406088734) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 1080980467258097748) (lf 1777863) (lf 1777863))) (node (node (lf 11476770955) (lf 3211569) (lf 7674647256766074994708) (lf 11476770955)) (node (lf 22542605918217) (lf 7600833256674315042832) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015642808479) (lf 1008900880973856812) (lf 105015642808479) (lf 105015642808479)) (node (lf 123709958062240) (lf 122608164274236) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 44533509398543) (lf 3490139) (lf 9002758795676143108132) (lf 44533509398543)) (node (lf 34637904994343) (lf 837753097467265048) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769540) (lf 1008906378532012084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 1004417079266902084) (lf 15638241481) (lf 15638241481))) (node (node (lf 3691241495) (lf 107212048416784) (lf 9003056034351061729318) (lf 3691241495)) (node (lf 91882494649641645491191848) (lf 774706000279437342) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843418185) (lf 900822188511789114) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 7010609499510527197192) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 936836692953399310) (lf 10000375941)) (node (lf 10805829777) (lf 954876383787122766) (lf 10805829777) (lf 10805829777)) (node (lf 105015911211163) (lf 1080959575597105192) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 1004384090159480844) (lf 5973385241) (lf 5973385241))) (node (node (lf 95117487743115) (lf 3391803) (lf 882795697656070180) (lf 95117487743115)) (node (lf 90068884532267570048622626) (lf 8264961079325340647440) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734412161093) (lf 94566456229932) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1044951123033391140) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 3211625) (lf 9002803831672416895012) (lf 114908697059465)) (node (lf 97318524510375) (lf 783709902341521432) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 927851479636181044) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175161517) (lf 7010402333927667777544) (lf 16175161517) (lf 16175161517))) (node (node (lf 1261056275853262856) (lf 927848736225869854) (lf 8781587021274110623786) (lf 1261056275853262856)) (node (lf 32439284424723) (lf 774706005782396958) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912858284177) (lf 1008916274136809536) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 720654015100207116) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 8781505941087655018510) (lf 10134610055)) (node (lf 24741763391493) (lf 7379382255796850196496) (lf 24741763391493) (lf 24741763391493)) (node (lf 11658630518499585720364) (lf 102263037575208) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 680011) (lf 1099000914021089292) (lf 680011) (lf 680011))) (node (node (lf 43433863553039) (lf 3260741) (lf 855777398426681386) (lf 43433863553039)) (node (lf 26941055131685) (lf 7600959357463881646096) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302181895) (lf 8855446056262632734764) (lf 5302181895) (lf 5302181895)) (node (lf 2007269) (lf 950367284923760682) (lf 2007269) (lf 2007269))) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 8781505953182282924068) (lf 7674638247921714299016)) (node (lf 105015105872015) (lf 7379535382582227583000) (lf 105015105872015) (lf 105015105872015)) (node (lf 936861435992506508) (lf 123153758814260) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324303) (lf 6125057697579801018376) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969714099905612644488) (lf 107213927465004) (lf 8781587024572645507120) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 819742002056183838) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 123153758814272) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023655) (lf 801728703997820940) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 155659) (lf 2056381) (lf 7010528436916257636364) (lf 155659)) (node (lf 12684845205) (lf 918841538850160698) (lf 9002947960054632546364) (lf 12684845205)) (node (lf 16577388723) (lf 7822338308443889827870) (lf 16577388723) (lf 16577388723)) (node (lf 729171) (lf 8855392030659290234956) (lf 729171) (lf 729171))) (node (node (lf 684626317392527492) (lf 3162411) (lf 6567788569145960087572) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 837748699420753936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 1080987063388209192) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 950363984912433172) (lf 794719) (lf 794719))) (node (node (lf 6420178585566483398790) (lf 3391829) (lf 1098981673909780540) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 711652306692849688) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 7600959373956556062766) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 950362887414054962) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645083369476) (lf 837748700024881168) (lf 9002812839971183280166) (lf 10182981059645083369476)) (node (lf 62125695688721) (lf 8855355973274968883224) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 1008906380545622070) (lf 1712209) (lf 1712209)) (node (lf 7584211049) (lf 7231889363602151653384) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 8781496932788888633356) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 13087260736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576115755) (lf 837764092583575592) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 1004393985495842824) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 3227955) (lf 9002857866071852417044) (lf 13624270987)) (node (lf 57727112241161) (lf 783705504295010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015575691422) (lf 8264961094718503436332) (lf 105015575691422) (lf 105015575691422)) (node (lf 876645) (lf 1004396186398179364) (lf 876645) (lf 876645))) (node (node (lf 44533509398537) (lf 3408225) (lf 7010528450110397169700) (lf 44533509398537)) (node (lf 61027123601455) (lf 954846689523728408) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443769480) (lf 927843783054671924) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 720652915320127496) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 107212584779800) (lf 7674638261661448142890) (lf 12282175639)) (node (lf 97318524526737) (lf 918821190502776862) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843418129) (lf 8265069188806141919290) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 8781496930589865377800) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 13221666949) (lf 3440913) (lf 6936723447322287325198) (lf 13221666949)) (node (lf 123705863954577) (lf 1008922877850550356) (lf 123705863954577) (lf 123705863954577)) (node (lf 7010609527555859234970) (lf 112155286732840) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272277) (lf 1004392886252634124) (lf 15101272277) (lf 15101272277))) (node (node (lf 95117487743109) (lf 3244349) (lf 1098968479770247204) (lf 95117487743109)) (node (lf 102816082665643) (lf 7527109330774125920272) (lf 102816082665643) (lf 102816082665643)) (node (lf 117111747322053) (lf 8855337969871575646252) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1099000915631702052) (lf 1990851) (lf 1990851))) (node (node (lf 88520417976457) (lf 3162479) (lf 7674647265562168016932) (lf 88520417976457)) (node (lf 105015240155303) (lf 783709906502271000) (lf 105015240155303) (lf 105015240155303)) (node (lf 12248998395249496195084) (lf 927853678659469364) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974501) (lf 6567707497755597504520) (lf 1974501) (lf 1974501))) (node (node (lf 10268893333) (lf 1008913529518686238) (lf 9002812845468741419056) (lf 10268893333)) (node (lf 92487031319405306755432466) (lf 837756396002246686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556937) (lf 954875276826345536) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 7010402336126691033100) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 765699907515662356) (lf 13356032135)) (node (lf 29140078338053) (lf 8264825971336519286800) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685107373) (lf 116553870213160) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 1004399483456716814) (lf 1007643) (lf 1007643))) (node (node (lf 81604190059559036492267526) (lf 3408201) (lf 1071950180540858410) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 900799098767605776) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 1008901980485484590) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1071972721200316458) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3408255) (lf 8781532974780047196196) (lf 1204243)) (node (lf 7010555477762724118670) (lf 837753102030815256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 837769594705231926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 6936714436824497684488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3959676955) (lf 107214061682734) (lf 7674701316454277955634) (lf 3959676955)) (node (lf 64325524299813) (lf 8264979101420431556638) (lf 64325524299813) (lf 64325524299813)) (node (lf 696403) (lf 8265060189303468556360) (lf 696403) (lf 696403)) (node (lf 16577896681) (lf 1098966279404814348) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1138821) (lf 8523800687) (lf 6567833600744187363340) (lf 1138821)) (node (lf 12684894349) (lf 1080971125435793466) (lf 9002893917958615629886) (lf 12684894349)) (node (lf 12282290327) (lf 7822347315643144585246) (lf 12282290327) (lf 12282290327)) (node (lf 680007) (lf 1080976069211586636) (lf 680007) (lf 680007))) (node (node (lf 900803498022609030) (lf 3309867) (lf 7010528441314304147476) (lf 900803498022609030)) (node (lf 127005875364007) (lf 954842291477217296) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705567) (lf 6862972516317008347180) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843423) (lf 122606687879206) (lf 1843423) (lf 1843423))) (node (node (lf 7600842271574581174406) (lf 3359063) (lf 6272640672762163413028) (lf 7600842271574581174406)) (node (lf 11611185293) (lf 7379409281792660979736) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 918829989951537198) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 1099000916571226162) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876933) (lf 107212047908880) (lf 8560136018197622521894) (lf 10268876933)) (node (lf 35737416605713) (lf 8855364980474223640600) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 927843783054721082) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210993) (lf 6936768480020026228744) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 8781505939988143390732) (lf 4630618117)) (node (lf 105014166282383) (lf 1008916280780783688) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550600218) (lf 927836086473162792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826967) (lf 950362884595482632) (lf 1826967) (lf 1826967))) (node (node (lf 1155085) (lf 3506485) (lf 9002893894868871446548) (lf 1155085)) (node (lf 57727649128457) (lf 79169132593168) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575921) (lf 8855274919476792344620) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605750792) (lf 3514795) (lf 9002776810074652622884) (lf 10035389090457605750792)) (node (lf 61026049810471) (lf 6420241640352802766872) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214411) (lf 109955995140148) (lf 13893214411) (lf 13893214411)) (node (lf 1925291) (lf 6936606350433440595976) (lf 1925291) (lf 1925291))) (node (node (lf 12282224791) (lf 1008913529116033048) (lf 7010609518202224869418) (lf 12282224791)) (node (lf 97318457409680) (lf 6420241643651337650206) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192721) (lf 8855392020763685584954) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367650955440) (lf 8781505937789120135176) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 8560081961807954444302) (lf 1006706695)) (node (lf 123705863905425) (lf 123158389571680) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224218816401005428890) (lf 8456142888) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272265) (lf 950356287794053132) (lf 15101272265) (lf 15101272265))) (node (node (lf 13758472325) (lf 3440961) (lf 846768000148668454) (lf 13758472325)) (node (lf 102816082649227) (lf 900799095143661584) (lf 102816082649227) (lf 102816082649227)) (node (lf 125908377247941) (lf 918828890439909420) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1004407181648838694) (lf 7047258181) (lf 7047258181))) (node (node (lf 114909770817677) (lf 3457393) (lf 7231970443788607258660) (lf 114909770817677)) (node (lf 131404458762415) (lf 927825091356950552) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 954876376337989684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1876173) (lf 765699906710355976) (lf 1876173) (lf 1876173))) (node (node (lf 88520954912905) (lf 109964249595944) (lf 8560136023695180660784) (lf 88520954912905)) (node (lf 102266796662930) (lf 927828389891833886) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709085556881) (lf 954876376337989696) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 6493920523659648335884) (lf 2007269) (lf 2007269)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 882793497827508244) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 6346391609265000529936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 918844280247222312) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1004417075643023374) (lf 2056415) (lf 2056415))) (node (node (lf 113809185431691) (lf 3375437) (lf 882802294725836848) (lf 113809185431691)) (node (lf 33538393350157) (lf 8855355968876922372112) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453641) (lf 819750798149206062) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1004406082808283184) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3539327) (lf 8781695104366632828964) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 954846689523925016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 954863182198341686) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192090799) (lf 8781388844198808289288) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 116561319460916) (lf 8560172053591711318066) (lf 1269907)) (node (lf 11363716799950764785700) (lf 918821190502973470) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728659) (lf 8265069196502723313736) (lf 1728659) (lf 1728659)) (node (lf 2007273) (lf 6936714439023520940044) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1204359) (lf 8523751489) (lf 7674638245168773726220) (lf 1204359)) (node (lf 103364831690892) (lf 109964249595968) (lf 103364831690892) (lf 103364831690892)) (node (lf 100617327796375) (lf 8265096195010743402526) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 8855446074954330406990) (lf 974871) (lf 974871))) (node (node (lf 2885787659) (lf 3359023) (lf 7010555462912068419604) (lf 2885787659)) (node (lf 126455515504774) (lf 6420241635954756255760) (lf 126455515504774) (lf 126455515504774)) (node (lf 69823216607263) (lf 8855220876281263800364) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 122607358967856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854093) (lf 3490135) (lf 7010510435711887654948) (lf 26939175854093)) (node (lf 26941189349415) (lf 8855148807692109463576) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668971721) (lf 8855446057362144362542) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 1004417078730031164) (lf 16175145191) (lf 16175145191))) (node (node (lf 1237015) (lf 1008885487811190800) (lf 8560145025396877279270) (lf 1237015)) (node (lf 62126769446953) (lf 954846692342661144) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 102263037624378) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 8560081958509419560968) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 747685508603494414) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 954875284275494988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399648923) (lf 94566456066088) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002143725928598) (lf 950373879711924232) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 792723705108496420) (lf 9887797105876965343236)) (node (lf 32438747504683) (lf 1008885487811067920) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 927836086473326636) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1004407181514620964) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 3228003) (lf 7231916400593078714404) (lf 97316511015053)) (node (lf 61027123585063) (lf 7822194189957278826520) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772246155) (lf 123151745286196) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 8559919828922833928200) (lf 16846250155) (lf 16846250155))) (node (node (lf 1261021641035644936) (lf 878304192522305566) (lf 8781496949281563050026) (lf 1261021641035644936)) (node (lf 131953275011216) (lf 7527046288075924013086) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178595533) (lf 1080966173606936634) (lf 132505178595533) (lf 132505178595533)) (node (lf 16443662515) (lf 8560226073697495678984) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 7674692289463813898254) (lf 9597689991)) (node (lf 352291) (lf 6346364587667236257808) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 102258876825640) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564270233) (lf 950362884863918092) (lf 14564270233) (lf 14564270233))) (node (node (lf 17043571204107) (lf 3547567) (lf 1098969579281874982) (lf 17043571204107)) (node (lf 1053937981860438154) (lf 1008885487811166224) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8412670170696942895236) (lf 927836089694666796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 950357389318963242) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559497) (lf 3309941) (lf 9002857874867945439268) (lf 114910844559497)) (node (lf 131403384971431) (lf 819738699360550936) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432133) (lf 1008922871206674484) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 882793497022201864) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 13087260712) (lf 7674701315354766327856) (lf 10805780617)) (node (lf 1089973376620322962) (lf 86869874737182) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 132505178546321) (lf 1008922871206674496) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 738678309214519308) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 6493992585651732906004) (lf 79791760605869319544422404)) (node (lf 125355869642884) (lf 7379409277394614468624) (lf 125355869642884) (lf 125355869642884)) (node (lf 69823350956091) (lf 109959619084328) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667))) (node (node (lf 96217938927759) (lf 3359055) (lf 846774597218435122) (lf 96217938927759)) (node (lf 97318390292621) (lf 8855364976076177129488) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 837765196658720814) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1004410480854859824) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 131954482479139) (lf 8560054953404329705510) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 7600959361861928157208) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967695) (lf 8265042165009354391606) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407143362735) (lf 6936723444023752441864) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671579275) (lf 107214598045750) (lf 8560145037491505184828) (lf 10671579275)) (node (lf 34638307680295) (lf 1080950779504230430) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 954873080621727816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 8781388846397831544844) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 548869) (lf 16846250171) (lf 6494019602851450667020) (lf 548869)) (node (lf 10805797005) (lf 107214598553654) (lf 8781532987974186729532) (lf 10805797005)) (node (lf 12819292339) (lf 8265042151815214858270) (lf 12819292339) (lf 12819292339)) (node (lf 972894631594852500) (lf 8265069198701746569292) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 110510650499205) (lf 3326247) (lf 7674584206371291693076) (lf 110510650499205)) (node (lf 30239321546759) (lf 711647914417700880) (lf 30239321546759) (lf 30239321546759)) (node (lf 69823350956079) (lf 1008922871206674472) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321749) (lf 950357387842568212) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938911367) (lf 3539279) (lf 936852087324147772) (lf 96217938911367)) (node (lf 11611234445) (lf 8855446040869469945872) (lf 11611234445) (lf 11611234445)) (node (lf 99135754527527676485861384) (lf 1008901980485582894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 1071972721602969648) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801122309) (lf 79169333919760) (lf 6936777503711955402790) (lf 46732801122309)) (node (lf 62125695688745) (lf 7600977376260437671960) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 8265096208204882935862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317645164718) (lf 6494019600652427411464) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 873778601320824964) (lf 3187075) (lf 7231970430594467725324) (lf 873778601320824964)) (node (lf 10551960965571011592206) (lf 131954482479168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638710399027) (lf 1080950780444147742) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 1080987064327864416) (lf 2023641) (lf 2023641))) (node (node (lf 13624254603) (lf 3244337) (lf 9002812830075578630164) (lf 13624254603)) (node (lf 57727112241189) (lf 8264916043329066860560) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015844192430) (lf 1080958476085526572) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709957996704) (lf 134155385176180) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 26939175837705) (lf 3539291) (lf 6494019616045590200356) (lf 26939175837705)) (node (lf 26941189316623) (lf 83567179005976) (lf 26941189316623) (lf 26941189316623)) (node (lf 7969930299079227113608) (lf 100064014286900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 1044951125180874820) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 6567833617236861780010) (lf 10268893331)) (node (lf 91882494582086001678942224) (lf 837756396002148382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535388905489) (lf 8265060181606887161914) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194289) (lf 7231970428395444469768) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 1071944681774759950) (lf 11074117765)) (node (lf 15100813471) (lf 1008919579315667022) (lf 15100813471) (lf 15100813471)) (node (lf 138001528610987) (lf 95665967710248) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 116009215295500) (lf 6510288969) (lf 6510288969))) (node (node (lf 11610988683) (lf 3440955) (lf 936838893184614436) (lf 11610988683)) (node (lf 90068884478223274941366282) (lf 819734305474789392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681079912863791333380) (lf 7600959372857044434988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1044957720103157796) (lf 1892547) (lf 1892547))) (node (node (lf 97317584773263) (lf 3228009) (lf 6936777502612443775012) (lf 97317584773263)) (node (lf 105015240155307) (lf 7600842268271616311320) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 1008916274136809524) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925325) (lf 7674485120582419595272) (lf 1925325) (lf 1925325))) (node (node (lf 1261056275853246472) (lf 954870333990141982) (lf 7010564485504485965872) (lf 1261056275853246472)) (node (lf 92484965266054652776169490) (lf 6862972508620426952734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132506252353743) (lf 1080973869248479296) (lf 132506252353743) (lf 132506252353743)) (node (lf 64329148440629) (lf 6051171644292049518604) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 7674728318260832927758) (lf 11208351879)) (node (lf 55528357437477) (lf 7526956208386795044880) (lf 55528357437477) (lf 55528357437477)) (node (lf 1423172670715281452) (lf 109955995140136) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 679963) (lf 122606285078542) (lf 679963) (lf 679963))) (node (node (lf 43432789794827) (lf 3293509) (lf 882798996190953514) (lf 43432789794827)) (node (lf 33538393350187) (lf 7822320286348798918672) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 1008900882987483180) (lf 13893181639) (lf 13893181639)) (node (lf 1876165) (lf 950373881993625642) (lf 1876165) (lf 1876165))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 9002866882067200196644) (lf 7674638256168252850316)) (node (lf 131404458746023) (lf 7527109335172172431384) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 131949851967540) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 6272631650169745866760) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 107214061174830) (lf 7010609522600271380530) (lf 1269787)) (node (lf 64324987412517) (lf 837756396404949022) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609906966672) (lf 131949851967552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023607) (lf 846764700271607820) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 548883) (lf 2007229) (lf 7674611223571009454092) (lf 548883)) (node (lf 12684845197) (lf 927848738104918074) (lf 8781695117560772362300) (lf 12684845197)) (node (lf 12819292327) (lf 8265060166213724373022) (lf 12819292327) (lf 12819292327)) (node (lf 729159) (lf 954875279644983372) (lf 729159) (lf 729159))) (node (node (lf 7379382255801213173892) (lf 3195179) (lf 8560036929110215540756) (lf 7379382255801213173892)) (node (lf 88859811120682653817520134) (lf 79169132494864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 123153758814248) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 1004417076045676564) (lf 778319) (lf 778319))) (node (node (lf 7600770206283894702214) (lf 3473749) (lf 882809991307231294) (lf 7600770206283894702214)) (node (lf 12685025453) (lf 6346391613663047041048) (lf 12685025453) (lf 12685025453)) (node (lf 114912455614601) (lf 8265042160611307880494) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 1004406082942500914) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10182981059645284720644) (lf 878304191582781456) (lf 7010609516003201613862) (lf 10182981059645284720644)) (node (lf 35737416605737) (lf 918817895323631640) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 1080963974583681078) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 7674611221371986198536) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 9002857861673805905932) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 918844288233209928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94902964506261946789871642) (lf 94562295316520) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728663) (lf 950352988990685192) (lf 1728663) (lf 1728663))) (node (node (lf 11476885643) (lf 3277107) (lf 7674701299961603538964) (lf 11476885643)) (node (lf 26940786647049) (lf 8264925050528321617936) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 819749698637578284) (lf 35738356260913) (lf 35738356260913)) (node (lf 942181) (lf 950356289404665892) (lf 942181) (lf 942181))) (node (node (lf 10035244958226898321416) (lf 3440993) (lf 7674611236765148987428) (lf 10035244958226898321416)) (node (lf 61026184060943) (lf 1008889885857480728) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443753096) (lf 1008908577555300404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1958123) (lf 6051162634893771505672) (lf 1958123) (lf 1958123))) (node (node (lf 10671546515) (lf 918841536568459288) (lf 8560081977201117233194) (lf 10671546515)) (node (lf 132503030849709) (lf 1008893184392364062) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 8855364999165921312826) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145137) (lf 7231979435594699227144) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 6936741461720796839950) (lf 13221798021)) (node (lf 10805780625) (lf 1080980471888609364) (lf 10805780625) (lf 10805780625)) (node (lf 9224227824150620029098) (lf 113254932578344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 950352989259120652) (lf 14564368585) (lf 14564368585))) (node (node (lf 11611021453) (lf 3350935) (lf 765703206855852070) (lf 11611021453)) (node (lf 96218878664843) (lf 8264979093723850162192) (lf 96218878664843) (lf 96218878664843)) (node (lf 112713432342661) (lf 900814491930394668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1089999768121016514) (lf 950352991003951142) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 97316510998665) (lf 3244399) (lf 8560090981101837107236) (lf 97316510998665)) (node (lf 97318524477583) (lf 83567179104280) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493458444) (lf 1008918473160097844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175112397) (lf 7674512142180183867400) (lf 16175112397) (lf 16175112397))) (node (node (lf 88520954929289) (lf 1080971123556745246) (lf 7010609521500759752752) (lf 88520954929289)) (node (lf 102816619585683) (lf 86865713987614) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178579145) (lf 1008918473160097856) (lf 132505178579145) (lf 132505178579145)) (node (lf 1675403389523623988) (lf 720657313635139596) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 792721505279934484) (lf 7305658333200028598407)) (node (lf 88253503491431971867082756) (lf 8855121781696298680336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 123151745286184) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608356753915930) (lf 950362884998135822) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81605370723245044522893318) (lf 3424585) (lf 1098971778305130538) (lf 81605370723245044522893318)) (node (lf 33538124898317) (lf 7600977371862391160848) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165191) (lf 1080959575597154350) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1098994318964588586) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 3441023) (lf 9002893903664964468772) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 900803493190172696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 900819985864589366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567638062) (lf 7010501413119470108680) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3959644179) (lf 107214597963828) (lf 8781505960878864318514) (lf 3959644179)) (node (lf 64325524299797) (lf 8855274911780210950174) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 8855355999663247949896) (lf 1745107) (lf 1745107)) (node (lf 2023669) (lf 6272631652368769122316) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1204357) (lf 8523735103) (lf 6936768482219049484300) (lf 1204357)) (node (lf 12684796045) (lf 102263037575203) (lf 8560226103384309628990) (lf 12684796045)) (node (lf 16577388711) (lf 8265069173412979130398) (lf 16577388711) (lf 16577388711)) (node (lf 679959) (lf 8265096221399022469198) (lf 679959) (lf 679959))) (node (node (lf 900803498022609028) (lf 3326251) (lf 9002776801278559600660) (lf 900803498022609028)) (node (lf 127005338427527) (lf 1008885487810969616) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638307647519) (lf 7379481350381815316524) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 116009886548010) (lf 1827023) (lf 1827023))) (node (node (lf 7600842271574514024582) (lf 3408215) (lf 6494001601647080685604) (lf 7600842271574514024582)) (node (lf 12684992653) (lf 7526983234382605828120) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 927837189206294574) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 950363987596787772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14295441557) (lf 918841536031588368) (lf 8781496947082539794470) (lf 14295441557)) (node (lf 62126769446957) (lf 927825094578389016) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 954865381221597242) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 7010555456314998652936) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 9002866868873060663308) (lf 2483200005)) (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 105016045559987) (lf 954857684640038952) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 1004406080123928584) (lf 2023623) (lf 2023623))) (node (node (lf 24740152582149) (lf 3522869) (lf 9002947938064399990804) (lf 24740152582149)) (node (lf 10920940892388331929636) (lf 900799095143563280) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1441187619047702576) (lf 837764097147093036) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942187) (lf 950362886474530852) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605734408) (lf 3539297) (lf 6567833613938326896676) (lf 10035389090457605734408)) (node (lf 61027123585067) (lf 774702703086764056) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980235) (lf 112155286831156) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 7010393326728413020168) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 1080971123154092056) (lf 7231970447087142141994) (lf 12282159239)) (node (lf 131953275027628) (lf 774706000816341022) (lf 131953275027628) (lf 131953275027628)) (node (lf 101553901350691461298487368) (lf 954865384040333370) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1990771) (lf 9002866866674037407752) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 8781442890692871716878) (lf 2617319431)) (node (lf 1008894837821472912) (lf 131954482593904) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224227823600260169882) (lf 100059853537320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843417) (lf 1004399483322499084) (lf 1843417) (lf 1843417))) (node (node (lf 13758734477) (lf 3473729) (lf 855775199403425830) (lf 13758734477)) (node (lf 129205167055019) (lf 918813493921579024) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670172896167502018) (lf 7822347323339725979692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 1044957720237375526) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559501) (lf 3482023) (lf 7674692301558441803812) (lf 114910844559501)) (node (lf 131403519221903) (lf 1008889885857579032) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980293) (lf 1008919572671742004) (lf 13758980293) (lf 13758980293)) (node (lf 1876141) (lf 792721504474628104) (lf 1876141) (lf 1876141))) (node (node (lf 10805780629) (lf 113262784528424) (lf 8781496952580097933360) (lf 10805780629)) (node (lf 133053390700723) (lf 954849988058710046) (lf 133053390700723) (lf 133053390700723)) (node (lf 132505178579089) (lf 1008919572671742016) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253)))) (node (node (node (lf 40134926016521) (lf 3227941) (lf 1098966279941685268) (lf 40134926016521)) (node (lf 88255274414894044026257412) (lf 711647909451644944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356244535) (lf 927851479636181032) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826971) (lf 1071972719321268238) (lf 1826971) (lf 1826971))) (node (node (lf 87420906365063) (lf 3391821) (lf 1044931881311469616) (lf 87420906365063)) (node (lf 33538124849165) (lf 918813497277120528) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 837765192497971246) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 950363986791481392) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3178881) (lf 9003056033251550101540) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1008889885857677336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967755) (lf 1008906378532094006) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 9002749773083725561864) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269899) (lf 123158389325876) (lf 9002947954557074407474) (lf 1269899)) (node (lf 11363716799950764785684) (lf 927828389891932190) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 8855365006862502707272) (lf 1744981) (lf 1744981)) (node (lf 2007257) (lf 7010501415318493364236) (lf 2007257) (lf 2007257))))) (node (node (node (node (lf 1597575) (lf 8523620417) (lf 8560081960708442816524) (lf 1597575)) (node (lf 103364428988556) (lf 112163272884288) (lf 103364428988556) (lf 103364428988556)) (node (lf 9076653868811560468630) (lf 8855392005370522796062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 1080977168723214414) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 2885804043) (lf 3408175) (lf 9002803822876323872788) (lf 2885804043)) (node (lf 126456052375686) (lf 774698305040252944) (lf 126456052375686) (lf 126456052375686)) (node (lf 105015911309487) (lf 783720901618548780) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709622460577) (lf 116010423418930) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 44531361898509) (lf 3539287) (lf 7674593222366639472676) (lf 44531361898509)) (node (lf 34637904994347) (lf 711652312464211992) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311039013001) (lf 1008901982499110958) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 1071979319478042684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080579607) (lf 1008913528579162128) (lf 7674728331454972461094) (lf 2080579607)) (node (lf 62125695639569) (lf 8855446045267516456984) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412305) (lf 7600959380553625829434) (lf 53331750412305) (lf 53331750412305)) (node (lf 7583965233) (lf 8781442887394336833544) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 765699907113009166) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 1008918479804039244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399583387) (lf 95661001654312) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 936823495659749384) (lf 1777753) (lf 1777753))) (node (node (lf 81000834017446539126980612) (lf 3506487) (lf 801730904363253796) (lf 81000834017446539126980612)) (node (lf 32438613270539) (lf 1080943082922737680) (lf 32438613270539) (lf 32438613270539)) (node (lf 1630403) (lf 954857684640202796) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 950367284521107492) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059469) (lf 3309923) (lf 7674638258362913259556) (lf 114908697059469)) (node (lf 61026049777679) (lf 8264916047727113371672) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 131948912050228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 8781280757807751200776) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573011789929414664) (lf 107212987432990) (lf 9002857878166480322602) (lf 10330573011789929414664)) (node (lf 1466419) (lf 7822194193255813709854) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 918844280247222336) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880243) (lf 8781587002582412951560) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 8560136005003482988558) (lf 10134560903)) (node (lf 417827) (lf 684626311687372816) (lf 417827) (lf 417827)) (node (lf 33539064504365) (lf 900822184887795752) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777817) (lf 1004406080392364044) (lf 1777817) (lf 1777817))) (node (node (lf 17043571204103) (lf 3178821) (lf 792727003643379754) (lf 17043571204103)) (node (lf 1053944578930204810) (lf 1080943082922835984) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908965) (lf 950362886877184042) (lf 1908965) (lf 1908965))) (node (node (lf 114910844690577) (lf 3252619) (lf 7231979450987862016036) (lf 114910844690577)) (node (lf 105015105904783) (lf 8264961083723387158552) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 1080980466318344244) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 936836692550746120) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119307817394313) (lf 878304193461829676) (lf 8560145030894435418160) (lf 119307817394313)) (node (lf 33538661834789) (lf 6863008537417445982238) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353681) (lf 1080980466318344256) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986896951) (lf 747685508469276684) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 84122371432583) (lf 3162407) (lf 6567779561946705330196) (lf 84122371432583)) (node (lf 15302172804) (lf 7526983229984559317008) (lf 15302172804) (lf 15302172804)) (node (lf 35738356211759) (lf 1008918473160097832) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056395) (lf 1004392886789505044) (lf 2056395) (lf 2056395))) (node (node (lf 113810124972175) (lf 3408207) (lf 855781796473192498) (lf 113810124972175)) (node (lf 11879686315) (lf 927820696531877904) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877828) (lf 900815587818078254) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 950373882396278832) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 13087260707) (lf 6936768496512700645414) (lf 1220629)) (node (lf 26941189365777) (lf 7822320290746845429784) (lf 26941189365777) (lf 26941189365777)) (node (lf 113813078204559) (lf 900819989488533558) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796814) (lf 7010510420318724866056) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12550660251) (lf 900827140072210486) (lf 8781505966376422457404) (lf 12550660251)) (node (lf 11437260579116744491030) (lf 86869874835486) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 8855446071655795523656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 9002749775282748817420) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 90119) (lf 2056437) (lf 6567806579146423091212) (lf 90119)) (node (lf 12684894363) (lf 107214866481210) (lf 8560226102284798001212) (lf 12684894363)) (node (lf 12282388647) (lf 8855337962174994251806) (lf 12282388647) (lf 12282388647)) (node (lf 1098997070630109332) (lf 8855365009061525962828) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 110511187370117) (lf 3457321) (lf 8560027921910960783380) (lf 110511187370117)) (node (lf 88858040197222780681601030) (lf 774698303698042896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 1080980466318344232) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 950362885400789012) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955783) (lf 3211601) (lf 1044938478381236284) (lf 113810124955783)) (node (lf 103915728511141) (lf 1008885489824694288) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 1080959575597252654) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1071979318672736304) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836929063844724740) (lf 107212047810576) (lf 7010564480006927826982) (lf 10182836929063844724740)) (node (lf 35737416622097) (lf 7822338305145354944536) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 954863185017077814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1076488969238724782) (lf 6936741458422261956616) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1089541) (lf 3195139) (lf 7674692288364302270476) (lf 1089541)) (node (lf 10551960982613777399830) (lf 8456241187) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638710399019) (lf 94561490010152) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 122606285029384) (lf 1777815) (lf 1777815))) (node (node (lf 10403045515) (lf 3162419) (lf 7010609506107596963860) (lf 10403045515)) (node (lf 26940786663433) (lf 8855211853688846254096) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015844192414) (lf 94566456131628) (lf 105015844192414) (lf 105015844192414)) (node (lf 1013431976446263456) (lf 1004393987374891044) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44531361882121) (lf 3318163) (lf 6567806592340562624548) (lf 44531361882121)) (node (lf 61026184060967) (lf 900803493189976088) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 102258876825652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 1099000918584492112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671562903) (lf 878301993096364056) (lf 6936768498711723900970) (lf 10671562903)) (node (lf 91882494649641645491191824) (lf 86865713889310) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192781) (lf 8855355991966666555450) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7674692286165279014920) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 6936714440123032567822) (lf 13221601413)) (node (lf 88521357598865) (lf 1080977173353726030) (lf 88521357598865) (lf 88521357598865)) (node (lf 102816351084699) (lf 102258474123304) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 122606285062156) (lf 6510288921) (lf 6510288921))) (node (node (lf 13758472331) (lf 3506491) (lf 1044925284241702948) (lf 13758472331)) (node (lf 90068884532266470469812234) (lf 837748699823554576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 7822320301741961707564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1071979317867429924) (lf 1990891) (lf 1990891))) (node (node (lf 114909770817679) (lf 3309929) (lf 7010564478907416199204) (lf 114909770817679)) (node (lf 97318524510351) (lf 8264925054926368129048) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249052440094493458500) (lf 1080973869248479284) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925293) (lf 8781289765007005958152) (lf 1925293) (lf 1925293))) (node (node (lf 88520954929301) (lf 1008893184392323102) (lf 7674647272159237783600) (lf 88520954929301)) (node (lf 92487031319406406334308386) (lf 783713200876404766) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573265) (lf 109959619084352) (lf 123709085573265) (lf 123709085573265)) (node (lf 64328208916533) (lf 6493893502061884063756) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 8781695092272004923406) (lf 13355835527)) (node (lf 55528894308389) (lf 7600743184681767469072) (lf 55528894308389) (lf 55528894308389)) (node (lf 1423171021246464044) (lf 112155286831144) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1007691) (lf 1004392886386851854) (lf 1007691) (lf 1007691))) (node (node (lf 43432789794823) (lf 3342661) (lf 936842191719497770) (lf 43432789794823)) (node (lf 26941055131661) (lf 8265042144118633463824) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503794375) (lf 1080958477025542188) (lf 15503794375) (lf 15503794375)) (node (lf 1876133) (lf 1004417077522071594) (lf 1876133) (lf 1876133))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 7674728330355460833316) (lf 7674638256168252850312)) (node (lf 131403384938639) (lf 8264979098121896673304) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 837769590544482358) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 6493992579054663139336) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080595987) (lf 1008913530592428078) (lf 7674692309255023198258) (lf 2080595987)) (node (lf 64324987412501) (lf 7379535385880762466334) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855446076609906933904) (lf 7600977402648716738632) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577880247) (lf 936836692819181580) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16779215036) (lf 8781415867995595816972) (lf 77978150488493595035746308)) (node (lf 10805747853) (lf 954870335869190202) (lf 7674728344649111994430) (lf 10805747853)) (node (lf 12819292311) (lf 8855355976573503766558) (lf 12819292311) (lf 12819292311)) (node (lf 974937) (lf 8855446073854818779212) (lf 974937) (lf 974937))) (node (node (lf 900799099506311300) (lf 3244331) (lf 9002758786880050085908) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 900799095143464976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 131949851967528) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 116009483894820) (lf 1040479) (lf 1040479))) (node (node (lf 7600842263877932630150) (lf 3490133) (lf 1098982773421408318) (lf 7600842263877932630150)) (node (lf 11879686285) (lf 711652307498156056) (lf 11879686285) (lf 11879686285)) (node (lf 128106595147913) (lf 8855337970971087274030) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 950363986925699122) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268876947) (lf 79169132453904) (lf 7231970444888118886438) (lf 10268876947)) (node (lf 26941055115281) (lf 7822347312344609701912) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 900822184887844922) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 8560054936911655288840) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 7231979437793722482700) (lf 4630585349)) (node (lf 88521357615247) (lf 927851487487967304) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 900814488306286632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827015) (lf 950356287525617672) (lf 1827015) (lf 1827015))) (node (node (lf 13624500363) (lf 3391797) (lf 9002866873271107174420) (lf 13624500363)) (node (lf 57727649128485) (lf 8855220860888101011472) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592317) (lf 837764092986343468) (lf 4362592317) (lf 4362592317)) (node (lf 827459) (lf 1004399484933111844) (lf 827459) (lf 827459))) (node (node (lf 10035389073414974177288) (lf 3473761) (lf 8560054952304818077732) (lf 10035389073414974177288)) (node (lf 34637770743847) (lf 1080947480969150488) (lf 34637770743847) (lf 34637770743847)) (node (lf 1663051) (lf 1080966172666970164) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 6124949611188743929864) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 8781442906086034505770) (lf 12282159251)) (node (lf 132503030849681) (lf 1080950779504033822) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750363153) (lf 927843786276061242) (lf 53331750363153) (lf 53331750363153)) (node (lf 16174948529) (lf 7674701293364533772296) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 6936768483318561112078) (lf 7231862348606289805445)) (node (lf 15100813465) (lf 116561319805012) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150620029082) (lf 123151745187880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777877) (lf 1004396184787566604) (lf 1777877) (lf 1777877))) (node (node (lf 13758505101) (lf 3375425) (lf 792724804620124198) (lf 13758505101)) (node (lf 129204361732267) (lf 8855274904083629555728) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377215173) (lf 7600977387255553949740) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1004399485067329574) (lf 1876069) (lf 1876069))) (node (node (lf 114908697043081) (lf 3285391) (lf 9002812838871671652388) (lf 114908697043081)) (node (lf 131403519221927) (lf 900803493190074392) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493409292) (lf 1080976068271767604) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974477) (lf 9002677715489687502856) (lf 1974477) (lf 1974477))) (node (node (lf 10805780631) (lf 107212987940894) (lf 7231970450385677025328) (lf 10805780631)) (node (lf 133603213631667) (lf 900806791724957726) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724066449) (lf 1080976068271767616) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007283) (lf 6051198665889813790732) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1122313) (lf 3522847) (lf 801728704534691860) (lf 1122313)) (node (lf 88255274414894044227608610) (lf 684626316653428752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548475) (lf 131948912050216) (lf 1548475) (lf 1548475)) (node (lf 1827027) (lf 1004406080526581774) (lf 1827027) (lf 1827027))) (node (node (lf 87420906365067) (lf 3457353) (lf 801737501433020464) (lf 87420906365067)) (node (lf 33538393350181) (lf 7822338300747308433424) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 95665967759406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 950357389721616432) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3473791) (lf 8560226089090658467876) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 918817891968090136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 918834384642506806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332299202606) (lf 7674584199774221926408) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3959644171) (lf 107214866432052) (lf 9002866889763781591090) (lf 3959644171)) (node (lf 64324987297813) (lf 837756400565698590) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 918844283602698312) (lf 1728707) (lf 1728707)) (node (lf 2023657) (lf 6493992581253686394892) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 7010555458514021908492) (lf 1597573)) (node (lf 87971266199692) (lf 102263037648954) (lf 9002947961154144174142) (lf 87971266199692)) (node (lf 105015642841255) (lf 8855364983772758523934) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 8855392031758801862734) (lf 974919) (lf 974919))) (node (node (lf 1138699) (lf 3391789) (lf 6567833605142233874452) (lf 1138699)) (node (lf 100067236438150) (lf 1080943082922639376) (lf 100067236438150) (lf 100067236438150)) (node (lf 69823216672815) (lf 7822203208151649861676) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 122606956314666) (lf 1826975) (lf 1826975))) (node (node (lf 1187857) (lf 3424599) (lf 6567788577942053109796) (lf 1187857)) (node (lf 6936768500368374268044) (lf 7822131139562495524888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906181) (lf 8855392014166615818286) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960348811304) (lf 1004407183125233724) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14295408773) (lf 927848735286345744) (lf 9002857875967457067046) (lf 14295408773)) (node (lf 62125695672337) (lf 8265096191712208519192) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434569) (lf 1008908577555349562) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 7231916385199915925512) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 9002947933666353479692) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 109964250038344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105016045559979) (lf 1008900880973791272) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 950367282642059272) (lf 1630359) (lf 1630359))) (node (node (lf 42334217707533) (lf 3359031) (lf 747687708834709540) (lf 42334217707533)) (node (lf 10920940892388331913224) (lf 918813493921480720) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1597507) (lf 900814488306450476) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1004406082002976804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724190736521) (lf 3162467) (lf 6936768495413189017636) (lf 79724190736521)) (node (lf 61026049810447) (lf 7379472332187444281368) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772278987) (lf 113254932676660) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 107212585287704) (lf 7674692304856976687146) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 774706001621647390) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912858317001) (lf 8855446063959214129210) (lf 114912858317001) (lf 114912858317001)) (node (lf 8255348851) (lf 7674728314962298044424) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 7010609502809062080526) (lf 4764803079)) (node (lf 303139) (lf 5829855753602429288464) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 1008906378532012072) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 950357387305697292) (lf 15101272217) (lf 15101272217))) (node (node (lf 7527046280383705464964) (lf 3506497) (lf 1044926383753330726) (lf 7527046280383705464964)) (node (lf 837765199746654346) (lf 927820693310537744) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7822338331541218279556) (lf 8265069181109560524844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 950356289807319082) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773257) (lf 3228021) (lf 8560136017098110894116) (lf 97317584773257)) (node (lf 105015105904807) (lf 1080947480969248792) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1080977167783411764) (lf 112713566560397) (lf 112713566560397)) (node (lf 1679533) (lf 801728703729385480) (lf 1679533) (lf 1679533))) (node (node (lf 10268876937) (lf 123158389325864) (lf 9002857881465015205936) (lf 10268876937)) (node (lf 133053122240658) (lf 1008893184392462366) (lf 133053122240658) (lf 133053122240658)) (node (lf 132506252353737) (lf 1080977167783411776) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443547861) (lf 7231790286609372577804) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 6125057704176870785044) (lf 40134926082057)) (node (lf 11544076420) (lf 6862900443329807499280) (lf 11544076420) (lf 11544076420)) (node (lf 35738356244527) (lf 954873077803057192) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728715) (lf 1071979316391034894) (lf 1728715) (lf 1728715))) (node (node (lf 96216999387271) (lf 3457357) (lf 1071953479075741744) (lf 96216999387271)) (node (lf 11068316686594672508964) (lf 7822347307946563190800) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 44535120437257) (lf 8264979110216524578862) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1004407182319927344) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3211649) (lf 6494019617145101828134) (lf 12013723795)) (node (lf 1450033) (lf 1080947480969347096) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1080963973643763766) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058031) (lf 6272640657369000624136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1532059) (lf 131954482479156) (lf 7231979464182001549372) (lf 1532059)) (node (lf 11363716799950764670996) (lf 954849988058808350) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 927851482857455688) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908953) (lf 7674584201973245181964) (lf 1908953) (lf 1908953))))) (node (node (node (node (lf 1204363) (lf 7584096321) (lf 9002803818478277361676) (lf 1204363)) (node (lf 103364831641740) (lf 113262784528448) (lf 103364831641740) (lf 103364831641740)) (node (lf 1499289) (lf 954849990877544478) (lf 1499289) (lf 1499289)) (node (lf 1777875) (lf 8855446078252865290324) (lf 1777875) (lf 1777875))) (node (node (lf 9597722763) (lf 3506479) (lf 6936777493816350752788) (lf 9597722763)) (node (lf 1035927981531652230) (lf 7379472327789397770256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 105015911309471) (lf 94562295382060) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709958062288) (lf 122607493185586) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 26939175854089) (lf 3359067) (lf 8560036937906308562980) (lf 26939175854089)) (node (lf 26941189349391) (lf 774702701744554008) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 1080959576537169966) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1071979319612260414) (lf 15638257865) (lf 15638257865))) (node (node (lf 3691192343) (lf 1080971122617221136) (lf 8560226090190170095654) (lf 3691192343)) (node (lf 62126769446929) (lf 1008889887871205400) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434513) (lf 8265042167208377647162) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 7674647250169005228040) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 792721504877281294) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 1080976073842098252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393259) (lf 95661806960680) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 1004417075240370184) (lf 6510288981) (lf 6510288981))) (node (node (lf 9887797121270128132100) (lf 3522871) (lf 846766900637040676) (lf 9887797121270128132100)) (node (lf 58827831877675) (lf 79173293342736) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663171) (lf 1008900880973955116) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 950373881590972452) (lf 1876163) (lf 1876163))) (node (node (lf 88520417992841) (lf 3342691) (lf 8560081973902582349860) (lf 88520417992841)) (node (lf 61027123585039) (lf 8855211858086892765208) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679437) (lf 8456241204) (lf 1679437) (lf 1679437)) (node (lf 1974507) (lf 720654014831771656) (lf 1974507) (lf 1974507))) (node (node (lf 1261056275853262868) (lf 900827138461597726) (lf 7231979454286396899370) (lf 1261056275853262868)) (node (lf 32439284441139) (lf 8264916051025648255006) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573321) (lf 927851479636181056) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 9002947931467330224136) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 8781496933888400261134) (lf 11208302727)) (node (lf 1351717) (lf 6862873421732043227152) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 1008908577555300392) (lf 35738221977645) (lf 35738221977645)) (node (lf 761931) (lf 950363984375562252) (lf 761931) (lf 761931))) (node (node (lf 25840603766799) (lf 3195205) (lf 801734202898137130) (lf 25840603766799)) (node (lf 1053944579064422538) (lf 79173293441040) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1630279) (lf 8855392013067104190508) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1004406082405629994) (lf 15638241477) (lf 15638241477))) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 7674701308757696561188) (lf 6493974569610265067656)) (node (lf 131404458746027) (lf 819738703521300504) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432077) (lf 116556688949300) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 1044923083607834632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14563942553) (lf 107213926957100) (lf 8781505959779352690736) (lf 14563942553)) (node (lf 33538661834773) (lf 819741997895434270) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855446076609906966728) (lf 116556688949312) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523800631) (lf 765699906978791436) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 110510650499207) (lf 3211559) (lf 6936714443421567451156) (lf 110510650499207)) (node (lf 125355869642884) (lf 7822131135164449013776) (lf 125355869642884) (lf 125355869642884)) (node (lf 35738356211743) (lf 112158642372648) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 950352989795991572) (lf 1663131) (lf 1663131))) (node (node (lf 113811198713999) (lf 3440975) (lf 936846589766008882) (lf 113811198713999)) (node (lf 11611234469) (lf 8265096187314162008080) (lf 11611234469) (lf 11611234469)) (node (lf 99135164195684672269221896) (lf 918829986595995694) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1004417077924724784) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 684626312694005776) (lf 7010555472807673069606) (lf 46730922074131)) (node (lf 62125695688749) (lf 8265042148516679974936) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405532717199) (lf 8265060179407863906358) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796782) (lf 7674593206973476683784) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12550627475) (lf 918841538581725238) (lf 9002866895261339729980) (lf 12550627475)) (node (lf 11437512784544503578662) (lf 7527172388865490616350) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 1008916276150272072) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056435) (lf 6494001588452941152268) (lf 2056435) (lf 2056435)))))))
set_option maxRecDepth 524288 in
private def p35895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b493c531982de3dbc15293118fe63eea3a1c16f1ede1b641f592191f4e0a841868f98883721c415c816f1ede00c471d8e3f26223eec37f93191f3e106c3a1931d1f7e0fbc7a68407053a486c034806b0f7b1ef498fc7f70c754c763dd87510dba1c9c3f88525097a48b23a1c6df0dfe05bc7b78e3b1c7e1d0c7df83eb07de3e9c7a68407061a0a6414e921b00ca01a43de83710a124c6e3d087268e871eec25d922c88371bfc0b78f6f04ae38ec71f82750d9e1b6436d8fbf1f6e1eec25d86cd0e861c9c3f58509083601a414e5319a6223eec438816f1ede00c412b9313262f09d436c93158fe63efa989c16f1ede4af61ee83e525794c46438816f1ede00c412b86d5243209d41578f99061a4c22987c06b05394c36383863aa617012c92a530982de3dbc7d3927907ba0fac7cf8fbf080e4c1e3dd921aa60b22944a2c95d128907fe10081ff00494c0e12d887d11160a2c00382c4a603200c22952ff8e563ef297ec6c70efd208e411800ea5b70cac1d152af85fe4b6a71ec827001d38e63dd8fbe924b096418c828905160fec02c8faf06ba3d12470c80b014120b679c82131eb91ede25d85418ac21372264c4b90dae17dc264431d8aaa1a0a0b7c41725da3e9c9578fbf25f2005401380451e7201347db80491e9a17dc36b831d256a3e6471e8e3902de11a423384ad08463ebc2a092fb02e23e7c2a2c40507a515063da87b91f3e10141eb416f8bee1b5c25c88cb105a214c47089570316063426384c90f9605b40b786490a8a15043db866d124a218e0e1883b9076218a97dc7cb0316256e41a895aa5f31b9c13e52f78976137297ac06b0c754bce37c872691c7238c978c94f12b14bbe022831304ed4bb6373831104f14abe95782ff25854bae032829aa5d3258c45152c581521e12961c6eb04f14abe37582791f1a1bac1888fa7255e108c2148f9f2526005413e52af86263ce41888fa71f1a096c375831d256a3e6413e8011258612cc95752c39f1a4ad47cc831924d20c8414d87031f790c76962831d08464a44373827d002a4b0c7df929305fe0c447cf8f8d08523e9a961c6e704fa01247a6929107da4b0a943d28705894b9e0ba9292a5cb258443e52c584b63e34412c6e705fe09e218ec31d082f0b84948431da56a3e64373827904fa0c4417f801500923e9c7c68f4d07da0f7c7df8f9f0f760f5c18e84171116209496252e3a54a0b1a970c04d0dda09f296fc28b00b23d12962c8c925894b764168880a5b7004c95052d9862209fa96bc04925ab1bac13f52d38afe1a0a944d2891f194b4639792bf8e621a0a20bd2b5257e3e6218ecf8d1f3249a418e84171f5d4b3e43e896111414b3625f8682a597007c16e52c98872215a963c6eb0f7609fc00a83d6a58b12cc23252bfa57e0c4c79c52c386223e9a960c04525414afe04d82e705814af67d392bb901a3efa95cc96311194ade1a182d8a56b0c2494852b382e20f1219cc32f06723e32418c83111594ac639982daa50707dc227433986320cec19c9282a55f026c176846105824a9446452ad901a3e9a955c04504fd4aa625d804d0dda136a42bc73305b920d641a8856a54f1b8413c52a592c2222a951c04925431b9c13f529f90fe258c454529d82a23d7294dc2151f4d4a6679c820f1eb94a5e929821c9087249c4215287a50e222a94ac84112ba2382943c825250d4a4e3dd83d8a5231b9c13c528f809a1bb413d528d92ba21d2945c73d015e0b72944c4391f4d48de7a68e3b1c7e3dbc93c83ef07c63efc7cf87bb08720f6400f8179101248dc16e5287907e02fa942c82d12761ada941cf451f7a02a439c82da8d43192c350528184b60164198828aa4ff212493ec96910c949ee2378dba822707dc401846f08a104460888019022549e67b78fa707d23d3293ad215095e481a7ced27924ea3e742d1858d15f549e693c8f9d15d216445715279a4f237b42c98df4a4f316ac2cf8de6a4ef07cc0fb83d8a4eb16c42d285991c0d3e765768af30b2e2b827c8c0550de60a2a7c4cf891f223e5419a8f9c9f230c8418e8fb29f133e147c8832b1f1149ce310861f03ea49c60578682814f188430f80a701561a0a937c0a90e660b7a936c619038149ae4aa88eea4d33dfc7cc831b1f19499e07a925e96930e7c1c38b48a4cb0aa41508f70a4c71a4c7bac6550d453d3e9318f4f07c63dd2931c3e707ca3d22930c6930b7214cc2c1525f83e208da92ec6952489142628b85090c75496e39d82daa4b31cd43be525783f60092296c6f30519149e29686230a4d495625d86010dd2137238ac6d10e291cd639b87350d05494e0f981f500494946495871992ca242a38bc7190d521c5a927c5310a91240e29c8588907320e4481524d8ca61a4c2df869ea4971a5427285330b6e160a924c803248f0b2c2368450a48b13942c352438d26172c34f47858e720b7a3c1c7850d821e0a920c471043d48fe0e1923d90ca25a442c523b90da24cc4b8523985ae0b6c0fb873b246f1cf4341443d887a113605682dc88971134340844aa46b1bc4395876aa46706b40fc823ea4631b0435c80cf019a1d62917c7450ea61b32916c7470eaa1b32915c1fd047148a623a9227877e1002912c1830381488e23f921ea44307c411c521f8346089a050c0a1014a1a0a90ec25b066a109c161521b82ea0f5a90cc25704e1) (ReplayFast.packedGroup 6 0x3ce494e80d6a66720b41468423064638ec71f885326664afc3ac5333830e4cc635e83d690a7026c0b78f6f00623e9c17482570f5a1e943a5873f1f763ef4429872b058e223c4ae8875264f09d41389309263920b6237828c830f0a340b78f6f003e00540bc8175030e4c9c7d38439105a3e32993c2e1051a0c8c0b78f6f1c7638fc22b82f505d23ce47c68449258a035c0a88218a58b1564341485382de3dbc71d8e3f0db61b547db8fbb063a1eb43ac418782de3dbc0ba8f4d006a0a340bc816b0046005421182571c7638fc9628fa724f2061c7df86e31006119c465895d10ea214c13a818b0db617d4993418782de3dbc01a82570db2061a996c4e70a554c8643a895d1196119a962c16f1ede05d47a68035051a006c2118323265a10e421a8f8d1f5e49a496283ef25754c761528f7ea58b05bc7b7825704ea21c44b0888b05860b04395809d061a3ef47a28355192149a618c832f12b30a5c7bf428da63a05bc7b7825726420fe420284071f5e3dfc4ac926926623eec36a86f3054a09c4438896110fa0a34144805906320cbc19d8f451f1a4b147de5331a62a25640b78f6f07d60fbc7d3932f9e9a4c8e1088f5ca4d305bc7b7803500623d3479c8175042a4a4c7d383eb1f7d256699084071efe102c204931d02de3dbc12b8e3b1c7e49a41ec92930d7a1b2c3df8fbf0db2256413a826f004e00e401a8031054a3edc7a68f391f76142410484d90aaf155c341495990ee253c4ac8600a4d34c842038f7f080a3ebc205840907f24c741918015004605ac0ba83d11e9a49a47df816f1ede1fcc7dd82a5184e312423884af1f4d49a60b78f6f006a095c36c827510e221d443b896112ba253c43e884110aa062c2fa85f71f6e4c8c35d86df1f761bcc152926905120cbc7c6532382de3dbc12b8e3b1c7e137426d853f0a123eec37982a50a5a0a240038339017e035479c5321a63a05bc7b7825707aa0f4c3dd816b02ea3efc7a686d9006a0fbc0c3c27510ee253c42a81870372108298ec16f1ede0c8c3de8f8d05d23e9c416c2eb10591ef61708e3b1c7e4a2c3de8fa70e66202c21e86828f7b05bc7b782f51e72028c39987bca5d3016414752df865e109c16182c10d62001c147526982de3dbc12b926905be007c05483db1e8a0fe402c828ca4d305bc7b7825706320d1c96f47bd85f60b723dac4e9004918063da816f1ede1b643e44469897217dc26343239f3205bc7b7832305423dfc20382af1f761bfc14e806900d6006c71d8e3f0f7a0f5a191cf990646101c934842308d23e34300829d02de3dbc36187030dfe3ef47dd86d526391806211806525d23d143dd86011f7d11a67cc832324d24b2418c816f1ede0d6c1ab84391f7a3ebc7d382ef0f2611a2964c40725924ba414b531d82de3dbc12b82e306421cac161888f12ba21d4138803524363d32974c40700360f5a964c4070d860a62300c16f1ede1b6412b831f05c60274160888f12ba21d4300826f04e23e9c1f79320a4d30c8c20392c9263a49a2964c323080e1b0c1ea52698646101c14e521d8e564872234c601095a21cc97483a286473e647bf846906320c94934832706463d147de8faf01521ce422082de88d33e640b78f6f04ae11a44b088710c023e9c964932d264609c2996c16f1ede4cae36c92baa59305bc7b782e105e20b8c79c8f8d01464b22994c16f1ede4c8e01a932180623d3410a8f388c0305bc7b7845705de311c7df87bb0e8605bc7b782571c7638fc371854104da09c493c86db0daa486c7db8fbb081612ec02586010a12136a2a0c6e302de3dbc0138039006a00c47db8f4d1e7212ec3008540988f095c36c83eb04dd11a67bf8f9908d2222c43e816f1ede095c1fc9321080a0a1c37786a90d621bdc7d78001000e01647de8f45188e09c416288731f1a258c39c83610152228c16f84391f4e12b41d187890efd311e0b78f6f05c20bc417782e31e723e9c7c680a308720d8416b44699efe3e640b78f6f08d20f4c1eb87bb1f7e4c8c0b78f6f0db2108c12b8c471f1a110421c8faf1f4e12b41f58c3d04dd311e445887d05860b043588007051511a64458f9902de3dbc12b8015004605ac0bc81751e9a00d42348c4707aa1af43df87bb1f7e1b641f7827310ee253c42a816f1ede0fbc01a8e3b1c7e062c2fa85f7264f3edc18e84dca64b05bc7b782e105c60b747c64c4782de3dbc623932385de0b8c9444c47884605bc7b78f4d006a095c1618f8d088210e47d78fa724f212b461e826c88d305bc7b781751e9a00d4445887d1efe3e6412b86ab0d620a24145800700b23d1423484230e523e3422084391f5e3e9c93c82ef095a09cc61ec87508c3257446584608e53095c17182c088d31aac394816f1ede05d47a68035003e3e6412b83d50f763efc1f7827310ea25744658c3d188e11a47c6872b1f7a0da47d78475189111a61ae82dd1f5e0b841818fa7095a11a2990c16f1ede095c1fc84071efe0a84144441b813605bc7b780311f5e095c438841b058a0b043558423084e10ac90c8fa71f3e0c347cc82af05423eec7bf86ff080e0a7498ec01b07a5106e438816f1ede00c412b841b04ea4c6636c86d510534c447df4743881205dc1eb441b88363dfc446882910fe21c40b78f6f00623ebc0b78f6f04ae1d0c7df931924321aa414483f907f63e7c3dd921b07aa)) (q (ReplayFast.packedGroup 6 0xd943dc86b684c705bc7b782691f1a00141718f99030e0d2c7bf82a51f760d4c7de86f70e560d447a2809d00b20bac79c82e91f4e09941318319012e3e7c12b880d1f7e1ee41b286b7127e23344428837051e0f0c00743658dba38ec25b84b91f6e158402384d909ba145c10a860684d3061c0b78f6f068a0d5c7cc82a11efd00160c3816f1ede095c002895d111e25647cc82a11efe0d941b1882c800b061c04b8f9f02de3dbc43a893b04d2106c1a583531efe3ef4152872b0dee3eec98a825707ca1ee40028274883709a44558875030e05bc7b78f99055e3eec04b8f9f02de3dbc12b87f31f7e0f943dc8275000600d401883cb1e9a3ce4214929a84d322ac0c380971f3e05bc7b782570d5a1b641338fbf04d23d340b883cb08524ab2134c16f1ede1b647df86db1f6e061c13486ab0632095c02592550a7e158479c809b250d061e04b8f9f02de3dbc12b81871efe0d2c1ab836506c63e647c68fbd1e8a0b8c414888f12ba21d495e400184ae21d4440827100020a1a0c3c18708363e9a0c3c9251f1a025c7cf816f1ede0f7417481868837025c7cf816f1ede24e496f8187924a3e340b78f6f04da061c4388f4512c20da420d8fbc927324947c680971f3e05bc7b7825705c63e641a883531e8a3ef439586f7250221f443f896112c621c449c92e3101a3efc36c87b904e6001600286b6a5c7025c7cf816f1ede4b7e1f292ba924b025c7cf816f1ede0d141af8f991f7a1bdc492887d12c221c496f82f105de3ce47d3843725494b7e04b8f9f02de3dbc95ed2bd04d94ade79c92a58e66028c18282dca5131c0c3bf5279815a1a0a7aec345188f1ccc16c495986a64bfc0b78f6f04ae0c641a882c5013a3d124abc319068648747c6426f8cb218ea136c16f1ede095c137826d26523e9a41fc733256d106e395841a905b3ef47a288298e560cdc04e82c4888f0d3437f92ea84df05bc7b782571051061e02c833104ae20b414586a90d6209bc0c38446905b095c43e887f12c2258c438888d04de1aac2234829988e09b42a08fbe8c031be43bf4447813a0cc4162441b86661bdc981433980d60a6a191c0a90c010a36371880e812f20b47d38097080e3dfc2028faf051a0fe4191816f1ede095c71d8e3f08363d3493c803512ae3e3422384491eba20a4170883f06723ce405192c50e660b6c1a483471f7a25647a286f70eb2016436e828f1f7621f4152896110e209ca414c16f24f23e9c211932110513d760b793191edd20a60b78f6f1e9a00d493c82571051255e0b78f6f1e9a00d493c8fa704ae0ba4952896110e220a64148274883720b47d38097080e3dfc2028faf07f20c8c0b78f6f04ae255c17082fd061e3e3479c832f254a258420d4957905a3e9c146816f1ede38ec71f92891f6e4b7c7c682e91c7e38ec146882d25123edc96f8f8d012e101c7bf84051f5e3e9c1fc816f1ede095c952896110e2255c7ae8829a64e1b64414495782de255c7b752df8096111c224831d24aa203a7aec82d1eb94a264168fa7012e101c7bf84051f5e0fe40b78f6f04ae1b6c01c92891f1a0ba47ae887112c24a9643e888b25bd3d767d3816f1ede095c7ae521d82de3dbc1748257243a0b047de809d06aa3d12944c097080e3dfc202882d051a0fe4191844708924a2441f9298a5131ccc7d783391c7638fc99a816f1ede00e436d8fa704ae0d241a38fbd1e8a1bdc02c828f10fa25844388f5d84ea4c9c1f588289c731ac4147495780624a62472cfa7042a3d320c3d2a510e1025e146818703ee025a163c7bb07ad061e0c380bf8f7e0f5a04bc187051a0c8c0b78f6f1c7638fc163853f063a4b147db8f390db600e404b883f017d214e49388e4907f05bc7b782eb05ea4a2205fc42302de3dbc12b80bf108220fc4ae896110ea222c13a8e3907ae3e9c3618439086a3e347d782c106320cbc14c8f7e812f025c04d80991f1a3d1417e87330c030d1c16d42c7830e0a34211832302de3dbc12b885305c20c3417e830f1f4e11447c68f390062026c9718601266e0b1c35586b512ae3eec993887512ba232c2338e3982de3dbc1f58e3907ad255e0b78f6f00620c8c1dc81170fe602e47df884107d625744ab87c88c03223c4ae89571eba061c0b783d708421eec0ea8fbf24f21802971c2fd1f1a0c3c79c809b02de3dbc018830d05c2095c3d687a51f763ef4993872b25c621c2429ce3b1c7e214c3999331266b49c416d5331851a10e47d387330882061c191834306923dfc4ac9330a4d34b9443849599f7a3ebc0b78f6f0f5a3eec15284af102a31c2429c28d02de3dbc7c6885305d211bc7d3485390a6009c0088f8d051a108c191926908a2256499a887112c2222c1da933782de3dbc12b831906a64bfc1615335830e4c9c7dd86dd0eb24cce36383d692b305bc7b782570f5a1e947dd8fbd264e1cac438896111160b0c18c833312b149a60c3828d064605bc7b7843507ae3ebc35e86c30d8e0a743ac8f7f0f5a1e947dd8fbd102a0a9461d48539f1a061c146832302de3dbc71d8e3f26660064429843507ae3ebc35e86c30d8e49a414e875911c21e943418f391f7a02ac40a82eb06ea3272993c16f1ede1b5412b932690a70c8c1468f8d2666108c99a8f3910a64ccc1919335030e3d741dd8145016214ec998d3310eb14cd671d8e3f01414cce7c683232666) (q (ReplayFast.packedGroup 6 0x65410c452d85aa1b3228bc49f036648aa26ec193031e0092256c6930d45118e272852a88c31a4423c81eb044d10fe1df83f48857141420dc90b07f7259447543c9903a30da1e3c5fd037e0f16485896510b50f0e485896510cd0f060708132874f1f3c3e986cc874324cc436436590ca25a446743398a761a0a180c6930d410b26323869a84e300e413842c38c9a1812144c4cb0c0909b639c877e84cf1b4438842638e0e4c3a006c00d082a061e31d87070671003614c800b8fc64c32004c6c702f20f62002c6c10007017c14d4001812e3e7c0b78f6f04ae00347cc818700020bc41778f391f4e08547a6803507c605c4001800504e621c44b088a707961ee495d4005801a3e640b78f6f00020bbc9958fa6800738fc71d800d1f3205bc7b7800105c63e341778fa705c21ccc21e82f11e724a9421f92c5055e3eec36e87590f4200347cc816f1ede00041778fa705e23ce41c680971f3e08547a683e3000a3ebc7de88151a7d00060c3800d1f320c6404b8f9f02de3dbc12b800104c600247bf80031f760abc136887112c2222c45382670796002c0b8872906ca3d32133c263001a3e640b78f6f00063eec157826d10e6258c451887112c2252c453888b00123dfc0008187000a3ebc18c80971f3e095c35a86b305863e341ad83591f7a3d143c7876902360e8c2408f39095a4acc4724003801a3e640008263051200147d782671f4e12b40048f7f030e0c6404b8f9f02de3dbc12b82c91e9a0c0400184631192258444582c306cb3e341ac8f4502364a62001c2570d561ad40014301801a3e6413180051f5e099c7d384ad030e118445542c984c60a240b78f6f04ae00d498b428984c600147d7800d1f32099c7d384ad030e30f2143c93310c1099e1318187001a3e640028faf0962349c2368c9e84c7025c9898f9e800300347cc80051f5e12c40004009801a3e640b78f6f0542025c7cf80051f5e0fec0c3831904ae09b4438896110fa229c1438009078900060c3800d1f3200147d78319012e3e7c0b78f6f04ae098c7a280011efe0d9c1ac8fbd1f1a1cac161888d12c6228c3c983a680030fec15083a1114a2574133800084c700347cc80051f5e0c6404b8f9f02de3dbc12b82631efe0fec150805907424b3c1434263812e3e7c0b78f6f04c60f8c997930884c7061c0068f99000a3ebc18c80971f3e05bc7b7825705123ef41ad8f8d013a1ca4447888d12ba258c43a88ab1146098c7df86d90f72000e13a800307950a2612b8793102a0e9c45288a112ba258443a88ab12960a2413a800307961ad4359876885131aa4355876884c700347cc831902de3dbc1d082af2621061e0028faf012e3e7c2158f8d030e0d64006826302c63e640b78f6f1e720bc47a2811b05120abc7dd86ff1f5e025c7cf842b1f1a10947d384231c7e1ccc181843d05ba006414e8413047e29cc23c8a9c851300347cc80051f5e025c7cf842b1f1a061c1ac8f4504c63ce408d816f1ede0bc40b184251f4e0c0c54342658dba1d62131c0051f5e025c7cf842b1f1a108c9524187800a3ebc04b8f9f08563e342128fa7084600347cc831902de3dbc12b8f7f07f60a840c38f4506c23ef437b828910fa258443892b702de3dbc15080971f3e0bc496f826c830f00347cc816f1ede3dfc15080971f3e00147d783fb084a3e9c2158f8d08460c6412b80d900b20dcc143873910fa21fc4b0896310e2209c0c3826d0782098c79c8031013209c4357800e84c7028c18082dc830f05bc7b782f1264a028c79c400d800a3ebc18c80971f3e05bc7b7825704c63efc1f286d90f720034211842b1f1a0d1c1a183491e8a3dfc7de805907f61bdc147887d10fe25844b1887111520f2400187bd04e9003604b8f9f04c63efc3dc816f1ede1b641f2831904ae38ec71f83651f1a061c7bf834f069a09947de8f45013a0b24447895d115624ec1e383cb07f2003435b86ef0de20a747dd806b00d21fbc98f418786ca3e3404b8f9f04c63efc3dc816f1ede0f940028faf0632095c1fd83c7115a253c441889107863d141aa8fbd0e561bdc0c343c3813a016471c82c886cb025c7cf82631f7e1ee40b78f6f07ca00147d7831904ae0d1c1a183491e8a3dfc7de83fb00b21bdc1e3929f051d099e35686a904ae2204455828904ce0f1a131c16f1ede0d9413186d526210d960028faf0632025c7cf816f1ede095c35882651efe0fec1b28fbd06920d547c68f4508560164147887f12c6223490e92ac86cb025c7cf80051f5e0d9421292ac86cb0c640b78f6f04ae09947bf86b1012e3e7c0028faf07f61cac7c683471e8a0164147887f12c622a417e86b5078e0f7491b93231f4d09961a1834f25fe3e32131c26304ca3ef41a78f7f0de64c42132c6f12621098e2a082651f76098c9564269902a1e2c3b44263800a3ebc04b8f9f02de3dbc12b83dd04c60ba47c6834706863d147bf805907f60a94296926904e509962a0816f1ede1eb44068fa704c60bd479c82e1253a0eea131c0971f3e05bc7b783dd000a3ebc212831904ae09d4438896110fa222c16189571f1a3dfc1a383fb25d23d120c3c28f000e0b22002c31902de3dbc12b818704d23e3400282e305d20bac1328f991f4e3ce41a5835106a63dfc7a28fbd054a027439586f71f76098c164888f12ba24ec3f980971f3e05bc7b782571f7e) (ReplayFast.packedGroup 6 0x1eec3a148bf8c9a22fa919c1f1048248ae0d38238a4471a4491152218cb64c627cfc5c1262d0b0e2f682c2899300dc264482984b620a23b4c6970ed13dbe34b925e92071a5448144d58976135226dc4bb09b51f062f887c082f717cc0bd46a58d261a9234fc6930d3d18262f686088c0b17b4302453d897e14f226bc4bb09ad136625d84d88b071a542c146a78d261a9a277c4bd09dd161634a85848b031a542c045878d2a161a2c4c6950b1133060b78f6e812f025c7cf423d8d2e08f261ac697244108de34b8236966b1a5c91542398d2e08e211dc697047523ee24f925491df194c92148658d2e48ca42ec24d01920304301c02509ba06940f145fb8c0617ea351c69304a230d2301c693166a0f2432a88a50d461a7c54e82450b1601c45db86910c0630ec2e885c5196e32e465d864909c214c4070856b11f625a442c934a8c070f243498655114a2a74660839d166a01c41dd869f0d4609145db819d10ca024c7178cb70e1a3e6c324858b2696217442f87f312be255442588ef0266141407084c11976180c2dc92e290cb1a442c592430b7e32e465d853101c204cc424896910ca23ec115856d102a330a9a5c2452696070a9a8c17d042d4d3e067821aa6834d04660534d8366128c11fc697047d4d2e0ce8bb6812b1a5c04a45fb8bf632fa9a4c4e70c754d1e34b8769018204dc01281ad24bd4d160678216a62b0894334856aa57b13942e1852a921724ac4b2890b0bd617e43e187f892af00f4048887580360662303c19f0593191c34581c312ae0b222fdcb350792277c43a8cb700ee4af464f8421262a1f9466188191982181c2fd8cbc8c0f17b43ea86070c061fe40cb86df26871d3c26c52bd966a0f2443a8cb700ee193c65e8c9f0306330c40c8cc10bf71a142f586470376216c4b2890b0bf6130c95e4875966a327c21087e51986206443a8cc092630674498531582fa060c98a48758cb21a2c4ef8725267e1f5443a8cbd12161a140c1896510b624ac0dd82c900de162c29584e70e7e0e9a9a0c81919854cfe32c87250ff121d632387c30faa32f42f5868510e94cf601d808aa677056404953398b9e149299bc0c9032e085a99ac2190436065c0c8933181820092997c69509ca18ea995c59d19754ca6461886683f71a5c0fd53278a1e18ea2e8c6930ba10fee270924f09fe0fec47a44fd8dc21c9a07ac41b09f903be07780f500494c96348819d044d4c8e2868092a64320043ff86cc91db257c476531f8d9a0e9c98dc7e10ff12e8e25a929d038521b63a58ba28d6b21b435a84b4a633069c123808903c54c5e3bc9244a62b181c65e424b8d26092c61a531381661532988d2ad11d1491634b810924894c3e2f585faa61b180c45f84cf0eb14c2633b863aa607138428152ff8c9e181a974d21f19854b8e65c84c3197920ce007892710654b7e0ce81bea59f01c40e1521f8d22126490f52bd8e9e32e295dc691092a487a95bc63703c54ace935885e921f24cc487484f91b6213a7c1c93b10953dce7e08f73054a3e0a956c96911f54a7e1cd8399154d07160388075166d06ee0e28611037538fe24b928084931a4c1248e3ea53b24ec46946078bda181a45fc5ed117d0a262f6828892a725544a9529b8d061cfc3a7853ca5331f8c38d87f88c0f1f5430352879f2a45fc1519138a5030a0c20152678b82497292ac697036607f411f52378a661a0a90ec0d304393efe0ce83c68a2f1a5c28b4fbd8d2638fa7dbc08300fa00920a1c69703e208dc3b480ef028613740f14f8d83d63dfe2008f7588623d3645c88c392ca230a7a2c5eb098617e279cc03b01ad22de4b488b69c7f195c3514e3b89c2244e4b489130c3938e61de8400987b11bc2274c3b8d26175c329869e91b3236c46c4c3992de24064aa8900986f01cc0e14c358bba1a92619c6ff0e4d30c60508024985f00f403e925309ba30b6060821a98571c84614c7ff101d309e2e485868ba3174434f47218e422e8e39f86cc963f01cc0de4a878c8a16bc34d4a7381fe492a437c8db10dd259e340880e92b321a420088bb92be22ea4abc92d1277257c42e46a18fc615063f086cc879330b41e48ba30d4230a420f8b1f033a150449d8901127e2554615886b08c11a862a0893b120224fc4aa8c2b10d622aa1e4c3c9185a1a8461d493f900611bc407493b98761a3c40e881b186e30e434986550d3e162c2ee85d10b8a175c5438c31186630bc29880e109c215aa49cc61d10b225a448943c9985a0f2461d4827904e2192498c6470d1607ac4468226924b1b7439348e5866e4752464c5ed0c0d22fe2658602915b033c2de85330ac522ae0d18460915317b430148a7926624c2452c2510d45228639687a104c922460ba83d2911b48f40df488b833a118204ac2432441024e04980110129220e37c86dd2635220622b880e90fb01cc27f4875830617f2430c3bf23c915062a08c3a8793498c1e44837833a20b60c183c6904f25a449447698362499a0fdc1fb01de08da2a0c541163e1da461645418a822e8c61684870faa30d434787c30d5a309a1e3c6430bd60f1a3dec8db117d1da635783c88e5324c435ac93311ad1abe349824f1ee91ab62f58643033a060c0df885910b625a44b288651216089c33085fc8d5725a44b34541985a1504350c81d048a30da2a0c6971eea30dc40e8c2c8a77)))) (q (q (ReplayFast.packedGroup 6 0x2cf22fdc8e710f5025e04b85fb0cae12b42fd824f012d32ee37284d889df13bc31d4cb98bf24d8c2a74cb78d12493c9b185f892a325442a64cafa76a0892654d27d04512a7637484d4812f17ec04b89df832a4bfa4b2c74f0e96136219cc4e50b01025e04b8965067232fc65e868502fa18fc4ef85fd0e3224ac54e869a993f14c448e4a9d996e17ec2d785950b422a7465d93c71971277e2fd89df0f8624fc32e9299083e224464f874b2641327e39f874b176f1b343f087c0812f259419c8cbf176e32f465b874f1972130c342863f012e17e448688f71212230445b83c90b424c5c65785fb083e327c65483bf21661f3c3e983d504f213546619149091a1f7c3f983ff054a47ca859d317195e327c2fd841f19520efc65e8cb71972130c661874b0ffa12342a3827909aa19a48b690b307d210c204bc7c30e7e0f2465b874f1972168498b8caf0bf6277c32e841f2532327c65483bf22ce2a7403a874b0d9a4c843f087c10ff20f4c3d5801b002a023c04b52e9808e135a8b3cc9f0f8617ec32e9299083e1cfc65e8cb71972130c98b89df0e9609e426a86cd26421f843e087f907a61eac00a81f326a60fbc8b34bb7997a0ce465b8cbf12ca1d3c65c84c30d0a18fc2d0869b12561c642fc87c3125249f42fd8241127e2edc65781eb0bf64ba420f8ca8a79b1ba426d53cb89c23e429e4c0f900494f1e0c988ad0e9a136a9e2c101020a00929e1d25304314e4e2709392a783209c34d53bd834e07ec3b484dc879f0f3c3e0532b8f8624fa376c6ed25ed0ce64b28cbf06724cac9de53bf8b521a6a9dec5fb010e020404481d70bf6107c65489df193e494c10b9317195e0efc3a780d7003e027c1e993bd034e3dba9decca9195e330c24684a721f94cae0ed85fa921724044974339997a1d3c485833926554ee69dc85fc8673162c2fd817d0cb61a1431f89df0e4a0ce429484c127774c3c9dcc719276f24ac34d53b58c3215aa19cc1930c6a18a431784e909ce4cfc26e92530fa60e9c9908338a65717ec32d93138e4a14ac293863526164cfa485ccbd26261d3c65c85fb0cb6078c0d38bb72656176c4858a9ca657196c0f186370e4a14aa989c5fb197a09041268bb7153a1d3c65c81d5121716a431f86850d3624a4956892b11ea49f448585c1197614c4070856b0c3208940f281eb195e11bc989821c921717ec32d86850c7e1c94485852b0d361394995490b8bf6196c392852b0a4e18d4260890aa767122c0f592548c0706a430153b18eba15bc2b68619275f19a411253ad89ca17920a1c1a702854eae39687588857130c344842b261d4ea62499324a74f1f0c2fe41c1833e07029d2c04709b14d460599350a70724ec9c153a3820e3dba9d0c09f01ad4e7e2e0937ea7331384070939927054e7694f85fca73706cc7b7539991da140a9cbc8ed09fd4e5630c81c2a71f07dc2378803271d4e4e070894ea7232404435538f901e1a0c37187310eb14e362af80d6a7170f140dd538985a611429c3c0a101ad4e1601e808c8837141420d85f8a6ef031c9bb538390d223fc4a741bd8c9e4bfc3ea817d115206f4260861909fd4e0639a857f0a794dfe2728582a6fb4a649bdd321101d4de60cf81c2a6ef14d42b1537589c215aa9b9c04109ad06be0da81aea6e3195434f536f8c461a7a9b6c6e525ed4dae4058682a6d348f4112536789864c3c9b2c54726c723dc486535b8ed204f406080c926b503d634484c301ea4c3a9b0c64b09594d7e064821ea6bb1954262535b9ede4d660d68024a6af02c401253558dd213629a9ccb70bea4d1465c84d72697130c85853478ec215ba9a0c6690ad54c6636a9218a62f07dc2378218a62b06b40bd491f9066247a986c6530d3d4b8e36f84d8a53f0f140de52658c961a7a92fc967043930f64018c3c9f2314c42b44e3f827e160a71ec04b09b130be1e2930e984f15443414a878faa22a24b4c6df09a925969a08cbe92c70844407496189ca148a4afc0610c75257626988a8835f06bc01249558a8e15a44a8d2ad11e51c8638d8720929f1a3498a494b8bda4c324a4c24d185d050e1238142927b090c9a349378fbe38fa356c6910d5909a6378826892670e3494f48db8d2a309a452c68b150d09c636d8270898b1a4c45243cb854e4992162c2ab1f2108a6348822884bb09741e5428b84b20a2a147c259051d096e12d82c48583096c16044b989721312263c4b9098d09d612b82748ad71a342b545fd8bd617f22fcc5eb0bf108b6348822c844b1a44112422b8d2208aa40bc68f102d15c634685708adf1a342b745698d1a15a22b6c68d0ad909ce12b82729113236c44448b591b622d2336c9330cd92456499891490572574415492792c638f246fc96311bd21464b1885090e7258c43948f792aa23da44cc955113121364aa884c910f2554443491792be245a48cc965123123d64b288f4915f2594457489792ca225a48ec969123923064b488c0913725a444d48cd919a2542491c8cd1291239e46688e6907b249c41e4855929e215235bc9610d6d208e4b08822924325844a5484592c2211235bc9370d6d247e49e86b68cdb248c336491d923e19b248cc9210cd9187648c861c9237247430e4917922e187248ac91b0c3920be48a861c801f20bc007482b9056003a92ac1a3044f1a4411352438c8e1a6e345869a8e87) (ReplayFast.packedGroup 6 0x52dca508e6b9cd62ff2a5bd4af0d2e2f7c6bc94b58926359aa59c6ff00be0a72749c14b04a9389e7498e910546389aa54c70305313b3e066821a9c63019414b4e2b8936366a714ce291d9e38c41518eae9c5338ac15082a71c5138ae71582ad1d4d49a668080e1155533c6243849919e13b4675b8ef305423b4278fc6ff29513c0e02f82969dab1bfc14d4e779cee3c0c75382af1da93c0e15482a11d8939de7578f03054a3b3a738d26929290ffe73b8e7106560ffa738ce711ded39de73b8f1f06523c1aa58c6451b8152be34b94af17bb121c240847b17b952be34b94af1ad611e45f154af8d2e11d423f8beea95b19d43398697094e12aca55c2cb08a552a614d801d0d99529e4ed881d13ad52962498c70a94711ec5d854a1893212345f2549f951a527654a949b903a2a62769c05518e939ae2458d9a87ff0c6419f833b1cd60ffc7674e7186320cb41938e7107fe3b4aa4cc7030535521e34a8697013e04dca4354978f1e1bc4389549580b20cf463a5493890e318aa48c6f90d2a1cb43d0877c98eb1bdc1454c7398f231d42c78c72a91f027c086548d92524ebe31f93aea91731b4634858f18cd52261458713110b248c442548780b60432a42c70325d50ffe34a86970152019408a43fd87fe186c1fe54158cb2197404841c983925052a41c0a906b20b6a019c03309724a5405d406b80d601942c143238e660bf4191543d8de21b54a1e94828f031cb438187a30af61e02a41c031243152061b082daa8ff13842ca856aa8fb11bca265479a8f237b42ca8e06883305dc20c83d69bcf169c6f3547b8b22165c6f54de78b3616b46f354798b1e16846fa547780ba0724a344a878c9e2a1aa3ac77509d6160228cc5190dbe010426d4cbf8b2632fa65cc641197151ce36e86e30ff151c606a821c8c070654328860511921ba499b8217268a030426c80890c06078aa37c243262d435602086df0a3213627bcc7330dce0bfc3ac4f67832a18127b1cf67055e0aa41598f629ecf3d9c15882a51ef13d9e86a8f66a03f450c17a901ea8db51b48dc915705c6474aa36d46d05ca0bbc897546da27e0ba48d6546ba8d6455c81482f123a551aea35901d05de3fe2a35c2f505e644fa86bcf5f21ae0a8c8635469807a0242a33d46722aa0bac813546785da0ba47fb500da36e403417a912ca8cb0a941549136a8c7157c2f2546183a6022aa2fc2030d0551768d4913905d247329dcc63f2771516e4278934a7df18fc9f754598b721a7aa2bcfdf05d23f6a8d2c3492229449e67582bb1a59445639c82d8a1ab0aac88a501389120a0c86a4ff1a24e3fc41719012a24f0bac1739134a00f401c8d282f1224d51562b694538cbe1a6a083c10702060092a28c049009a1812a27d4031255198e435890110d21a4407084e1122e198c2b5544d83ee086aa25c6370362160ca24c53900490a263268288a88f1cc429e54458c9a14aa86cc32521b1510e02180470c094d7e0cb935ea66b07c410d40efa85e03ba92bd253266903be077942f047a08ec0d89256a88303c407b8024a87f027c08754098b5e502249ec16502ce032449e543d8e26248c43d543b83fa08ea07cc4ed01f2160aa1cc045043d50de0669240904f209c9215435a65210c2998c0c9266150ce3ef84008bf717ec25c531583f24c52a18c3d50f7e1eec407542f835a30d2459c1f1043110fe2fe88b3087d50b641e8946a85715ec2f254298a6215b2a13c803089d4d660d89358a84b03ec11d542387ba4282a10d26f062d38ee3468e3aa83f174c352541d8d8e1d62a0dc1f30a7a1a0aa0cc1f307a532e634484c3197122360d1888d24a946c62fe88b307e9449680f82eb2361401642b8fed9fda506489291a705ea4012a0cc2e305e20bbc80454178ea21d2c13f512585d20bac80a4fed9fda44dc7f782ed22493fb6a0b8fed05e644a2a0bc2e705ca3fca808c2e305e24042a0ac173036d21d60088874a827004c00f8198a8230efc87e4fbf8d0a3efaa07c493126150360ce888d2649502e02592f6a81301cc164451b8d1217f2285c51b0a1618ea37dc6fd0df618eaa03c6850bf910fe22e843ea80b168c215540391ea15329b1c6890a9a4d8c2fe510b877e2b0a87dd0fb22154fd63a7875101ad43ee87d83e127e9500634483c6a7f3067c0df510ba2164fe488053ff82ea06629fec4c3261d496e227925b08954fee40193f308a54fe61ee90caa7eb0fac85e50fba7ea43ea9fbc5c50d494fd61f290be9e274fd478983eb1d654fd61f083dd1d954fce18292b0a7e3100c19e8816921f010c0cc48b3921e22ca79fcfc31e7e049481f44d189ca170429542c389a2065c1614541a67e4a642a053ef904e4eba9f6c07103750f0e1e18226a7d719643928522a6cf19049b353e980e204ca9f3c1090b114f961c58132a7c715ec2f353e18f5e1a7a9efc74f19a14f760c181bea7b74ecc1df8958a7b322dc42c53d78ef24f562dd8584a7a7017c99e53d1a4360f5c10e801f002a035a9e7c07502654f1e49a884f02654d4e24d9352a75f1a1434d53a9892a4d4e06f822aa43f123c11451f3833a060c0df83c710b2198493e921ea2db49f459d51678e5a1b328a4c013018e4a5a3c0c3670f0142ce07093af0ad9330e16a8450997f03840974cbd81c2089259dc1eb2751239e4738b3b0c8e3372473c6430c7e)) (q (ReplayFast.packedGroup 6 0x192c4b188c8ab9714bc48c55c991ee151a47cc5ab016e23e4adb55c384564e44ae155c78e7a14f2ae2c0e10261570e2c9856aab830944ab055bf8c962322adec65309ca16fc29247b5897a1ed2addc5a5026923e6098884f11f10b56401845124920b543ac5443909204ca302c64b28861812adcc0c5035d56de2d580b70a9956d693f81308c271a4429880e10b26556c112861324e324644335239a4e248e2ad9c5312a7556c6243847f1b1556be41e8078ab5b56b41c48395193156b668d837b19c556aead58d1b07363102ad5c3810712322a4acd391285122360ce888d24aa0f7c4ac525d8b864972ad4d5a91b2e121c6dc55a988f2124c6f155a78d0208727e0c00b053914e625f853909b92cae36284bd0d9212fc7e046ed965601d4534404d809a1bb2ad2c4d725d2012c10f55a38dca1352ad0cf830265567e024827cab3b1b8ca86559ba3b650ac8ef559982ea0f62acbd4e701414d5614b829900d2002a302c64b11924d54302559584121a0aac9c0af05bd153e94586828a97152c32f854eab23037c1c59050ab1f02ac29e52e38a264b8aac6c0490331562e02d808aab132e6c2618b8285f70bec9e446e98dd2011c97b5587833a32f2ac2c6210d05560e37186e50c11560616393faa793028c06b40f381e64f22abfc2d108a155f6375827caaf71de407f8584aaf302a41b955778b4216a455a55338b8254caabac0e11b5d54e62e09538aae7163c6eb41b183e230d411d809f0361280e5018024a75b14a49d68526aae30a4c384556f8dca502aab6c05f011d55ae2c2858909ca17a2a9bc5a115d119463289536aad3037c1145567861e035a274c4e92a85559615d8432929719344a55563a436507635e941caac307dc066846b04352f8e23f84791ad52f765ee8be317dd557e00880130215557649983930791556e29880e1044a4e442b5555987360e541e454ab88e207dc40194aaaaaf0f6420e55558322065c012555383ee127492455519786336c0708aa8921f0864487821aa48f07dc923554f83ea031410d541b897a17bc31d40cb803e17cca0d40c38186032c012554d81ee0a44aa2554b834a05ea036c1a900d955260fa85390161551e85391f70bee47fa95bc623256d5516274806c97c711e45f155438a561494aa0c6df25ed54fe02d803b011d54f62d585a70b222be2a9dc5eb0d122462a9cc779067102060d4808103c554de0ca88c8aa6b1284a1d4b3589422cd294dc683097e4a6a9bfc5c326fd54ce3bc925caa633b3c2388966aa5f11bc98b947d008654b6401924908a20b4c06b552b8366128c11e55298366128c61a55278cfe08da9fec68927f906c60d8817300492f8e23a847b17c5180e1268602a80b1904a02535b82a64d6a9dec243277910ae320842a81eb190407a550d8e665432a62c15b2989528624094a099e3126c67854799bce51e2a3dc59b28f5518601e9460a7731a149dc53a983464ea27aec30d1eb9072602e81c884e300fc13b425784ae09c241fc2fd107d4eee31f86852775181632586048ed3090c3b454498b0e16142769448aa4b07c41208218a7031a0c055938092ab14c44aa51838b52153c8c193aea7cb01cc9f2547f8a6251fa767c4711d9d509612181f12849548e4b3821aa8cf02cc10f51218c9e22a27cdc64b11513dce7cd8f7305560ac489051a18d2a546288fc5cf0ac53f063bf85889f373f048d082a322e53e062ed913e87973d8c7cd83cb223e0ab47c0500da8ce4032a90c5ef097a1fd4a8fc7ed0c75547603882c8a2db45b44844fc781be3f1a221c4430d05546e2d28cb8aa3312fc2f7950aaa2f200c3414a398b164fac3a78a2f9472163c2d08a2e947328e42ca8a2c9ecf19447b35515897e17bc0f88682a89f1a1c2c78531289e4eba8c1c8f7125d44fe25d84bd0112196c2924f9b9ec63e6c89f82a323054fae25d84bd27d5544e0f58226aa0f541ca88c819103e28ac36653ef8cba17bc25e87e5035618ea113d3ef044d541ea8386ccaa1f12ec543550d85fa1d62a85c8032a1307dc34155079446206c5295505836e18ea837d06f07ca41a2a81ca1d09862882a80ca41146e130c527548181e614e42c145c78b8e094435249618b822582217c7d5127d10b6217866b08591ce605487392901539ea8094e71dbe0bbc75554e785ca539aa80cef31d5e0ba476c54638d2a1a4c0a794629c6b38d477954ff8022006406b47b7808e1b943db54fd8b4a370aa7dcebb1e2e0bbc77b54eba9d63b023b9c7770ee61b32a7cd2a506ae113aa7bcec11dcf3b9c1748f1aa9eb1a5434994629cbb0bac72e53f388a23a8e05193f2858b3a6c75182ef1d21096612c82c4a9e712ac22754f1829a4f4aa77c05f011553b636082daa9d73bfc1778f1aa9d30b743648024a9cf0b8c75b4e979d2e3a42a72c0a305ad3a5e74d82e31d2d538e37092aaa9c305141a88110a9bf10342554f5d886e3d72a6ec40d29b71bfc14c54d9a9ae395472e82ef1c95535ea6b8eaf05e63adaa6bc2f105ea3bcaa6ac9d71f6d534e0f59324a9a31b84a67c03f04f52fa623d8be8a99b01e4a65c83d10f1532639394c78d821d62a62c7b10775530e3d683ba9c6b38d41568eb6a9831c0c14e54bf8a3e023aa5ec6c5052a0092a5dc6ff053952e602f805b06dd52de34b8a071456124c4de4e6581c23992a57c697295e) (q (ReplayFast.packedGroup 6 0x7ac4ef874f2d1e4ebc2d996471bca492c2db87fd092603643ad822910de25cc40b87df2c655a3e6ef88191bb935c6b46892924fa35c49d9874f2c67107c6bc88191aed35c60f48be39b3620643a78d9889c7138c2ce85b317c620742d9859d0e9e38725f1c74f1bad138eb4684e317c64ebc6b8881d13be38626b8c9df1ba52f8eb4684e3125249f45f193b31ae2207420f8d829ae349f49d9841f1ae12f8e0f484e31b2620746d744e3ad1a07a44ef8be3275e5a3cb19874f09c62074b48c81f1c455a3e6da881d1b292f8eb4689292cc658cc49496632d1a07a420f8be2ac87366c3ae8d98ac67124c23c848b083e35e2308c22b04521844b195637a55a49f4b1b562d87324f3a5f1cbe3296a366a4aec86b2c5a2404306856e8faf1f5c327895c97bb2f8c5ee54078c7e501aac9c63f2c854ff632093fcaa7f04dca9f53d18e7a564a9afd27727a1198e2cc8662a4af4d7c92b544b835a512a989c65926254e4e2cc93928837190420d51f38c8647ca9cec64327390fee2c683faad1b088434c811704a959fe2ad8528aceb024c000566b8e3e1fe2ae2c7e3264153ce0c192dea76319149d854538c2e205a9d8c5af01c2514a859c0e10b3a4ebc49492ad21665a2c30c968c99e31f5445f4a2980e231720f4c1e92cea09343a788239046289e40e881f1611208e56f881915b90d7631887e30fc2546491741e9acea09341ae893f0e9e1d5c0f4881d103e29543e7922f0df21c0c0ed83bb25220f2c64741e9883e24fc3e789df03ee200c237822103d21a5491b95192cee53cc3bd922e86bb59d43a7875706ba207440f8ce713be0e4c7118d650d0a117c411841f1b19208e23f84b5119e235cb4588a71c3a16dcb35435d93be107c1ae44e3944e20642d98dd91046377a1aec46f100607dc11081e90d2a48dc1ae95e483d31d3c0f4881909c6289e6eb8ddd11bb1674411d68b291907a66ec8ddf1bca16749d78929126a213c0f444e3903212646bb435dacee0896227845306ba12aa0f4c5b30d0a4ab493e81f70a7e0384b4593b108e633c45148a271af249240d180972cfe08944a7839703d2079c27195c5016602d4ae7882302fa34fc46e93b927761f1c25c55fb81c257ec2b6566b903e59aaa29c4e128a55a3640a856ead171674b31547183ee11aca384cf199e235e424a8d08ad13598c46756858e3e139c2915675acea1d3cb428ba1103e2de2b42d6750e9e206440e8b76aceb59d43a7893f0f865a242179685103e589c6ef56898e9e59d449f87c31032207421796271bb95a1ea838a54ad0b589c71156838ef61622b40c183277159fe2ce80e10c8a2294270892928a64ab44a7567da5f20c5ab3dc023002e0662549ca9300e631dab3cd23908a159de2f985f107ad59d6b38874f2ce7207440f8d64acb703a4b2d56718e9e34fc40c8d3cacdf13ac2c1566d90b2070a859c59d24fa4ab4b318815216559ae4528e00ac47492c1aa85b6ac33588cb0c8dc4ac4716b4b1156698c9e2322b33c7250a4d181e03b86069df33be43415665803a008425e810b0b05598e956927d01c24d0611582290c324d02b30c19d0455597e9989296acbb05f4ae7565b890608aab2cc6270839595e06695ccacab120c1c380df20a1594e29a80b0a59b17bc9665651872604c2b27cad32c9b16746df5647ac8e2b4c2d98dc4ac973c641748ee4ac9316bc2ca8ad6ac8f16bc2d68adcac8b03fc2de85330b0957360fb95ccac871a142fc55e58a6657942c455c58b3a5712b20c59d1bb158fe1c9839907914f5629993d4a46f1a5491b53d78a664f5a9d8c0e1276158f60be963b8166573ab1cc29306e542ce2ce90b2ac6f038485986190add487e0f5921e8b6f14cc2db8338ac6b01cc099545390d649f4480892928a615aab18c59d0d0e1a6c494927d255a58c29dfc687277d58ce330869aac6314c4657c0e1195d58be4949242ac5b21ac93e89011252515290fc0df243d58ae27588daac531d3c69a562783063efab0cc5ad2c313eee7dd916f0546467ab12d44102bd588e2cd8dbe986318b40d48c30ac4313ac31d523ba47608b2b0fc3ab012d55ce2d39572a71307fc9c48024ac1702ccb05561d8b5a169c6de561b8e9e2892b0cc5951bad585e5928261169958562618b96ac27116c22f8d30a92711e4a495611893a33b2b07c1a308fe08aab06cd4908be3332b05c15f02d203642c5856a97c7121c5f1560988f2121c6d143cf8fa20f3ab03c2a71da55816aac838d191555362418487169506d603f81b52a99580e238954eac0303fc3bc88daabff13842c684feabfb019414e52818346125494055fb920a21bc112448f891e3422afcc733087957de33f821aa68f13849a340f182ca05a407895f580b60092af9c02d04e557c62ae92e8abdf49fc09955b5ab6a08a2af6c6bf004957ae2d78134aabb24ccaae9559152d57a6050853ca79716349e555e790ea4e12af2c6290d05578e265864d0f6a01fc29255e18b721a9a269c4d31f354e5e9cb892c995332a446755df89c2570aa5ac499296954be0fb952eabbb11ac10c55db8cfe1602aecc7e92691570e07085312b85575e1cc8c8aabab4c2c49f55cd88d60872040c65b049a065416180811ece12ecae6554389ca170caa155d3893a491aae8c38d1529573e0fb846f043957369298602968b037c0708b4492c7) (ReplayFast.packedGroup 6 0x14ec6af4603834e090432e81e32e263dbc0f8860324425c52301c05b287e085a0a1c241083e48ccb8c8241034e3dbc07d81430c0627c440c8d3d16071d3c5814603903a050e120841f0d5e48cc4fa8d3b0286206cb8c8b030e9e35820a1c6af2e2635544fa81a7048219740f1841f1ede07c49a2922101f6050c3018d4d1a8a4dcc71896b71ab6130c2c6919cae271abc9198241034e3dbc08493a30206107cb8989f509ba5c62b89d7170482069c7b7810327462074b8989f109b95c6698b84a4ae2f27e412081a71ede040c9d184dd2e255c5612081a71ede07c432e81e32a7e085ab89c241034e3dbc084824124664c5cb88c41f0949597e03f80852cbd5c3e2f692ff150e012c18e8cbaa437486c227570d8b72158ab85c39902655c262cc9374ae0f1d9c40b570581be126c11455eb8df61c9aab4c4832ad14afe25a8365111536360fb92be9b1301ccaf54d77ae0236246c68d76ae07060ca064d8d903a3632b80c6af08411cde39b853caa6b03eca9a557f833a55fab7fc7c32c4d5bf636f87f8adf7196499756f989221d9c3fe8816a4db130c2d093fd121a2444935883b24da13fab7bc6590a555bd6375959e89731b4c25c56f38c5e188c31b86290df6143c39356f1ade244741558fbaade3097c1588fbaaddf09047b748858516221438856ed890e0674ae156eba1ba43c417490baabcb1a54af256e98b424ebab73d67724361efc34156e5acee1a0ab71cfed062e025a9d1c1a927455b8697f8a87032e1362b6fd28b0e6649e416e56dd8bca22fc2f356db979e130c5ea56d98be20f62b6bc1a72b495b560d38236ada7198c116555daaba025cb68d6d118de0e5c54656d1871e0e4456e55dd83ee5772055c0ab021d57ce7f081191ea9326e0f889bd24a532660d4895e992f57a43414c95853a07440054c93a17643741758fe098631b64af94b33834a30c254dcc9915361abc5994a9b95363262648c1f7088a48e25d9c7c30d592a6e9318245176606741288a9b012e324464b8c9308f2118422c886924fa24ec46782c3096a32541cf8c3b1935325e217893f193a325c3e196cf890e1ab2485d3cb0c8a1a1c485426f8e4e1f9413756cd82a204ec11b557f80e2190c91f94d283ff07fcabf441b8b4a130c20d55e3849a48c4a3e54e1846653820efc1df039e18ea9aac1d7007a0504ac5400da6aa104c0064b03834e09047b781f10202041426e9525042e11c406b803b0cba078a0d8c04303612b665348ad895ff07f4af14a6994d22bfc40e8b029217242c34d5693a8e61d62580c5c526e129a65818b0114d2498aaf1c4a124912c0640d8b00a9fb19549c5c2450959132e23e84b506ca132a57bc1b32d252bbe40181f7258a51f2572c4a1089d29fe251938a9127071c0b98198906720cc4494a69848a093c56c874f15de30ec5728a690c9229fc0ce93710b8a2c0c57b848729fa560e2708649033a1a4442c883b24fa4ab499293cb0cca204c48d54fd8dda070a9cbc6b524a91d363a686cc96fb19142708595272e1a6a549c1830f951936ac186091192158432693a491c71b5c47146ed8dda2a4c03b807115c91bb63768b7ca9871b7c26d51e98a26135232bc6570d4d453e170875891c717dc23488e30f9943de2b3879120894366313841300d1433e1f183e7219541166eb8e1b103a387281fc6c10e4d0c1e183827880d3098c14e80690c7539c67388272a07740ec87b90d9208940ee81d832d067a433a81dd03f064e40ea8a2c30d298542aea7e8adaa14b370c2cc8dd4a13f0064009808ea0ff43c415090d2a0fb41f48f4909f07d60f74852507da0fa41fc8ad83e7228941fe1ef83ed229d41f683e907f07c2422284fd1e9213e0f9485551e987de0fa41f191e8a9970064009808aa6ef473c8a982a1231d1486ac5805b246604320f0c1e10a42024a7dec02f299601e261bc6d504e5132e074822b834608aa129c2531f790b0e3248c368513173c161828909964ddc0c895e32aa95b2e47a871926a107e60fc8236ad933c1434155a584863dba9c5c1b302123d6e0f8823e92b714fc2fa84c32b4a3d6a3e5d38b27f906260b885f70f7206244ad87caad8f5afc9d685e8a2172b348858abaad8b139c29456c38042005c06b56c18e5e1cc4341820d101d5afe32c86550bd15af629b8588955f2abc1cc839d1a0d2abe557839b15555aee1e9889102ee078aa65d4cb04ad5ae6970827d0dc214a2a2dd45b026157b6af6827cad6f348c6758283189d5ad605482d6ad671eec1ea535189864ff49a88548ad6307c434b969d05ae5a7c0fd862d247106c610781b0ad5f076c04544c78db621cc46f84c704e55ab685f82e321c155e616c957905b95aae2528c348e771cec16e55138346544ab54c58b044d545634b9514ad4f00fcb52c6e104f95a8e02c8325051508ee0f8823aad43432c83485f7218513be00584ee88071f7c201569f8e760b62b4ec1f104863b3ab4dd2ad24fa32bab4cc68d0d0e327aac4d58917194f962d893e4ac6b16bcb1a53c18b524f049d456978c6e08da61cc22b0452186430d86690cd615c461c8816ad2b24a43085693848a30d2b46c01500220f5c361829cac8f1034b2344c78306131a25cc4f9097159e617f92a0ac8f0d8c14b473d8e7a0b6ab19c46f100659e26b8c1eb08f208a25f1cd7109c6045c0f4968d17c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f941e78cdd194618f40dc8541079223643e187f30fea4d0c48489110d5620ec0df92df0376186c5df806f00e201dc5528cc904861344a94851719ae4bc4b7c8cb0a687338c28d93de91b327841e78cdd0c7a0f2499f8cc900ee1f2c9ef43cf8c9e2a1c3ea92ff0ff21b7c99f81972685025604b83c9103e207467389e3079e2f0c34b81f12e4e32b43f28ca728ce025448888d919c2193c54387d525321fe436f933f26425c3a46cc6470d0a4e9cb944095812e207440f8ce72e4e32b46539467079e2f0c0d983c911b220ec0dd80711552090c04a95290a2e11cc9788cb507025222b94c647267e333403b926d2e395c9e0dc96ff87f210821e7c097037210844f18647194e519c96f885924fa222c65a83cf2dfe24fa446c4990fbe067c3fe83bf11195bfeb7f8ce098571c6c3f98c2aae4b067c967537d950e1f54372937c9eeb3dd41fe572383b2072c31d51878912461ab90c5c10671106e03a868908354fce9f9947c995332a425a571f81c258dca2154558c8e01c41c1859d01c604cc424884d255a24bca2a571d8e9e334aad0cb41033a025c66682210ba21a7c262858b0b8a2aa4ad09551096254fa430c47510c15c6e32196b6ae2f01cc54957138fbe068c23f84590ffa3e361df8f8cadc32a1c37296e0ab432aa46668cd32bbe336a446c1eb111954fe03995a105851ca625a8729275d522622c84b4976f1a1c34d48e7874e4c845db4541967a19244738cc9150e133c39f85408c7b05f40c192ff19b9150659e89e10c7a19244738cc90faa1502a33c17d03064bfc67052f19536207464e488d911a3dfa91ac05309f201e4a168716a1d310d41ea50e58e5a1e943ac50df8a261c9a861cd071a36207468f503d92461c5a61bc34f293130c631d84151f8116de378871312824b9419982588aaf011c2ab93868a4300ec0a6809f2a7e0d5429085b701ad251e02292a091c700dc4714469806e11a24a1c2e1251d248602e81d1011514861a8852091bf0a943798059291109963d68264898f250c4a384c7107a01ea25cc6f3110909a647094672dd609a4175914509723d4c40690ed11be0fbc1f2906b21be075c0ba80930cb25c6a46fd46704d20bac47082e12dd60eec3d786a521ce451487483b311be2adc625811d054a40f41a690cc91bf02dc55d8ab30f9b207455f42678f12099a13cc2e104f109a625c88e12dd63d4485c8269228a431a134c269218a1ebc359426984d213c427a90c30e2b010465d4269901a0b841dd90cb0f2e0b843d290c90e561bc4387894112420ecc18c923504d2159c8608351207112e647094672dd612e417587148e1f1b4438747c98c6a1fe238ad145218e01bc35987af218a1a9409384fb0e2a1ebc9898ae715a620745754715a28a431c40690cb0d661e243d290c90de21b443d790c509f61c3c4a188df005201bc834846921864bfcad196f70c6a4cfa359c2e1077512e6a3396eb0052238485c84b920d6203487686b3228a43a2359c6d907de0ac461b887710f64bc449187cd0f9217d42fb86b321ca1c5427895a28973519cb75880d097117fe2a1812715c112e647094672dd6451417088e128ce42e487690e9056212e4b8b90e50dca17fc02584d909e25c4c4a1887318620f9486f81752e371fe43f287e107ad5c5e25c84c1224112e6a3390b905c22384b75802900de55bc872914521d20ac427c97131286237c25c854321ce1ebcb5f84ad2d8d5c4e38b878907755baeb7590b905ea4382b75c2ed05d642faa33c2e12546519c47086e7060d5ab6951821ea5f70b8495148e191c24bec20b93f7a7ee3f7c1718fdaa7ef0bc417390b8a5430b8495052fb91c243747f082eb082e42ea470c2e125de3a5c97d971d2d5a0854106971b2e264b443ac88e11016203406b929b0d06193401d804727ee5c5cb7590f921760fbc2fb8d391ab620746af56eb85c65a847a88ad9023e04ac81c857721895ab6b7582e52d595c6eb8d971d9d320b8c747571b85c20854b8986e52e2e1b8c36786bd08de238406b801507b25c6c17190f902e243bab8dd0cb02e242f2b8bd0c305c643cab89d06d05c641a297dd2ef1d2e437485c82e105de438410a906b1d2a238440680d721da193402383ef21ca17dc56c83931a711ee63df83d882e317dc01b81710f720f9c97d5711a4665b5c9de80fb2e315c163b49330879f200c3f287d5079e193c39087f8ada706ec94ed29d0969559622d9564ad6f11e40f597028caf093c32b496b92d6219c24d93532e0a1d7c30d866b102d4d0647e88672681582e40d8d62aa57555497f537381f654aa9a2d3590c75493e3ef88bb122e100c26f82810e11467627085312c16493a0cac1a30fbe1264b6941438d5e06540a18d3a8c0713842cc856e8287050c357819513ea4ef412081a71ede063c0c993c52466358c40d93451ac106568ce8143032a357c8ce8603028627e49de8abe8c0746743018143031e064c0be8241034e3dbc919859d13f24ee43e193c5127e5c428cec143031e064c12081a71ede48cc40e919d022e27c49e288191a7a4d1620f84a5244351f404f93f4a33b2074559814313e24ef2301d7131ab2207469b453b883e34820a1c6af0286358c0a18241034e19740f1806f2e263dbc06c923308e607c430180fb157e356469f8c530b3a0e64099884d11aa24bc25a93af08ae) (ReplayFast.packedGroup 6 0x287a124c7bd049228ee40d89b684931b2436586c50d7e0924a834a399036273a4d2c91b13961ef435789a49237246c51c881d139d28e651d847903d6207440f8a391486089c0d1841f140928e64cb858b0b2a167451c8a35227e267a51dc7bd130720744db491b903e207434b87bd0846290c52a89b714724fbc0d392332dde11cc25289f901f611644d187290732276a3dec4bb0d921b2c36286bf130653f4a8387bd0c8e20745218a55150e28e49d7892d1276246c9dc93bb27f21f0c50287e5267e1d3ca80491b830627e23dec98329fa283436586bf0d921b144c194fd2a0e29442f5864314a629244cb8a3309c21b2c35f86c90d8a541c52881b90d1a005c00e87bd1402246c4ce808d0b3201cc51d80010e9e178251dc99d14a6265c36480210d8a00744f38787021e1d9c0718f469237294c21189970d92008436282432d3a4dcc04a82dd13ce1e1c15d876721d51ef6529847b033e1f7c48d87bd1475292623d84bb097a19643928ccb0a522804037819f0fbe070c42c88b714772ee44fa4a3189762a1c52645cd8bae4faa271c4bb150e138c51f85cd1475138e25d8a87097e138c518874f019e2934b548562946312ec543899f15b2173651c822689c7265c010801d022e16740708a9b09c604349d79043146217345264a2d8b1e2eda4c1ca2d132e260c52189971306190cb5b89f8945b265c4e78983903a206c3fe8983111607ac4338869127628b450686432d6e27d2516c81b0d1a12ec32a84c5145a267c5438a47149a28d447795b3147d28b634684bb187617445168a47132a14c4543953b14d1291e0ce82c2945b1a3425d8a2d150e14c4a9d8a30930712ec4e589cd150e4d743a78c3b138a260c4e089bf2e2e26e22e8c6550ba129162ed93ea948712ec5438a4e941b12ec5064a1f94a628140d989d4941b2a1c52549d58fca33324e1c80319a526be1218218932f287c4cb8cd51489265e66789af143e12ec3498a491036291c35192632a322a1c4cb8245141a290c4e1847b2afe275266bc1f7094d333e6678a1f19ab20745244cd38d2e07f49664cd18d265462667c6af1489333634986552835332e3f286970366506a664c6cb0d7e1b24662c6c52a0d32d633c86730c7532ce0428168996332c417882eb235132c680b82e3201532b639994829957038468a476f961230940708e1c8edb516c34d47619bb21d8468446b18eda1ac43b74ca788f236ea553c19d154d32961a692ea9947233444a4ca18c824a7c9fe4c9d82363caa5e1c4e1098614c4aff93110ad52ce6a878bc28c3b1a342c684e10bd61a24261882f1226187447a88e912022ce25e1c64f26f92f067b582a722312efe92d933305b52ef6405951495ef128c57b4bbb84864d3a5dcc19f244d21f6261887c976b03f4ad24b41834e5bba59fc1a7047208dc07d84a4967b069c59a4b39abfe01bc8ce4b378f8632da0cac0e103292c7e3248b1e961b1384b764b0381c21664270819d27060b0a554d45125a92a9e3248073273113be97a84ee95470f7c2004aa18b52089a54fc51f0bd12a6e07093b12d165a5249bc19f126d296e457885a8a5b14b41b849e38d0e4f02499d29d058523668be904f0662469a31ec65d084117e626183fa8a930a0c8c344038be617b433d890e838b07aca0641bf807a066204ac097012a1abc04a93710b16498c201881b037e19541e4935d048a15242e896e1038a2eec5dc8b0d177a01dc5498bb4838b025493181bf0caa100c40d93710b164d7412285490ba25b842e283c9090e071456c8a5b15462a8454f8641033a01dcac181c2838b0f24b1f81c50bf22cdc6628cc7033a598c321966c8bf317e459c80e12cc62124b1645f9833a54fc0708ccf19aa1f2c0c18ca08a93024c34983c919962f041dd8933167e2a9c0ce8077058654fc717885901c249f466c888b28b24e3c6594403837e025432a86930792333493193710b164d7412286af1552024c5e18b412c7e0714ad0819d07760b0ca9f8e2f10b2554493e945911164e3c65a41bf812a06fc04b8403196a0f2493193711876162c2df85d9155224cc127824516822f0caa8888b00e257ba201c3c9103653f493193711876162c2df85d91782093c66c8933154e121c59f80e12cc601c4a2141bf812e025432a938b012a06fc40d840318762f02201c4871876498c652824f127e10bc59f87c30d5a337a0dfc095178630ec0df8cad083e2d0404a88ef0d260f24673955926e2162c2df85d919b62aa41dd893f271e01c4b8f87f30f163c020dfc09507f25c0204ac3c9012e0254201881f103a339c4f18b4113be107c32e8ca719c232b40df8bc30a923334392874f19a617e465a893f0e7e15041d345f9834611fc22c81eb272e089c1bb83810b16163c64e87b30ef2336a2a4c1a308fe5c7434285a12dd2130c11393bb125619a40f5817d11ea1524b1d8cb48807025404b83c913c2339459e868f1036277c20f865d19c6328c66e8cab0bd612043ef81bf177e5c4c0d18cb10e9e24fc668874b0e7e1f0c3f987ed0f9e1a241d385411992190426185f9121222dc48989370806137c54d82810ee61c222a0c4e709a24c5cae781db0dd214a2268c1d7261614a20dfc24124665c440df8b032e3106fe0d382411ede5c44919818f032648849e284a4812b06e404a8ce50842025c4f0881b19c6)) (q (ReplayFast.packedGroup 6 0xb1422f94d91d6e3c3410783e31d1100aea7e8249001e1a5ca8c8a10801f265c36486c514921ef400789950056039c0f380e50f0e0974164c2430a2d097607286c5003a0a7c12186870b1e291451b864501ca27ac364802112161a6c49492ad28fe036419b833d207643341d882da83cf1a6436486cb0d8a1afcb4340e784922862015c249176e29243de800f132a265c40e802b103a1d9c4f280e589425092015c6cb0d7e1a6436486c52a0e12ec5128a87148a286c9e592ad0fb5003e51d800f1536273a007c99714921ef45228a2f137e1a34164800f1436287451589fb09c219140d184990fbe28b4494927d1226199492a400f94921ef45228a2f0492265c34684b7103a29044be8a37140a1a1c2708645034611fc34d8929125a49f445b92ad1276596c4a7925513d6039c072866503ce0ebc48987dd138226dc30393f9038600ac493800f10fe20c463a83fd04ba060c52149c1946e191452086870d3624ac47a8929255a12ec1268f672a0246740378b7c859329144e089c3033a20745208a3713b61a1c16449c3833a286c50e868713a20b2603b82c89383270420f89aa9383207420f89b6937f29144df8a37103a286a4dfc90b132b290440e8a1c92df207451b491b8c8a4f2c956896e8f7b29244e1891b003a008408689950d3209244cb84bb097a1ef42f086590e4a14a403787bd137e27044dd412f926a213c09749bf89762a1c4df89c1802e008435f846f2a321d4413f93f50f5e536404a49bf8b3a282c50793af126a213c65f80b70ea227723dec4bb150e16749f587bd01c2419473995191416283c2618a088f7b12ec4e089bb0f7a26fc2618f232a31246e4cb89950d321b2436586c50d7e2ef4070891a977b1a642f2801d004204344cb89950b3a092436486cb0d8a1afc73995072a32284a4e1c9c31779326e32c8522977b092450c8bb7903a281a4eac6590a5126564ca89d5176e267a4aec0e90ece126c4ae8c38976f265c124898d0b1e12ec5438ad9002e008449f87c327ea59749dc4a9b903a26f251dc6990d921b2c36286bf2a0e28ea534c81d13c92936386930294931b2c35f86990d921b14a83874f1477295440e8a24943f01c4b8549d58d921b2c36286bf2a2127160d18226936b54ec9a049b1a36e46ac177912c8adf033c2b749ad8ea202524d2c0fb2dad25e623b956492e707ac0ce955a8d6f038c2b6460b8d921b2c36286bf0e1d15ae1b3810e89c703843fe859f0ad5092627186b70492288a271c60b049226ac27184bb150e265c1248a2113e216749d7892d1276060c0dd807113a120be0f5958689c7138c1248a2a8adf12ec25f911e89c7182c35b8249132e288c4d589930c8e138c4de856f13f6067c3ef89bd1446265c00b86c90d961b1435f801d0486326c4b98a1d2a0e28945228a2f105d25ce1218bbd269d20be34684bb0a621a1c40c8a25150e28842f58a4514361384b65882e8adf288c32386c90d961b1435f81b31996196450d84e10b2a090c7b7937301b227943b395070ade586c9568a1d12df24a451644e38c1609244d586b709c6288a4a0c6891419138e0ce849303d6088435b89970d921b2c36286bf0c8e4c9493e8929145a541c271491baa0e27323b1ccb1227244ac1738ff48c17182c3b186b70492265c00b86c90d96008436286bf003a264c48d89bd19360904a838a252a2a4fd4405821a9237288c2ce84bb03d6068c24582271ece2882305c7630cba1adc1248423132e008400e8a23132627ec9f78ccb145652dc4de810d0ffa39943058be31439182e34385310b3a1a340f580e1268258c430589188ec71adc1248763132d1ef625d8a8713891d8e36486cb0d8a1afc3de87628fb7288c2ca948d14411ef6511859509762a1c51086850d921b2c36286bf2a0e586c50e95030a621ef447985468f7b12ec5438a210bd64ab4a3f80d92dae28ac4de87fd03d65a623b1ca1b1f021c3ea838a248d6f1abc12486b729fa26f235bc249132e1adc4d5870f26ba264a387c4bb150e288434481eb0c261ff45154613833a184a35bc1eb0492265c38780e1143a17444d58a25033a167c65e886b1202213447786b68e1f287432a870f13251ade50d84e100e615bc3c981328ad721bc4b9886b12021d7424994530add09264cb84bb0f7a09244d2856b0ec61adc4d38a8713aa26c40cd846110ce246c3ed89ac923707ac34685312a761ff44db47db8e9e1d9651d89b48ec7265c3de8249134a15ac35781eb0d1a12ec54389b1136e4ecc3fe8867103626d42e895b313591c3e2e9869e8d6f1abc2b5c249134a246c3de8997136615ac5298a0d0ffa14c40f5868d2a76219c911841f140115ae48d8a3d19921d3c52843f5aa0e2942124c91b0f7a265c50f824914920904a7e8a5107ea1d3c51e43f5a9fa069cb77869727de108c91984a501f6267450089f5077e116418c835101b212ec7b38a4b03e2294c3fe89790cba506c3ed80230d960f6c34684b70a62164c4b788170eca1d8c1fa87c70f8a1adc9428941111e15ac47e88b9149915ae3448a51118654ecb65842d03de28cc387825b0e4a0e4c8e443f5aa2a12ec7b38a4b0d1214c40d396ef01b227d454d856b11fa22bc53483f49537545425d8f67149618348d88a6982fa202ca92496f92da25bc45d8901149b4ed49144a49a9fa26ca50fc47b08ea) (q (ReplayFast.packedGroup 6 0x3b342b58eea800f27f471683150bda18a430f85290f6e00b476b82ad18ea21e441e884304e60b84726812500f2001c05c43159dae324c01682ad18ea21e441e887125ca19ec33c85fb141e39a44f48eeb064e3b3437f8065053a10342038ee108aa33342ec83151c9a04945468a9908f62a2a18ac02d055a31d443892e513d23bac1938ecd10f220f45078e6900ca324c2f785f3013e009402183151cfd333665e8ed693d30ab40168c7510f220f45078e691926214c13982e10f4e15ec2e68ecd00aa01e408b81251d2a39341078e7f199a27a42aec53f0aba095c7714315805a0ab463a887910a60c54666c5131dc611a43f98eec862b0ab40168c7510f220f45078314997f173477545fb89e232fa18ac3151cd10e8e01682ad18ea21cc451887125ca09cc17083270bf63b34770836329b90c5601682ad18ea21cc451887125ca09cc17087ab062a157c76e85e3096615ec77583270f2617ec76683a31dc20c64a6e4cbf9dae324c65e8a9b1dd532f601682ad18ea21c497283271d9a1bfc658c6dd0f561c9a193c3272c0d324e30f869e93ff0ab43cd84fb0e2d27f64fe89fe965717b427884f91dc6156cad149ff9c5a2cac4ff4c7584e60b8490c86d90daa3bb43f98ee8977b0c641aa834d1dd63b4c76649ff877209cc5be8bbd13fe30de1878e4c93ff27fc08c8ee11cd20d54775881518e212bc1868edc977b2a3454b881b15312a6e37c8a9a96fb09cc15882a31dd23b34223834f069639a47758ee1102a0c341878edd1c9a12bc08c8ade9657187c5954a2f8bda28ba058c5ef0be6017c012867b0cee53c40458141016129ce2f685f31417075c0df48818ade3a52139c2730f86282c315861f11021eb43fc488191023b7413987c3141618ac30f87f928e645141da8a7314863bac5058b7d0cee18a477285810f2241142b38e69176f051474a4a738e5a1be4872872714e61df25beca0b0c3e1a7c256815d13fa0eea440c2730f8619e44404b2b895a057434f49fd8c3e4f82139ceed101a3b744fe8a0b0bda187c3f98ee9012a0bd472687b71dc62cac139869f153b1ebc1dd4273941627f477687f31dd217b44068edd012a0bd472687b71dc62cac314861f04e600ec1dd87af27ea148c84f42739dc63ba436a86290c3e38b429482b109f22a741398d451a6621ec40f903c953b3b7433d867908be117454e84511b1d2cae08b8155027605347728e691c5a1e5c1589234955b076c74a4a0b9dae02541788e4d14163b741778094953b17cc1ee83eb1db63bb420282c6953717c42f786dd22cd29a63c98eea94930c5c04a4a4382ba3a5251dc03b0c52187c048808b029e148a517c4f109f213ec77195f11dc9283e029811f00f1282e1098e949413052c74a4a038cf617b42f9821d043600f40e9819893ff04640928e691d2a006c76b49fd806a00c473f8e4d041e3a524f5c03b0bde17cc04f95f493d3178c7ce8ee493cf187cac249e1842a0094106817a8d3b1ae435d877e88d716bc2d98dec888b17b434142fb803a008408540a78c823d1200dc351046612a40fb94e1014e15dc34a801b0bda545a031c40f082232d200dc0a70f5e08cc1a884ab0952029c0a2955f076e11ac4f082550d3a006c222810b00c6101420882fa803708cc0a283510036557c0cc49e593ca16ac2d38ae693cb2b842d98dea814f0d440a2823329c212a44f0825524ca1a7c1a8801b2abe066430f81f71006573c05392372acd17fe27b85fe93c308cc1a8841f0955277634a86290afa1a0a17dc46b28e207dcaaf95cd088a0bec085845300ce32d24edc6110261006e00d801f0215111600c8021013e4a5a221c4450885270e4e18387073e346a4e1caad07122c124e0d3f7192526fe26a8a9d2df9269e4f589a714d2279a4d3c9a713532c0400749a793ca27a440d89ea932f35841308c8a8ad7027c09e857b00ca15aa4cac63921b1262612196b084af00e412b41718dae05c22b7c1572d5d0a262b7828892fb00848a449418d0e25024b1c40521d1253e12093a288d31b5c23447bd897e1ef249ecb2b001d24be01f957c92170c0cafc40af815e571a39ec0af0e79025e1c3837d012d06f632481bc91f30e5c47c487f848624f2418c68723051f764b193608fb71a249b347bdacca003a34dc64725bd199624394b48c232124426927d125e1842322d09105d63f4a2fdc4b125b5095e36d85fb04ad181e02f8c368ac3011c3db8561288a32ea2e6c3672909097621d817982f24a4a124c24904ba44f4154916e84bb0a9415091e08493467c8c082af2239079e2c78afa81cf18b434140878cb6021c0f140e581d2120c114402b848a145a007c02b0492003c07289ba801f003c66880e70492281a073c24901ce039450c40e7801e1a4c07382491036546434993ef097626a45098a8726e217442e68a0f0bba27bc5058a092e2e2632073c00f132e005c0118021003a039c0f38a03103628120f3ca050ba227fc2e689fd0d46262427096ed0d5e269a073c00f0492265c0d1847f01ca4dc407385d10b9a17745058a092bbe2632073c2491432206c50940e599a2003e0078a23001e00ac1248a1101ca283420f951913ea11bc2fa81f7004626ccb3d890f0306573c12a8e89019a117c4f040e583ee005c36580230d7e200ca8c846f13ea0f5c2278453095652b41a289e104fe) (ReplayFast.packedGroup 6 0x18a430f928f0a5220349518eed1cfe38b40038ea9251e3b8c27c80391dae0acc2f685f718ed02c618892a680f302c42f980071d5219ec2f68079009206640ea821a8163001c9778ea880f700fc97c40798cf6087201cc0071d520c240038ea925863bb401c800725463aa201cc0071d5219ec01c8ee90dc2538c183821c807339fc0038ea9251e3b8c2fb80391c5a18a4316861f0e1613e4294807903c601ec9608e4c80f717b46638677016601ec6f4856302ba2a7203dc0b7049a2b6203cc6290c3e00e438585291c5a3b8c27c86770bda1bb474a815102ba393477285630a8637a201cc0071d5209c400383091d51001e2f685f3000e00e45058e7e80733a5405e8e69006a00e477486d5000e076c03c8157012613c403d8ecd054a1bcc02c8c7510e221ec972892305161c4c18c8789077101ee003815703b6024c01c8ee904e619ec33b86290c5a187c058860700823bac2c4852300f60eb42eb8f0304aa103411f407b9cd219ec31683b906963b8411f878b102a1dba03cc00703b602f473480791dda00d401c8ee904e6097c76b807b055e00ec0a58c7510e24b9406194ef1d99030e37996a2817b01e4776800704e6097c05e8e95018627ac03d40c3800e076c12f82730186016c01c8ee905c2187ca658093147613c4726810f06aa0d347758ecd054a1e2ca1e410f821e25841dc40bd800e01e4776805b006a17b402093cd09e2220401c8ee90daa3b5c1578c7510f602f44918ecd292e32fa061c141026e01ee406831680f3001c03d8079027e3a5205cc04126d901e603d827305c200d401c8ee90daa0fbc13a887910a6001c03c80b91dc611a427a8ee502b23a5205cc00704e619ec33b85ef0be6010405e8ecd00be030c9ab407980f601e4003407b84e60b8401a80391dd21b541f7827510f6248c43892e500f63b8c0c680b91d9902f601c8ee9000e010443d89230bda3b5c37284db09e2145405e879b1dc902e601c8ee90de60a9405c8e6900b25a8c1458ed70632099c1dc40b9800e010405c418d800e010402f8aad011502f636a82a50de61c4a03dc27305c200d401c8ee90daa0fbc13a887910a621dc42a80070bee063201cc00704e60b842f685191dc600e436d807b017a39fc3f98eed0bee0fbc13a887910a620d40c6c46909e2024c0dc818c817b29cc00340b9955a562a03dc00700f617b428c8ee31d2a097c139800714e639fc726811700720b840ac8157027e3b9418b8e690a86203404c8eed017a4a54264407b9412001a03cc1571d2900b62788092800f01e4003831501723b5c3d68258800f0c5403d8ee51c5a095c734812100a618a433b8583000e00b463a8a91152a21e42ca95ae862b01ec7728e2d04ae39a40908053005a0c54278832b299a31d2195c0790c3e18a403d83150a4a1b7c13980b91dae0eac71685f10bda0a8c76686ff1e3e0a6c008874925ed0c5613980b91dae0ec403d8ee51c5a095c734812100a601e417083151dc613dc7de82a31d9a0c9e36e8c32862b01e43f98eed0db2095c7348e2d005a17b436f94c318661c9c0258ecd0df239fc1518eeb07de39c212bc0b91dae2edc716807901723b5c2238ecd054600b463a887125ca2ef43d683b880f702e476b80791c5a00b43d8807b0292111c76682a318ea21c49728bbd077101ee7168e6900a601e405c8ed70f62001c016827305c219dc31483150772096474a8c7510f220f41938ee300f613c42f385890df232c203dc02d0cf619dc314862d00f6095c0dc853f04aa179411f83530b110c9e3d886770c52144c36f90df0bce1be42c443158172290c76b42599c5a02e476b8b7d077101e67168ee900f213ec5958ee480f33ba4716802d056231d443d89230daa01e47728259062a3baa03cc0791c5a02e476b8273024e30da12ccee900f2045c716802d056231d443c883d01723b5c003867b0c5a1ea412c8e6900a601ec74a81b904aa08fc1a983b884b302e476b87a91dd201e408b80070c52187c2bd942b2cfe179a03cce2d005a0ac463a887b124621e441e88430daa02e476b800704e60b8412c8ee5064e3bac195807900a601547348ecd0e063292195c7a91c5a13c45178e4d065614fc05e80991cd205249f1432b89e2290c2f443279c5a00b405c8ed70daa0ac463a8879107a21ec49182591dca2cac18ac6f10f161c4a12cc4fb00f2014c02a8e691d9a32942e686ef1dd61e3438940b99c5a00b413982e1055a31d4438887b10e64b9449188a301723b9409582591dd61e5419383a51d9a0c641958ee129ba3ba436a84fb292d096671680b91dca00b41568c7510f6248c54d89ff1dd102e671680b91656096454d8ee884b338b405c8b2b1dd213c465e8eea817338b401682ad18ea21e441e8377141e39a412c8e4d024a01e402a8ecd01721e0477587930745096671682ad005a31d443c883d141e39a4003813d04b23ba418a845507461e9ca1543a39dd238b41d18eea88ab1e24a158a68862b09cc170855c84b30ab40168c7510f220f45078e6910f6248c43892e50daa525c775856b1d9a0154379825900f20e2c38940079c5a27f464983151dd22cac00340b99dae09cc1708e4d0f023bac3c7943c800f38b44fe83151dd21b5476b8c93005a0ab463a887b124621e441e8a0f1cd2001c05c8e4d024a2a3c0a38e9481731e6438986f30de2)))) (q (q (ReplayFast.packedGroup 6 0x131a2dbc2ab0b6d13460ec84d09fe318fc9364fbd8c865c0a599c6331665062636b818892e7164c4b948df8daa237a7cec06f2de136364028d8c9e7f11e4abf4c9d9e7e57cc08f8c9c9f031ed42954f7581c256d2296c7732c7214b27a3cb6b08f22c72672c9011dd9327e3b38ce48c2b49f464f861508c11fa634a87e92c413d162bc863a9ddb14c47764e898d7e1b2c744446d88da0252666c4bd097e33324b2c965150d3cee23f93969e4711e47914f2fa21e43041f290fc9e5720746b24f238d6a4c92786c00f0b92296a296c7730a593c0632787f89ddb16349ba4eeb8e4a3b22774cfb72c493b96005870880cf07f434b80669dc70e7caeb4bb7950e12ec97f87d50e7e2eda033c7e500cd3b863f2864f0bda3b820b2d48102c93b86006841c9dbb160c0074edb8e361eca2e7c5cf2d0922fe45f87269daf205425a4bc38c8216345e14ed3801e510264fc68d193d3b360fc81649d9302242ed96f69d675ba46be4ea98b421ca21b2c3651a293a56240847b1ad13a263b984bf27ce003a73fc72512c139f69039155054a4642739c6270c721fe2738c7250cb22582734c38d1919019e47d80670c75347640d8d1c9ccb206c5cf4d1d903e3472726c70124b138b6b5e85e29c1b120425a4e0badb62f42704c4a3036608e2701c06f288537b638685049bd71c649fe4de9925628b213dc2db002609ea6e5c86507ad0c0e1818c4691cb413c47291a68aa7154c3414d15871a12d2277c50b09dd339e1cf839b1529142636f85092bd527762cb89dc8b3301cc2cc81329747067c2408ba299cb038c3014ce38b2250a2670c66d11ad337e150915499bb277403b886390c623c266dc65b0112550a66cc5c92af51e1e273878699ab178c34f4cd381fe4a2c1b84cd1aad61792667c67d0cfe113a553c67d101d24deb9293d9126d20be271882e91ff1d5c04a46ef83d61ff424986ee8a0716c4324807301c22a9c3c585b109c2180c47f890511da213c28187990265293e1de88708e9b293c01247418e821d32663c81d183d32fe6638cbe999b16240074cc7903a5a3a65fd6911bbd32f691f9660970f2e1c6e54c0b848a1a925c3ce0d170e302c40e94fd1c111bce04486f2970f2e1c704881d1c192e1e3578b87197a382c32a84ad26e230ec12885c51bd22b645818e02997b206c7064c9391ea4eda526c0af088527763248077149902ae057868280cf019c314868313ba02aa0b2c24302c90f267f68317079128be3ba962a82cb03f42e48c93145e1e940b24cb1808600f40b04a2f81fa248c2e48a2e82cb059c01d8164994b52a413188da992703f42e4858511b619fcb4b4a2f81fa0094a25952701f11b4651782a105461b4263bcc7719260bbc178902c9927407c8eb4c77a2b6450c1798ffc98eb2df48eb82e323792a7687690cb05c643e2548d07b07da450a4d8c9b1153a0ba45484a9d953a455261bc3ef239520f67e7883d20f530ce73d8eb107ce3b22274ceb31cfa0f9c76540818192022432d885d010213a25decff1200d2ede3a5874f150e1a84025933f19751b467c982e91f090c1e368830696fb0ba417783e921212cae31186250e112ab68dd832d20992aa60179234924712fc49141158eee1dd408a43a9a60a0ea254ec9b105ca44f2548d1b705c64742547ca69151e0ba417790dc951f42ec17290b894d342fc87082e321e1296e25e84bf0b02003a38ec7770e3a1eca521c0a305b91f2631187c8947702e429140a78d12029a3e8c7ff0fa2203a517ca2f22f20b8c8be4a2f85de0ba48bb4923897a248c00747738ef2003c3b94a098d1a56ca4ffc9ff05520a9c79d49ff9e5e0acc80149fd9e623ffc155901c864b0c948bc47e78fce00941e887c093d31b0c3f49556920720344058902924717242c149038f8221b2454c0a329d10ffe94596b505ae44541ff80ad2d91228e15d84912351221683682e320d5220616b96b5015a08da43dca5b07e121e69478aa9115121de2bd877c8c031cb43d0860090e73ff4173913290e31ff40f58493286a2cea42ac5a918fd214e495924290871c6c1d3483d85ce41e2375c6eb255520d626185a127751e6e1ea83d30d8e4b2a3cac2cb01291e3e1558f508f1b01cc5d44781952e2a6440c8a948edf040c48147498d864bf205fc44b017e1142379c65b25791bbe2c085830eb6036491d88168a9f07c499b412f825e4eba16cc2db0e7a0b641008682887b10f42a746e1842230d236dc62b0e6a1a8236ccf9b1c7a56fa27fc64911da24ec9ca84fe8c0f2bac6fb80e1181117ee17582ed1d6915ae35c94c68ac736f46f5881d1bdd15761758e8e8a331f3c3e044db8eae02e2186c30d0769134e327863a899f103c31d44c98cb21492244cf9b09a6133c2f14469877e12241418f7488ab1bcc36a888484b309647bd43a5856242fa1d1c2b901660bacb0f96e2865719847bf431587620252188c1191ef50c1e02c86f3064a221212cc25923250a2e02496a484eb0cc419b919484e70c5c7f6809484cf207c6bb425f9f260aac8e942598562446212bc1b301f608fa0c6c5f32db1043e8d0800e8187076c04940bd8dbe47a203cc2ff012900e62f686290c3e4db4ad180410a55001e01c80070dce3aa201cc0071d5201e401c803f25b102c601f96ae8073001c75480790162001c754807906223ba40038ea900f2) (q (ReplayFast.packedGroup 6 0x4e6456b9267018631022b7c7ad04b20ebc01d8c410ade00649fa529f8a3e4cea556c5671bad09b6381835b04d9239655688e4a4e3076c9e94fa9a53e44dc7c982b123a52aa6554904083bb49c40ee8f929eb33ea47ac4ef39de64d5a19fc33f27d54636206918c874b3d641d29106a0774b6c81d5327823641020eec1dd23a14b2e96590f09f533f9408c90409de73bcc813811920b53bce09381211f91236602e895e86370c6c46c41cd9de63bc40e64c998fde1fdc49093271931097e12f82a9054e3ea20e6c1cd21e14b7e5e092df226d179e2c485e6a7d7205468f4d099a12206468253e79c26373c40e8e0ea7c7057486953e184b24f7e0ab8c4098df31bc636881918e11e1e32c96f708c61e1a3c2d44d0f094f661269412a79b19640494785aa9e1e129e0c14d007655b29dbd7131c494ed62f4871f2d8d463e8c78fa6a1a7434c7ac82a3217d27962d889e4a76307443f6932ea74b46548ac82a31f554e8e9d193a4a74f411c151904aa31f45541519190867b48148c7833d20b1135e26b84d500221ae414d53579f4e3ccc08e8f40a3f74d5c8c8518da31a483482e833f23f545e68bc8faaa4074e8c90193a589f63e92639cc73274713d427b8fa8a7334dd49cc811d273741741529046a7333fcc1529028a72f481c8aa82b11f4d310685f90d3054a441a61fcc3f188a20746205395a41a46e419b905ca70709847b5433ba056402419b8fc880370cbc00d833aa51f04647b5518d8e260ac47d58f41067e3e8a389d159208e0cfc8a8429980b600f494742598e26096214bc29705320064a7647138e260a941558f6aa2f33e1c4148f40a13f3e1c7d583371e811c4e8ab8fa90546464a269c5ed09a50cee84f90d2865f1c4c19d9195065e46ea389d1b323fa0ccc8c6433b86760cd48bc40358daa13e402a80350e2517862c489d50bc14df627585e0a6eb400408e904aa6e746447bd8121209509d613a919522f20cdc8254275a6e609d4199905ea6e746ec19e904ca6cf16a42c98df2a6af482419e905aa6672aa47c952df85463e4a81dd03b20290776090904e839b07740e6863a81230064009809098874ccc96f4aafaa0e294254bca9705420aa48ab4a97a2320abc8c94381952e0e04557838315b92a5e54b8c4318dd4d460668094a3cf479c8aa83e321514d16903919124021b4c25c534383aa0952331c66301c259829a0c69726894cde9ac8f6e9e2f095447d8420864b52bc78b431fabd249b218dc31f209a0c6c825431f863e0c92999c12b024a409a988c245273549c69388fa702463d02965d2cb20814c169b08605841e1812528ca2514aa207452852fd807e53ba97ac251283d122e0d1848aa5e31fe43f28420a5d721d4a0a52e5a7a2162296fcf33025205ba96dd2db1e66046c7a052db823e04947e44c99811e024c32e8c98a5b30acc1539192a5ab188c3fc52cd84660952965c11f1eb14b062618fa4955b2ab4190831f20bd4ae68dc83212419143602f803b029e143294fd29f1ed60acc8ab529f855e0ab47d44bc197820ab41508f7aa52b052c878529389e2178a947c4dd01154a1606a809489b313c426c402f89f200ba938c12b023e416a936c2050d0530c6623880305b116de27d85b689fb147c27e4a9f83ae51a227ec7a709f9283e3d58a9e805f00bc3698a0f285a525a20ac4150c7514763d8851f24a91436490808f0a1a147461852698076053ca5f4ae195c211ae2d4846a83cf079c579525b8dce0c24a67450b8fde142a019c1270a8600ca27ec6f909f92b8657085a72a6d49560ad85e895c32bcc2d68ae0a49f1b949d2523b880e10821c0c381155d15ce2b9863a954b58fcae88aa4a46b190ca79461d8c821872913c03b04394886ad58c6d1bc20e1468252199b9a376c2618dc299cf339c7718de1073a31b2673cb0519ce2b6a8f4d5b11bc612646ba51d785c2035a423c03b2b15096e395884725721acc12d51cba8f637cc2d18e04a393168c57851bd9b9a16ac56d4e959d2a36e423a8d8a95172b2403b8a8aa36f29845b6807516492c2e3c68b1300ea2c2a538c07714e11e36038878ca36346c493480df01d22b5a8d8ca7917ea038c5e351ab971258545bf51a180ee2b9a8ceca6b00ea2dfa8c3c1830c86146a8c1cc11183e130c60451678e664f4493c82dea2b700243414b17962a2c5c2618b1294ef11ec53b48fd8a6223f25f4cbe91821329e8b3915b194e37928bbcbff14fa01cc58a4caf995e374423c8da8a2cf2fec612847b17d9456e24384931b3132be24384931b2124660f5927091fb1a4448c886711fa32ba8a4c2f1217d447e69a84c31a6543f66e284c31b9d43e68ac902b05d646ea655c0df1955338e3ae8ce2a1d3437c546807715a5437e039807118c9436686c875f0eba340286ccdd70ece341a866d6431b25427e884833321c1419615790bea087101c1b54e319c62329281ec00f01fa248c49e503b9f260464827502d85c20b8c17390bf25823f9280fc48508f62f12621c38718850c2e185809499cb3394435501d80e601d4598418980e601d45914037806e0622803ca5b2891265631689949d1312f4744454f8486153a28cc7e10a31095e2518256a0070194b23497d803225f27ffc68f249d150632d85409ffb1a249a84f8d8d125b2a245c48b1f19256e278895a898f07dcb194035806a) (ReplayFast.packedGroup 6 0xbf419183bb076a07842db93a5194643dc9f1918e99474e9c7a04c8199be339a614c00f0b82023a54bc313013e4e3200dc01b00f62a5c6148c8104be078263ed69d2b9e129a12fc25f194645f2621c147043d20a6414821e952f31f400d83130dce567c3f9925e92c3310c54b9507276a2582621c3a314a2310c9da86cc99cf47543c591d299bf1e4c3cc920c9947097c96c8f7a991f5a9c621cc431f26405409391d0990331bc00d4c7da522006a637c751252130a695a801a9783370c2c68dd494d304e45344af980764fd2556c961152f1e443ce91d492c347443c99208929b1e5c3c8920c928b1e44653476ba5aa1c222fdc0070bf6396a146ccd10ed619f414648958f9e30a23b5c7590e623342050c0a124da1cc42ac853c8dab201c18f43c99d6a3bc417180068667455c81482eb237108ce8a891b305d6408a097d6eb1fc9031e06384dd278500d683f90be803700d40f0801b04e600d4119832f025e04dc04b423386360dbc2f3412f80b652e418d85e6812f1154197803b24d214840288ce72aba1e7441185a90eae4f9a028c455065e3b447788c98806b006c01a812f07920144786873f0e9630fc18d813d0da21eca028c751012a30fc028809706f62a32097c01b08aa1eac36e873f14b61b42028d17d234e0ccc8ea403580360dbc02883c9006a3c3409e8c2b0f6500d600d836f00a20f2404f80b301b20db43c4874f0e7e1d443a593f52d8653fc04a8047008600ec59c86d10f6651b42c5812f04662a54b1f917d226e47548e78f9321321bdc01a4233903a2a6463f8c892c7e1a1c31f876c825f162c06c8c6d18ce2a3463588e1046604bc418810d09f2170463246d18e36210c9bd4521a3a2337c8c84455952e45f4a3291d2865f4b7c5e0917c80a3006c1b7874f0ea202547f6809f00a204dc79c4051a5be1b4488c401b80a21154197801b0bcd0cbe02884550a420cba2bcc30f02760eca197c751076604ec0a28c3f065e51f410d81f1095114863d6845500a209640a084b98ea20eca22ac4550972078402886d503c20eec18787570a4222542f296bf0af20424340876a912b463c9aa8275220914863aa87570e8e0c3c2c58a5b112a14844a288e30ed5251640d85ab1c21238e9f385a51bfa1c7c466c3a726f5148640f852088ab12e40f080510daa0eec18781e108aa1dae12c93550ed51b560a2814121a511561a881e107760c3c3ab84550daa1794b5f857902121a063f987ef101e1a0465a821b039e095236ad1f9231e48248aa881526aa43543f98dd121524bfc900920b07de377c26188e288ab115436a85b323791b566f085218b524f9a25cc05106a20c643c487ad0f5e0eb41d78095119a1d3c490949d10aa481c806919122aa1b5425c852100aa3e9a42ac74f10aa31f459c85a50b2631e464084e52dee196405c896090ab207442a492198da2a346338c710b5247e440a9208919b0eb41d787ad04b24d54290876a905308740f882548ed7310413ac1db04aa08bc10e405184ea0144076c0ed0bcf430c68e8d0881db03b461f425ba736412a076c7ad04b21d449ef83b280a30dd402881e101da412c82393a7054a3d0482e87ef0dba5bcc7368e6f0fee18ec0e8840f0841078663781e1103e206c64641e19916207464740ed81da4f8407683ab012a01442db81e1029a056c4a690f721f107861d58095274a07843c8894d02aa05743f9952283c34e941d58095208a159c9f1894c81db0dd412d805107760c3c17080ed06ea1b7444a88cd2de6179c0f0811d0ed61e4481545e78dba5bcc2f3476b84ea04749ba902b20121bdc2b3872b1052328c3b548cd877622541878ef307761d5c668867d0fe6203a44ac3a3103e223e40d8b068747208c58240ed86ea03b412c93df04b7096462081db04aa128c21040ed80a20dd436e83a3022e0eec18780ed274a40acb79811d03c244240ed929e81db01441d1811707761b741ba88950f2203b4b7985e703c3045c78d8f1903c21fbc31d910500ba24840e8840f046200540db40ed861e0c4407682a302323fca076c30f06221bdc02c8ef305c2045c1ba82751f0e45e404e825b111e4b7414783f9119a15940768221094e1fcc49f48cd822e2ab244ac30f022e1b741ba88952de623342f3c51d0a3e15442f348cd822e161c4a28dd71e363c6407081e10fde2fec31d82312209225608b82751de60c4444a928f1fe50c461889000912b0b8437b82a31f0e45e43958895119a1dac2b28aad8eae17921d1c05108aa2ab49d29159237605341d1902a955b014422a83ab0b6e02544a2894d298a4f8a4a6d18f029a40324a2c791155916de36e964524ba532222ac82315b5014613a8ccd0f121eb43d783ad075e025422a8e6f209639b4826905f208e416c82e82eb0daa0a947e485b71e8200ec25c874f0e7e1d2c02886a1270e505440387f888ab0ebc3d787ad0f1209d42b78af9293a11548ca920d22b2482446f85af0b4a1ac63a78c7c88ab1e2413a84550f12159c3588c8127ae499c63e85a518f11ac62b3881d0b5e1ac44a6894525ba1c5ca4a919295f31e2413a8c6d151a2be422ad19122aa481c02c845495f316a42ce8c6727aa31a22b7c3af0f5e1eb412c8e7d2676159c96d856f273231040ed82550126491457e881d15f14cee8ca920d054a456296dc7ad0f5e39f412c83af0ade))) (q (ReplayFast.packedGroup 6 0x2a9c18886590b12177c389432588420b3602f865d19290b2e41283570e6633344118755059a0b2c1928293080e1472192cccd1f520c94210805f0cba07447db85f31f812536139879d06e2006c948840d0dce567c63e48238dfe1b7468447139046161c094427b8e660bfc373827a865332047d48f03081a1c4c194904f055e4172411d1d122aa0abc90347c18dfe1b7428e87588f3b006c381879d0f4a1e8c0b1800306b601ec139479d80361c0c396879d069e1dfa3cec01b04da1c0c39682730dce3474466474991062a6c3f787f7265d1c5e4a6878b24111c469029059066e46d2378c72d251109f613e8f328da74ccc827402fa3fa415c0178fa2815702ac8124681978216842c78dbe8c6b3e1c1718f6a89a7454c26991ce8a431b4c38b871109f21bc47d5451f92461c0c396874b11990cfe87e8ddc865b23942f343298652475419f91cc86530cb419491fc8a3b1a841d3825e89fb1cb4381869d0e921b3222ac12326610cbe25383708623188c31a947285b31d3c9c342998b2616a46ea40918122147c81d4177860a39b2094d4791bfa383c2c68e1a824707cc341411582ee0f4a04bc6592d890176a8496de80a33e9c27c92008037014402e81150036078404b812325de1cb430086f90efa03fc2bd8c8f04b5025e0f0872d08aa0cbc30086f900b60d843be827301fe025a028c11503c2014402e812884bf4c843e0922c845f379c8e5405180a2045400d872d0dba1be4441877d0b8608ba0e6d03b259607742af96c70f6e083c97f405180ba04540f08129022a096c02e801b00a24bbc81d84fd0121014600d872d022a1be43be888324961b7412d81e100ba0cbc507831b012214840e6803b0f3a014202ec1150036097c02e8355053205040f083b50612096214cc01b022a01741aa83b884fb3e1c1758f6a80bb097c08a801b256a0b640f083b907760d4c187830904b231040ed882904aa518402e8f5a84bf045400d872d0dba1804a4886f911060d543be962309ca439418783090756096c0f087f304be1474553858284bf1fbc272865919460c4434090d304be0464719932f03be09c60d9842084bf3fcc1518f32845f0c6c466412988aa048e373822e8123048c0488128845f115412f803f04f904563a8829900361e9439c82710036208c396809505321ce452686e725de505c0088013002e012410f88cd043a08bc08a4a4d8f4a1e8412f87a30e5a09cca3689b10e9e1e1c92793a311c7319463d881d18f1208e3a8801b05320d843d2882304e309c4139809f026e2be2411c09500361de400787770e5a1b44411488fa3f2408c2a191f69047006c3d287a104be1de414c83610f4609cc4d8874f29162154534949e85331d4414c82710532006c3d187a10f4a097c977903b02c6527a368c6e7119907e60d681f88adf07c466b44d385c646d218dc4bd097e3b72091c1231f910a6600d87a50ea20a642698779001e0c6a269c0951d460cf639e8c4729b2396ca85431b8e961cb43bb88cc8533006c3d087a508aa1d2c396831b187e1de43bb800f119904a6827811d23a101663998c30806b4a9439981288037006c01a829900b20cf21d1c1f72435048e80a8123204d0cf60f0845504be0bfc13842998532016401a92b505b34f840f0429980360bf402c83ba84b70e8c411888f15b504a63ac86e3127d016600d88250e9e0162076d32721e102ae8e782f122a5018654f947710ea018426986750435016601a80590f661d4404a801b0e662ce405585c9015e03b4a6c8e5b2a16113416e80ad27b20872076c7330e963c3435087b30b924a94751813d10060dcc220851910da1c24314862f149902ae00d803500b21ecc3a88095015639b4a6c8e5b01da007400b8c2881db006c7368298815700d402c8455293e006c59c87b30ea2025409480a910ae03b4a6c8e5b021e006c01a8751293e04a40548857127e1ccc3a586a110060e9c38481f709d602aa076c7512d8603b2094cb390f66333481d80ed8e661d2c35092a50f6e24fc1d387f50e125b149be40598f5e296c00d87330e9600d43508b3906461d4402c83af0e7a4ac462380ed0b0a0064009880323f64bdc19e8129282a1fe41d387090c5218bc16c412984b2149c6394059803600d40948b3906461ebc3a8878907660c641a286d10172096c490949d10aa46449a2805920b5096e00d83230ade096a368c7af04b23bcca4e892082532ce419187af0ea21e2475181290f6e0c641a283af04b22484a4e885526e63e9c02a93448253053473640358036209401a40918252046c82d403591c6337c36880910eae435400d82fd060a07849bb8ed1155a056401a4aad955a14842a193e691c7337c36880910eae006c17e86dd0e66283c52d8aad0746073429081e0839b4f9c2d488e281231b4466f86dd00361ccc3ac8ce70e3e1f8c37e8f19039a1ccc067844d049a024442b95cf085e255a0e6d55d039a024a78cc6d100361ccc66f83bb029a055c2264e6f9e3a3c6c87b8e6e889b086ca3e844c9da3405480082a11fe50a6673e829903a6569cae796de8533532c12a88292562215c14c84a106e539f6a91947d100e5b7a736c0a31e71396e75a8ef105e2396a66fc6d119be0cbc0f04d1d8d962aba684c7f326f5339e3998759112a2abc91746d180361ccc3d58a5b0dba1b4266fc01b0f5a) (q (ReplayFast.packedGroup 6 0xd6413980652976173404887b30ea20142048c00301f6006c1ac82730dce0194a5d83632b3e1734640826325fe0244b7b92a925224be43ab968d27ce112c19b40918036000c1ac82730dce567c621405f85664ae2028c1472d5900be17f8cac800b539c968400380a200bc00184b90006014401783b88007006c048805f00a200bc00180051e063b543818707083e01ec206840701264cf4a65808b0cb209cc16f804125621d5c66785230ea23342052c1f708a10246028802f003602443a78751014a3a8c97794ff1daa0a6c38183b311ca0a5a052c0910ea2014401783b30122014400d903b014a3b540ee40a58ea2004400c9417256209ca048c051005e006c1dc893d0bce096c27e903b1d462392028c0a500360144048802f02960c3ca7893c10776196c20f87af0e9e2ce41318a3a82970294028925b00360d3c6668343012200bc0a587af075a1d2c3a7873f1672025405c82cb0bf60ea404986590a461c1c98f414b814a006c028834f199a024401783bb0eae1d543a386a1036e052c32c931f0ff21c1c3ea8a3a8297006c0178091014a01441dd87570eaa1d1c1a781b70126107c0ed82630b0e052a0dbc34f199a1a8492a96bf19a2179498f87f90cee4ec413d4051836e029401781cd0e9e1cfc3a5801b25de1ebc1a78ccd0696024459c88cd0f6e1c1c293858700a24e5c90185630d024d9c575881d15cd0146293874f293e2484471885500a249d20e6c0a5036e0c3c01783ba836f006c052834f06860d2c048802f036e1ebc1d68ef3012a527c9488ef30666403413e823321f20ac427d8815208e2bac2b3926715f906de00d80a5069e3334048802f04b63bcc7ac83bb0eae1d543a396c72d7e17a4668931f0d42141c33b86710526077c210417785260cba076c4130829029600d802f014a073402f80ed0e9e06dc99e817724e2107c0eb83710ade08620dbc01b005e024405281cd199a03b439f8751012a1d2c35087b300f609cc72d94d906ae0ea43a8805f0126532c04593230cb2215c00a863b1e2e50ec20981b681db006c0178091014a073402f80ed00764cf4ab69415083e098c14e87050ff21f543db852328c6157c286867719a103b600d802f014a096c02f823d03b603b211ec08b007a20a2076c0ed1fc9073602f835b2982107c99e92fd04e50296048828d25de3ea40e6823d0f66157c666802f00361d2c3a8873f1672077404a87b72596081446687070526178433b86710cfa029429e82d924ce5a3447194f900d301a4a3684f909a50a3611e8091207607760178751293e4a447d441cd812200bc00d8703039a1e8c18d81dd293e3ea4373872d1199073600d87030e5a073435f8d1c839b0244017828d25de3ea40e68780851b006c1ad87030e5a1b44139423d812200bc0e6825a812302443d08ccd1855024636e801b0dfe00bc048834f199a0eec3a388cc82c7079c582409180361bfc36e8727005e08f412d809102c6077402f94b3083e4cf20b1cccd0abe0a34668874702c508f637f86dd0e4e19643968a9b29221df468e86a1132a4cba034c6351f2500be03483110f4a00bc0a6823d05223a8c0a892ef16721edc1d28789022e30fc9ca909f15521c42188c069047a00bc18783b485230c3c3d683b4847b00bc0348151029a4bbc1d781e1074a00bc034830f075e006c1a7815502a216dc0a5d105221243dc8204069805e4bbc034814b05223a8c472823d0f66053c14bcfa9187d0a460a58069124600bc00d823d0f66054c3a5873f0192030446694bd052a07cc10c84dd04f70a4c210423d80d2248c6154163874e2a9a0a5c01b0a3e01a601780691d46006c49e84fd065901a600d802f02c6025403492ef029502b63ef87fd091501a697786ff0dba1c9c32c8895015a333436693210e661cc41e494e700d20a4422a40698dfe01a43f596c0815b1bfc39680ad0ef9058e066802e829707847d492950296419488340ad8d2a1c0c4ca8748805f08f401783b1075e006c0b1883f052e4ac4401840d080e02b422741638f3a333411e873f00361d2c3508b390e9e00bc1d883af252202543d787ad201a17ec87c82cb062210342098233030e2054311865911b6135c0b1920304f64634688431184c63c0c65296f709ae480c2b183110676150c38843119a1a163c685427b987e31cc388416382ae04ba055c6811b9900be017827b012a4a4419e8272805f09ec18c801b065209cc1ab8163012a51aca6c8e5b04e608f43ce87b30bb617543c481171672568c0558311005d0ea620f82cc805f3ea4369802f0a4212c41d4432984f64a420b1c23d0f3a333400d86ff0dba1eac0b194d1296609cc203873311cd0c9699085188623056473e427b8ea208f613d879d199a006c0f08325076a179c17e83090eae1d1c194939506220ac484f800302b6055c78187070e2e161c206840708264f9c737844b1dc208f426d8337994e223a194d4db080e1f02192c27b0f3a006c1a583430756025419292910bf643e4165823306661e2c40a8e25025e50946538c2503d24e3a192c01b0f3a33344114311a2b2411c19b912885973adc72e8ede84f70b2c3ce85e711ca09ec3998ccd0036078419486ff0dba536c78f9321080e1462165c79d199a006c0f088231902253439988251f520b2c04a88951cb6536419282930fca0e9c366922f28e6) (ReplayFast.packedGroup 6 0xb669b8858b18765b441d4405188e2025404f80b724c6084497f821308de19549c586af26e2115c1c9805117ba129c7ea881b05b20fec6bb84b1096a235425c884d06e20d8a25ccb1b2e262da2258cd4717b20cf45ab43fb816e0e4c3d7901685b3162c61d85bf09620b6425a8183119e2c6cb318b9285b32f640488d2f1aae07ac43387fd141101461968457103602541c980b725fe4dc416c805107f6329c25843fb8b16024c37681351e6221343d488d51dae3cf2028c6550fca26fc1c980b700a20fec25c8b8109860eec80c44b9ae2e0d8a1fdc7e50b1619542e2809307f612e432084c320323cdc3d880750ff22cdc59444b98d1e2dec5b18b130a62038423d87fd03d626d21fdc1832e2e3ca4038878d2e363172028c0511a8e2d5c048927f06e101462e283fb16422d4c0288b4e87f71a2432184b90ffa0fec79f81eb0c2631321fdcb0b17a6382c1fd8bce897334ac5e58b0d1a510b6604a8393016e4bfc9b8858b187616fc65383bb1ca23f4c16c84b19732307495f8db285b31a2416c818316362da45c9848b8ffa07ac47e42d997b22d5c16c84559e7e3142225c0e12cc6212422540518c8201d4028444b816e5942223c8b7177110ce32488632bfd0ec632483b0882b01cc27080e112e62f0c6ca43c99b46181c604960903d656d204fc655065a115c9b883c90d5e4e2c237847116de29945c68b1516ca027c04a881b03d60e4c5c585c5170a038465443c9a4c61954196845727160844237847125fe02545c383c91ba230446a8971b1b510f261e48bf31a6a3644657841183d63ef21e4d3711036027c2088c3b0b8a0f245658a7d2e362ada1e4c64303720e4c1e48183096a234c49d94f322ee06ea208cd4f181e5c6c6d343c9956e35045e88b031a950f06270895487631a240c184c3185e53ca1d4cc3b249a373c6cc8ca717f6375c05b81eb1ee90dc603995ba866f4dbc2c3432d8d5e4bd4196833714c219549c584ad14f2084423792ff158e2acc56c81dd83d607747de4337865a174419b8a6d103629ba19bc655095a08449c585d1065a11bc97f8ad9066a206c0324335959e2af4b8d8a82865b23bc196833516da4dc432a85d10b724e2c5888b7101c22ddc5bc875d0c0624144378c3908de073219ac32d08ae0cdc23783a929fa0e7c40d8b95163a2dac7a38334866f0cb422b846f08e20ea404a83930ba253f45c98b1b194e2da419ac0e103d632a2197d68909690cb6477833706e20cd41d4846f26e21954931858b04224bfc1d88073065a06742818dd91b2634dc6e98b3b247a0ca2196c64917ea2ff45e68bf70d1a13843ae85eb03060cb45ef819f0fbe24e49bc432d89c219243f2832f0f860cb44ee8ba6865b23a447592ad0e320cb21d8cbf11b1e371c4178dbe87531a4c2dc853328b21a9430f83a5840e4daa1b8c33729fa4dc432a85b9095a084440d8371103611bc97f83a50a0636bc6ac971b1c310e960398c1917b6307c0c181bb10be49ac4ee8bb086e31954256821111de0dc2196c32d0ad10dc6604846f25fe368c6a4971b1bf50d8e6038da106b307ac791433d833a11fc4994337866a23bc9b886550ba2162c2dc84ad04220cdc6e28bfb1606375a19bc46f194e0cdc19e8c24866f115c23892ff012a0e4c1ac8363066e36b46ab971b1c2d0cde0708333066d0d8e6a3835b9bf25c6c6d04359980e30745ec807303065b4a19ece011606387219dcbdd04790cde4248598866b302c9c581f10c3e1a4c2a8936a866758dc40a9662865f19243fc870b26064acc0dd432d8cbe17f2194c643244906fe0f881bf2b490c960f58f3a86231ff421942ff9ca60bac75642d9903634ba166c487203d06fe10b81ad037d0b2e2cf83c0852f00f49ff4291892612445e3428da19e44041f790bc84fb43643b0427b9eaa43d415890ba84eb2e9ca528c5a832b19040f58194847b06dc7358d7883bb2b7c00dc01b14f106de33281b6839b2d842498b10836f52845ef414b890e29da04fc48717d1025e0d984a481232d5c5ec8b3b1a5d01a620884ce80cb2a14568805f957e5c6c56c40518d1217e2017c2bb1f09006e2498ac68007006c001802f069a01440a083b30ea20ee2028c051000600bc191801b069a01943a880950af2017c1d9406580a2006c001802f069a111c1dc8145074a078202fc145025d014695a802f8036000c028802f00f6019402f827324de51f409f946104e90146017801b00060d64028827300bf04dc423841f026e211c4f594870599014603d802f8036000c02880651daa173401792ef1d463ea40f0875116721ecc04a87b7027a01a4a1f85c111c500be00d800300a2019476a802f04e63ea4656875103c100be00d80030b9a01440328ed5005e400c948875103c2179c7c4805f234e473419a91d480a3006c048829300a24bbc00183590b9a019404b874f0ea21cfc3a58095013e5b0c466409fa9ce0f2404f80ff1e1a14f49908454812f02443f2801b0526014497781e11f5238d436e87270cb2104c3f9941b26f5024602892ef0036000c1ac80652bfa52ec7d481e116721d443db809500d2025c47140518006014400d835904e60a4c37380910d961b2400b9417155d0246373801b080e0c94916929080a3000c00d835904e657f436186c100a231bc00d80030b9a1b9c94892e10eae2582028c0030036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a549f784bb0bde008c25e801d05f639fcaf6808f0f4e1ea43de48eb930e11644c647a7801e197425d8021002e0bec73f86af0d8a007434a93ef053e17bc01184bd2bda023c3d387a9834e547c47547a7803a005c047800f097e12f4010810b0b121ea43d383cb294e2742475c6cb00460f5c0d382410286078c10a90fa85f7003c34a93ef097e17bc17d92332a161292473cd951b1e130c6c848e5a1c240b487848e391c62f1467d848719e9238e47184831c55238e5f7848517c9236e23c8477179122ae12188aa83d307dc0f4934e919b07c44d748bf8bb6599a456c19f27b922ae2a780ee911f1ff43ef81a303d6572c377488d81fa0d8a43fc2c7127d02fe25580be90e71da492b486f88a21014980486387663b241da43d98a2e0f622f0cf9d1f764c7466040ab8bc202aa430c6c10fd214f242ac2691fb5211e17691a8905f3f847f282ef1fb517362e68528825f5baca2b812e90570d241a38ccc904b1f5c45f482393720092100c20105a24c02234c1eb08d1201607f8ed28fd72e440748b468fcf12ec456800e88d711ac5708ae723922c12339c4e329a5159e33c86730df64c82235c46b0acd1f06af796608f6306e403896748f4336946cf80a71b61159e2b38dfd0b4a383a3cec0d12b711e3667c8c6101be4fa23c3c0e119c51e060c0817f10551d8638c85fc8e931f0c31a471789365642389d2ad193d1c46348891929a51c1e25e84bb0a451c161e28b1e8ba319642e846ed99ee2b3406f8bea8ccb16c4332469b833a4da434d46e78d0e1a145c344478e8e48b4350966a885701dc21542ad8fbe111a13dc27b055a3d4415990c68db7012c65d46d38f560f2a2fec6430bf90c5eae6967d00920c5a157c6870b52547203fc08500fe06bc01283cd083907fe0108019002607fa156c27b055e0ab47af46d1a2a20f8c8f2468d9d46573a17dc2fb127919c62d08e128ccb0e749e7465f958a4aec558465ba496336a31ad6e924a2029a30ac0751bd915b639a8786892f16740718767275e24a495686ab0ada199c24b4613903234fa2fccf9f1a6d1786b24964e8bab16746eb4247848e2cfa2e8c7e32691173e43283d88b9b056429141ad89ca17349cf41658b92173c31b81ad02c9173e07e81fb1d99173632c9308892f1f7c24b9706817f2efc05f45b78d324f9c40c8dd08b2320646cd43258b520c922c6c76728a90ea61d783a886cb116c1b242bf8b220afa2bcc593089509f63c4827c806713dc019456985c25812040c0cf01010d8e18d887e845f116c1b1409f8b1a027a094c22f0251159e08b89e48a4304f454b41238be6048a183c6590b9d0aa61548306806f0f9c01b45198ffe146209bc14f026e0c6c06480c104864cda033c1b300cd0ffeb4f83fe8a3f07ac30a451d8c923372040d13f0101143631886da8a07117c68a43078f320c1a27ec6cb0fcd13864ff89fc89b7404443944d788b22182244c4892db9134e084800f2789133e4028cc28973124418840f58b1603d2258c81917f9122e2d08ad288674ca418843c1848254a215ec0b706e103c62ed83af078203c20a5c2bd029510562978cd917210fee2ce8dc887931c0c3d9429188f60a421e0c5db19650ea63bc8cd319b1025e12195a5012e08ea1bcc4c12d890d9623c836511550d8e23c838d257d0cd631f94b0865b1674099402f87660de401743258d0e02dc3b642d98b5e16a46de42bf872e02dc0708531026223e442486612d3508f60388bae836f1ad49d4414b857e247a04fc4c30d120f02028c8fb1b95006e32a84c50caa027c93186af271611bc23882070422084c04a92ff003601445bc8adf1a7e377c05b81830296129c11e8fd48297025456f80b725fe377c69f8b79065a105416c809307510146931821125fe11bc32a938b0d5e01440328a6e80a3498c10892ff08e20254109846f0caa4e2c3578457016e0e4c0db805117ba129c7ea814b163a2dac1928b5e82972f740c18bdb257e34c2028c45724c61abc32a938b08de084497f8471012a0e4c0db80b70426081c1968051029506de5cd8c1f06b236d20a5c7e5012a1abc32a832d0d26052c1fd8ba082971f9404a83930caa0cb434983bb016e3f4c1b181831ac901463f293710b16195461d85c5137e0f2480e80931e6e56248c184c31606386200dd26304224bfc238846f0caa4e2c357809f00a22b640a58a6114f22acc563801b0821052e97f8ad908ae052c40d819482974bfc56c814b0129065619a8a6c8297052c34485eb0d1e4dc461d85c5032a06dc5338a5714be296429881eb0ffa338468a41b7836e2a4c1d88a70836f29ecb8d8ac8832b297453a8ab9156a2a240ce84c300ee10ca028c471012a498c1098211040e11bc32a938b0d5e027c1968693016e01440ca8789082a06dc2538e5f1faa2034a0e92d1206a0f543ac90210dca05c48174415812a1e2432a832d0d261f941fdc3bb06c70e5c3c480b71ca64b44b494195816e4bfc9b883fb036e129c7ea8415187617141b1819516e62fdc6e08d951ae61924446419583062c445b08b6d16e206545ad44159a7a37740c18b7687f702dc97f93710caa1f9416c89bf07f6371469e8ddd16ee130c0c18fd687f7162c2e2809306c60fec5b98bf71b8210546e943fb8bd61a241d48b1116c2122c5b843a98306437c7944363969a2f3469984151a6d) (ReplayFast.packedGroup 6 0x137c07a8d44803b552c998401783e20914047400f801e00741b3400f802e171c007401d801e2c0401b80230042007425e800f002e58044d3892301b240f43f38a23137a287424d89410b42209cb304037803a28aa011c01d1446008400e84bd001e005cb0089a7207a172434a84bb0fce008c9f78f67095627ec50e95030b42483c24a89bc804700744d54021803a005c5228a1a803b005c522801d12de28ca00ec4bd001e005cb0089a7207a291434a84bb006e00744db89cf27de1f9c1268f67090612aca80910c803b00dc25e800f002e58044d38485103a1a3c25e800f002e58044d38f0d0eb640f42e486950976008c01086c5003a26cc4e593ef1ece1f9c0458a010f520a7c2558a4b147a068c40b85eb098619044b89199241e245414184f329aa3eb201bc4bd001e005cb00903d006e20744e587e7147a28341d889f481171ff40878a10806f12f400780172c02269c49180d9207a294c4e787e709065984520927d12821684b174017801e005c00e8037011605fc160808d03020c841ed8a33144601cc25b85bb01aa1e9c5298a5b134e1e941fa44b781160b040c083db14660c8451e817f141a5c5c4fa43f5870e12147aa92cd1f290f6e4d4808a86430604045800f160226720c0c181134605fc04581810e9e0b0425d80170046008400e8a870e9a28dc520971713f1060640e81808583003c25d8e70830306040bf8647011600dc25d86c90042264c4de8e89150e1d3c4d38a21143a043c2d493bf2a2a281c16f8929125a1fec24886ab11da0b043ad88170c2e1f7c4fd8ccb0cb221f450d42c19326191c9df8935109e003c25d8017097e0074666972101b2023450d8073098658d47c583211f7106060bf8647011620744c9874f143a4efc494927d1676043c503417f811600dc00789ab1602260c4d9408b806e022c3b289aa8263037c3e0408b86ce19549c584bb001e0d9c04595bd0262264c50d8073137a067425d800f2b7a286c3248a2b021e281c91f8b3a826304c41b3808b02fe206c4d1417f8976003cade8a3902fe206c51b417f833a003c34a84bf0bde206c161885924fa222ca858a18826312ec0078367011656f400d813105c212dc512897b133e28d403989d926e20e642c585b9147e295451884c312b61f2c7cb84ff048a06040bf83b9105621a442589cd06323e2c59d81350266026c16080dd10650e9627a8fb0811700dc00b801d01150da60c181ba86cf332452841318d921b2c36286bf0262006c387813100361b2436586c50d7e0fd41b381310d7e006c36486cb198904c604a86c90d7e1d64098855f26e2182c0878cc905f6284a098c6c90d7e1d64a878037026259ec4144367903a295217dc45b0005023e00d821a806f023c01b800f0d2a4fbca3e82fb034e0d9cb5542fb8d96008c007869527de023c01b947d07b6498c25d8a870676129c17d8a05143250444fc42fb86d20bec40e8a0085f70da417d881d13950bee1b482fb103a284217dc1a30fbe003c25f84bd03d65c4c377858b05f50da600784bf097a26f44fd8a070af6068c3ef858b0ddd023e120808e84ff12cc001408f849e00dc007869527de005c01180210d7e00740878369011e195c19d84a70eae025413f94e9074a08cc22d845f13dd0e960078695097e17bc1d24369801e12fc36484bd00421b1400e810b0f7a16243d1877e86370dec14ec4710129023e1278037011e0a743a8800f0d2a12ec2f784bd03b6077c3f796c685f727d44f689f3138a26e214ec0170d921afc13f829d0f5e1d6214ec10f004202540078695097e17bc1d29004811f0c6c0478a5a8263003c25d84bf2e1900de007869527de1b2c01183d705f604c406a800f0d2a12fc2f7950b006d035600785bb0ef2296a01bc131006e035400785ef041a202491b40d58d7e04c406a801704fe007401188a90c22003c04a82fb06ce1a549f7833b094e440c0e8d0c105d2438a01bc6bf0262035400b827f003a008c4548611001e19740e882fb06ce1a549f786c5006e075c1b483bb053a557419d84a7250d00de35f801704fe02540dc84bb0776557401b4707a26a450c1f3907a806f2a74877906d006e43ca308c00f0cba04c40e8869527de184232bc99314462f8c4de46118bde12fc007869524da084c10780d50d96008c1eb86bf002e09fc47c880720f9074612795e082631abc09882fb06ce074466680d914b6162c010801701ae02cc011801d104627c44fa84710006261c25784b313b504c617d836703a2296c2c58021002e035c25d8f670166003c34a93ef0d5e043c238833b0af604c4001457b944626f44fd8a212a26281a098cccd01b2296c2c584b311d611640988a110c2226ea1b4c9d713b2207c4e84367802e008c2698b4083a3008400b80d705f6003c23887790d2a4fbc3658023003a0f5c1b3831b2bda0da40e8907d13e227dc40d89f883a3003c34a84bb2a421fcc35781d12d8d0da632e800f0d2a12ec2f784bd0396075c31d87ef0d5e5b1a1b3c2fb011f12ec007857b0cae0da41b383550ef2197434a93ef002e008c01086c50d7e0074087833b2bda1c1c393808f08d648541e58001241e13e44e94707801e1a5425d80170bde12f43838c990a4923e64fa89f1103a27e23d4ca010fbe294a3d3c00f127a16ec18d4331a35245fc198905085f7008400b865d001e)) (q (ReplayFast.packedGroup 6 0x117c6db82bb077e10b446288bb106648a2058c2e1184237846db81b31c4a02c468d95ad07ea0aec4408257160a2ed470d87830ece0ed48d74257822e0edc86e40b183660b840f88de12a520f0412b84a3173a2c147718c8b0776265c7ad8071227204140588f9488c311e435a8460834b013c2178e1f08de000c257893f0f86117c3568095173a06941269560834b11bc001845f012a1d1c3ab84af1c3e24fc3e186ad173a2c140d28d1b160a383c70f893f0f860e9c20f8d772752219c38c80a71bfa20ae38f8540834b11bc001845f012a1d5c7078747095e24fc3e186ad173a1b8c40195d3295638946bb83bd2cee0b1c3ef865d0d42068c20081a5117222f438c83a1014e583c6fe80e1265e4112238c46f0006117c21780951c3e2bfc41543f59b6e11641208b9d0486270c68d84770d2e000c2388211012a0edc15d92ff1c3e060c848909b1d020fd2415c8271a3620ac2428e24905735dc12189c300cf127c401846f014a23ec49f83231dea1fd40334827973a060c3218d1b08fa209c12193f91386216c49d871911a612d422c845f1b6e025449f87570f86146c70748279a3611f45ce819f07f2060c32181f11056270c9fc893b11a612d422b84590432209c6db482b9a3611f45ce882b1b6e11641df969d012a0aec21688c511762ee4419c7df1c4920ae98b8b9d033e0fe40c181f1104f24fc3e1846f0bea2e74a09930726024ac43ab94011c1d208e9838ea32601031e06980c6901307dc237880327e51f9e00387e705ca0b8c75a47e79de20ba475647cb8086082496293868eb330ec3ac47bd94be2c8c03a8b628eb323bc3ac47b9903a314a007c00f11551ea600797048f4f003c439479d801e1e722b3c00f0acd111e0078446820f003c083407f801e01fa078c00f01e1097e007825e8ed3003c98f40c7801e031a3b2c00f26811d4600793368a5b003c296474d801e210a3a0c00f0e811c8600789028d43003c350450d801e1432387c00f13c11bbe007886c879f003c1e740f3801e03ca36bc00f2cbd1b4e00793588d9b003ca9546cb801e4e22364c00f266106c600781b0835f003c0d740ef801e03ba362c00f26b51afe00793bc8d37003c9904663801e1c8226ec00f09b90e9e00783a68caf003c94b4611801e494a305c00f245d17be007922c8b77003c3664025801e00922bdc1eb0d3513ce007802109b9136e5489136897f4a4436944bd8c6e189c99c448f8522123c5fe44bbac32370c6ea85971bc112de43288fb058d125604d86d70065113e2278e4a88ab003c9ac8c34889f0b9c7574437831a456a1fac73d086e0b5cb4f927887b7393c75582f11db10d9e83c82e71f9d0c8689882f5201d035e0c680d7270e007c3dc431ba12a0bac7ec41e79d7e3b0434141638636079c0b185930b3a383a0b1c163063754f418d859b0b3e2bc218dd53d15da16cc70241e79c36079c2d48e068583006c407429f801e17441d3428389b644948a14253a46654a4210424f801e13ac48141fb8fca12920dec00f0ed207ecaaa402f805e02520d4d69d0129060607b831b04fd043e3d7937081ef11641ac40f588b2000a048c81b009d022e3e9808a811f553c04a404f809e2f6403694fd1ac1013e0368d61011e34f407a8abd033a01b46b08d65090e4dc42c5804f1a8e493407b8d570c1a598c42c810e809f013c0368d610caa34f407a8abd033a359424386490122353ca2c86631aad024607a8abd033a0244434893b0585024669e806d1ac24dc42c581b91aca121c1108091264a24fc21786610cd21f0c6ae817f89864d94053404f9a7a01b46b093710b16195407a8abd009e06740dc82211aca183c30b87df01ee35dc6a38b031aae51646a7817f24fa02449a9961082ff01cc474885910fa06f46ae40f79a7a03d455e819d00da35846b28487249a23bc6ab95c31a9d03d6036935d1ac103560ce8cbc809f0354036804e81ab3594243806d1ac2094455e801b01aa1d5437287530dc602547cd8d4f127e357405b8d2f08b6551c107902281ab3594243806d1ac2093c5ab819d04a22af4110801b01aa03d432a93710faa162c6ae864301ee07dc087885924fa598c9a98d5719da516416a410fa59e314207bc06d1ac2093c5ab822104a22af40ce8d6501aa03d43ea8d5d08aa34ba07ac00f16ae01b46b0801b127e203c048932110d224ec32a87f90e3e0b0c6a340d5801e01b46b0801b0fda571440740cda48e025205fc01b048a22ca047c6af16ad022e40392c50eb101b67958d3c809f498c6b04037a86e0252011c8032d3d00860fa8c2c803b003c129824d0cba34ec0a189df17ae358c2438021262e107ca1b8d2d1a4602540f587fd03461f7c22d8f7f10360ef46b0801d256e078c77581a910ba085c92992910e9e568c027401d801e01f40419253003a085a010c41f001e00841298193031e09340a1865d094e008c04a8ecf08e20334aa7867b0cea00dc1d58ee8806f313c6918d2d19d6003480940238042094c69d8d2d1ac6008c69187df0ffa050c5eb81eb0326063c1268c4f1036358401b8ceb12f23d349404037801e51041d781d702bd008e22d82150005008600782530326063c0be824d0286277c6ad865d08de07dca3e88032ac22524951934f01822174599841f1a9a02fc07b887f189e113c9808357068a01b4aa28f6302ce) (q (ReplayFast.packedGroup 6 0x2c6c24384b308be023c1dd8b8b0d1208a42df8b930a620384b31884911e604cc2a3806f06f108a65bb882b127e1f545cc8b8b0d12207403393710b16208c12886930f86065423781f70a2e2c6c2438b812b46130ca8d80a701662424486821d24fa23dcaf385470cd214bc114950b023238da415cb77103a019c13b8b9926e2208c128801b032a145c58d8b6903d6121c0278459165e0e6465480e1172616fc2dc8b8101262e2cad180752581208e5bb9263103a019a164c2432a6a0b240f88697108611bca37880908064d3c46289392601145e5bb881d29fa019a223c6af006901b6120806c848f117c22e8d98811f117c47f406d8a2e091a01ac067006a3794036844708de023c001444780ce01b401a8de51b761164001829d083e35dc0f08365184a07a6120880d004905ee20f8890811f277c711845908be36ec47f893f1c261f0c3e783bb0c6a20ac7004035806a019c40e89df1bb900d6033881d011e07dc49f846f0006107c1238bfb02f62b74126884303d24c5ca3e9307006a4c02123c46f03ee090459e952510464cd20f1d307260105ee6bb87df127e1f0c69e863f0346126446e8dd702f6373c9df85a912524ee445b8aa282f71a54110846f100607dc5f1853315de086c2af93172dce18a41128582811f019c40e808f083e34f422b8d991aee1234223880d004a02b45fd40258cba1a5c0f881a72456091c5a084a50202041426e971503c6085c04389eb004a32640bd87f90fc2258a047c067103a3664001841f011e117469e408f9b3235dc2468447011e23fc6e7898317f607ac0d1848d0fbe1a1431f85eb0d164ecc113886710d2162cab9891709be223a4c1c1f124562d04a9284a5020a1372223c24d04822b745fd8be3034607ac5508dce85c30dcc1ba894d05f902562238094834b0b840d2403585c200d24bdd60301291f2e17087ca8eb30b843ac497385c2290a011c2e1004525c6ae98094897f0b8425f402f85c200ba06bc2e101ad022e170808a8403080404a486385c2218a3cec79d012902c6058809492df508404a4317862e02520ffc1ff012925861708aa492b70b849d043a985c20ea212fc25f0129255617094fe80bb0b8402e405985c20162226c2e108991e163c2809491430b8445043ff85c20ffa2b5c2e10ad51bae17086ea90f30b8443c479b85c21e6a21ec2e10879253617096de92970b84a72485785c2215a4a4c2e1254d0996170826492830b849d5493d85c243922abc2e10aad24e61708c9092670b84961492385c24aaa490d5dd01291cee170873a92330b84b4f490585c255e2481c2e12d691cf6170873c898f0b8426348f9a8e20252475d657012923a6ae68094918b0b84ab148b385c25832455d5c1012922a6170923891030b84623487f85c2507243ec2e1279121cea55809490db558404a4865aa62025242ed5530129210e767809490670b848d2482785c2445239cc2e10e711f7617092b08fb30b8496b47d185c24d7a3abc2e1271d1d56170928a8e8f0b849634711a49202522f7c74701290c4e189809486130c2404a430f861e0252182c30501290346068809485fb0bf404a42cf859e0252244d24101290316062809487670b841d943b585c20ed216bc2e105ad0ede17083b6875b0eb404a43ab8756025216ec2e105b90b6e17082da88e31d5404a42d185a20252223c7ff100e02c213bd2650c96006c97f87d5150e1f4413b82c1009620042ad8cbb088e252a1e0c1b32bb10eee2f7809484ef1b943ec8f9a84af14bc2a6419580ce06549ae94fd150506560ca935d161106569ae8add090e4dc412b819515b2156c54341958d5e29b413b82210329095e9b88add0d5e29b4579825715f616fc57496e115b20ec4027425795e64dc432a801b0aca14c42f1825715b21f5424487d10fba111c400894a84af121c3578a6d0bd61a2412b8acf04ef24fc5d9804e84af1ff438840f381e6401a0d2caef271d03d617382e320464bbc8a8406780ce3892058c755088d019e0338db7009e095c07a8de080cf37840d28de1009e02c404a8aff2d3a346c4e1848504ee019c6bb42779bc209dc058809515fe209c2178e1e84ef095c05880951bc209dc0f89233034e0904027800308b2086cb018db72bba127c59a893f031e56020d2c1a5184109de0278c211bc206946f08db708b2000c12bc29d016337842b4825704ee11bc0278db71bc2389423d80b084af378412b87571841095e6f0883304ae09dc6f083c12a5211c402742779bc209dc1dd800287eb1204a19427787ea30840f886971aee095c1708de1009e11bc6db83bf1086069c9198b41048226940808351020a2c1426e83932e2a197410b808703c609dc4f58997226a32641ea96b32635210e2378d77009e36dc22b8b9d1bc211d41df819f1c4a1f7c91488b9118610b445b88cf115e1ad417183f102fa060c97f8e1e90670bec6db47578006116c3ab46b588be12d21fac04f1aee378422f800308de4edc6db41b788fa06da1ddc45f009d095e0278257077638946108d771bc25c4c3ab43bb9bc2117c68d82571842120c1dd83f484af346c6f08e25090a095c35a83f48eaf06946db46b59bc2117c1dd43f59bc20b84ad68db7016302c407b841f1739095e6f0845f1aee095c5ce9233094a0eee237800284af37840dc819f104e387c2178de11a36) (ReplayFast.packedGroup 6 0x36ba078c0f108de368a078c5c12a66492c1d984ab1a2616a48ed4065805e11fc00780b50d6a233c93e960f01b2235c45388d31276115c79d8661103a03f403281b72d1622940788b4b172a54cc5c140fd805e02d422b881d0346118440f927a81e3191c921812126f101961108a27103a29bc5db846f00c902d61c9838d293600be017801b1cd200bc0d1801b08ae11bc2308db8815b0ebc32c87250bb61c743a5873f0ed100be05a822100361f7c22b81a3001e206c03380ad07f200bc23784a719ee2b341d48bb7075e1d3c6d58db11b4a03f46cf824f040e08340f980f081fb003c00d83b10c3a09345b340b58fbe068c23f845706f6383479d88cf0cd649f445b86ab27e2583a048c24d084100be110801b0fbe115c0d1800f1036019c056847f022e0e4c70688cf11a249f445b87192c1e1004070846f01b2003c00d86ed1b562edca9993d71b62367c3d08da507ce4ff2007c00f003602445aa802f17ae34ec22b846f053a00746968abb072611840d1841f1a450246048800f003600bc5eb8d3b08ae11bc1ac8d2c8123006c0078d3b053a0e34627402f853a006c0078d3b02862d540488abb005e348c0cf8457035a06446aa810919d60e1c23e84b511a624ec1618d450cb2235442680d9032e1e242e087251cfe118c020806f020e06ec0968133038605ac05b80b50b6a190c0c58851120d00be007801b01fa0a74007801b0fca06cc0d681911aaa0424675810308460aec16b80072df6003c00d814316aa024455d8d4500e606b40c88d550206042421182d719d6313c049802e8323006c0078d3b0322003c00d8d3b02862d542198d2301222aec22b8d63053a2edc1c98d5b0c862e8c0388c4e8867003c00d8d63001e006c69d80911576313c1cc814316aa06b406c8457086635142cc8849109a4ab446a8ed70c0510ce3f286590e4a0af640687f8835b0a7422b800f003634ec0a18b5501222aec2198d2303663d6c23984a319d60e1c25a88d5109a234c49d88cf0d56226c2378d2d1ac61f943fe81970d2e449c2498d55035a3514161861b102e1d6c9ea82bd1a99124e3b380e3068110ce0a196fe84e3582c69d41978036003c69d8191ac16013a048c143012209c4ad240fd88de34b2048c00f003634ec6b1846f0122006c00780fb19d603f46aa8d630ece003c00d8d3b0e9e33ac121829d1312449c1bd90dd21d61d2c49e400f88de06440078d39032234fc5db8432801f003c0cb81911a7e124c3fe81eb0d16115c2598d351032013c14e84d31a6e145c461953b062214bc15d8ce92a723364abb822703460674286451783d6219c99293b30a1b14ec5a644d38c7e28246f444b3832259c2219c819009d06fe26e82168283124c0f582bb0866487a007c00f009e0644309400f832212cc0a18b4d053a06fc12181f1032e003c1bc874f1a7234dc69a86e70b1e14c40a08d331f1a214a0a0c3791a6e07c434b87250bb634fc12783af19d2262404b82bb0ece001c8e181410ad9093e2ed87250f6620343a5850d267d06fe14e84b303222acc0a18b4d0c8e34fc40c804f037e33a41278d21126e312225cc74f26d9093e0c88143169a191c559824f08eb4efcb14424f8fca06cc0cb81911a7e06fc674849115660df415d8143169a1a5c22b8929126a2304956884f097210b433483bd03f634dc23a80d91206093cb1a80070a9e18ea23ac7e5036606440a18b4d0d2e06b46998d89016e58a20fdc59d0ece1ada0dfc19102862d345db8d390d0a2acc0fc8935109e06fc69081b3094629fc7ad8c491a6e036428b41f982862d3445292431a6616742fc41bf833e06443a5880d0e7e5024350933f1a65065e6938191ace62edc3a7846f032220746984191832212cc0df829d103a35440fc8abf032e16846a4872518a61bcc1178b58832f0644259846f1046357c0f5819683f306442378823103a357c6a8829d072607e20dfc74f103a06442378823096634c46af8d591aa207ac2c78197844e068c0ce8d25083e2d620c8c46f103e013c0df92ff079e08440c881970c723dbc26981fa837f050c40e8b59053a11bc6988d5f037e20ac239847708ea33bc692942514fe06cc55f8c531ab23d6c038859d01b24f1c9d7482b903e013c40e882b111f1d3c6a8482b903a0a740df8d5f103e013c22b81f9157e0de46ac858f0e5107e622b85a90e5106fe0a1837707260dec55f8cef048603ec0fc87a9037e057a411c4b3090e11e469841fb8c7207ec61a454f8cb234ca28bc59d071e4fa2259c01b17ae2f3440e8bda814b11bc05241fd83fa1284a1344698486085a11ac7090b7506f68e6902305ce46ca007c00f042a2034326400f8a9e003c2ed8964801f003c12181f1042e06f411a8363075e11bc0078243037a08d404b444ba25a3fdc173913c86f3090c0b2432f803638c41978e111a9a36946e68c0d2e2635fa197c4a904520cbc40e8da918fe344c8098d80865f115c69a8dd11b22319c67f8d6f0ffa11a2114cc11103a2fca047cba116ee207403393710b160654415893f0a2e2c6c24387f3011e0de411485b911fe2e4c1c9832e86f320ac49f8b770fe6023c40e806726e2162c34981951006145c58d848711de16fc5c58b930896598c2f788cf019612d45a4885d058e21ca047cb77103a019c9b8858b105624fc02787d5173219543e781950a2e)))) (q (q (ReplayFast.packedGroup 6 0x117c0498bab082e4e0a2b6ca710ad915c661d86a30a9e1abc3a78a7b16262ffc58093712dc230042c58c030a622f3c32181830ae22f9c23d8459135a1a241c980b7096a500c4684571935a24fc05b87c326c515b63a78a7d00362ce456c8a9314e915a60f896d528261d422a7c0bf002e010c122874f095a189c7b7895b1359147e67a80e31b2510a621384292389145e1528f7c8a1b4bec7f643c98dfe0f2227ad0e9236d02369c292270119134e269882f05e64522269c82f21e20bd485d44cb8df616ea259cefb1df1124e3129658891f15d439b448b92161d549b5447da01a0d148184479a20a3f9c17a90c488ef0b2c424927d255a4e4a234c1b30229118631e87f883b32b6456984c315a9002e0e581d9001510ee0eb81d502d10f0634b83c0886b51a4a3b895e8523238c247829108ee00bc5e442b98e0e0ae484b83e521390ae61f18c3685030ae41404433891e238a1ecc963285e0f641eb42398e861eec12e896304710a36146906f20e910562d18dc2880307c423440b18cb202c21d4c43b28310e86203840506d90dee21a84a686cb3b0474683ef1e4d0d8e19d84a7242e42b41f7915e8683076c0ac8254865f10342104311a2721e643c991610df2458a15cc2b922ca0f9c8a342b987de0f8c8f74281a14242041f290ae845f08bc8b8914b07ce4212117c22f23ea0f8c85a4269a18a43fc1f2911084cf485c8af83e523d508be1f283ef214506fe0f88b410482041408081be845b42ac2d4848a844f089c56d85ab00cd089e2d485a715b907960c885d515b906de0ef8254835b03ec1b1419780362eb40178c6c832306446ea859f15b506462d9859b15ad062e00d84bb005e062c0338c070b2a305a0c5c01b0322062c2cb8c04832316b42cd8c008317006c60a802f1ba9060600d8c0d005e37320b5c18d1d1e39e41f18e9c8283006c540802f15b5041e21c879a81e3030409d80c90ea10396891907707ce445a05acf4f1ed100be078881d020e03c405a800f0036207c01780e5011e060468f40e5801e02d4083802f176e03945a5971b1a31039600780b5053a00bc1bd80f71662003c05a829d06f60aec23c845704c2140c468889705ed00be20f80f1005e099c01780b501e22edc08381eb08460884007881d1b0e33ccb8d8b5f0282233c46b927d114e55a40728d71275e197c6c180d90b1609343a780651d660cba0a0c02f016a03c4083829d103a33cc1bd847908ae12d2083c141176e03c4017810704cd050608380f1005e099c08380f1016a07ac23c8423005e08840078457103a361c14e8c5904c20e34654872901b205041d78ac511ba16a46c193d71b01050625384172271041e20f810701e2003c05a8479126205f440e971b25fe3224117829c82433a4474d82f11c8d041e07880b503d611e40078457103a207c047829d176e041c5cd8b3114de09841cc85030e5232a4468811d112e0be2083c0f1103a02d4083808f01e211e422b8bb7015a1d3c5cd8b3117062e341c68ea8820f207c078c01b01e2019c09081071cc903c6090829d02d61f9408380b503d611e434882210036115c0c58191168e03c40cb8a6b02822e7a0cbc29d00362d1c15d83cf172e17ac21184570b922e7c254874f0ffa0c445c488c70d1219b42978197104e1e9445141978b0a0ce448195a3235646fa078cb47057607ac23c8b910fd6065c1a0889d113e230c1d089790cce03c20cbcb470ece2e7a0c8c01b020e04840b587e5079e2e5c14e80b508f206443a78b890d122cb45cf87fd0bd607ac348800f0a06233c28f841512390646007829d020e006c0908b2d04c22e7c0c580b503d611e4110845704aa29ac2818ca9119e234406c80e11182225c5c8831105f24f5c15c82688317006c1c68b2c82430a7405a800f003603dcb8d822f024232120b5c107016a00bc007801b16ba03dcb8d8d850243006c14e8bb70ad1041e017841f00360484083806682431d3c090812d8fc21f8c3774121805e107c00d8c571afe20343288d850cba02d423c84230442003c14e933f04c2129c6bd89bf0ff2130c4a4915c820f206c6c540fda5ce426a078c0e9045a0d0430c889f107215c205ac46f01e2207405a802f083e35aa078c0b5005e006c20f8d68816b11bc00d80b5053a2d9c0078db92b52206c0338bb71b6248d449d88d30a06317a05ac46f005e003c40e881f16d635ac6dd829d176e191c3f28db50d0a589c91a81830f86216c42f893b267e1c64443892d18c6368c987924304c20e3403b84f5056d00be017829c80cb0934044808102c100be237822107f2129c032802f034611fc007881d103e02d46dd8bb70e9e36d46d4863f01e20ea40568daf1b4628b42c78531076224ac1138b6b11ea1c640f2824d1ff903c6017881d04420fe425380b508fe019440f8dbb0e9e36a45db8db5001e115c67d837b09961ad479d87291b5e234c0f285a11276368c91a872509ca093c4318b6a816b00bc40e8065001e068c23f8457077e07ac23093b306ca0ddc1bd886710d221ac46188bb120210b4218922907fa0ae43338617050231141b5836d01b203fc3ad8571190501960178457016a20740d1846100ca11bc568406580ca00bc23f800f016a1ad4467927d2c1e036446b88a708ae3cec330881d034611841fc8221103e06dcb4588a501fa03c422340fd88de) (ReplayFast.packedGroup 6 0x24b449a893b109e02341bb8c492e4a01c4690813301b24d32046c01d001e2ce469c89ad0b16050c04281170d320234414817d282614349dc932b10ad023600e800f167234e40a18b4d03e202cc04680d3003a34d40428831289e17e488f408d8166162c00e800f167234e49d789290bd634fc323868b010a045c046934d1a421f7c0cf891309be1d3c9fa87a31a6a1dbca278d36811b021408b810127e9021600e800f04f602145e6808d075e06b412186c52669023600e8085179a09ec007824b1a760de4121861b028606a499a8d371a6a023406486c51296163c04b92a1027626c2042c01d055e34ec110827b001e02b469b85c91a7e2ce43a780851a7234d469995a3223e168411186190936483c2548749127d088e2e483af19b21de43d985370e9a2a9a056c01d055e34ec0078b391a7e34e42f5863f0e9e34d40568d33145a246c494881110264ab471d969904463bb2056c01d055e34ec13d874f1a6a163c69f80ad12ba1862042c7250cb22ce43a792bd1ce202149b642af8d4609ee00e8ab282731b041c3401d813e00743e68139013e207420f8b5904f62f6c0ce874f1aa20abc629427b801e027c34c8003103a04e413d89ad2c2611b624f88fb05f6044a1e3c1f111f626b42b682fb81521f7213dc1f1013e207400786991672357c31f827f02724d344d680d9064a223a112c595101d04e63a589ad0272027c34c800f00062074b094139801e2ce404f8699003a07dc3a7893f0f9e1f4498094270c3a04e40a181fd0fba3a8ca09882882731cfc350893f0e9a0e9c3e7874f167212ac12a8773068a0d5c3d987090a824df204fc01d001e027c6b18abb02722f5c24389ad04f60bec6968b3903ee200c3a7893f1ab635343e187cf0af202dc37787d11aaa546c3ba822524ce351213dc41f04f50e1e36386ee84f7027c13d8d5b003a2aec6b1813917ae2d540ce8643070e18649a9886912764b3c6274387813e003c09c89ad003a0bec6968255093a1d3ca97427b801e2ce209cc9ad003a027c55d814316aa313c03883930272358c0078b391ab6190c13d83871a46067c3ef848117465c9422d88591a5a22dc71c81fc870f04e434b809f001e128c53f838705f634b21c3c74f2a1602bc089427b8272050c04f800f0c5618a42f886790006203c22d874b0e7e1bbc69687730e9a07f491d87088273027c0a18b550d2e007455d8d63001e18641c3848500062ce46ad8643189e24dc69189ad08b60ecc696849f1dea131a04fc01d0a9e03545ed8abf0d5e2c049b88b591ab2175c5818d48803b14ac13d801d0cbe11b400786a316aa067459c874f127e1f3c6ad8d4d0f861bbc34483c70e3605f4ae78617262e199c374813902a21ecc45f8a2f0eb6351404f8d548a57007432f846d001e1a6440e8bdb16b22ce43a7893f0f9e1cfc3778d5f1aa21f0c3a686351f7e35240be85db0cb2139c30b852a8ccf573c0a9931689a71dd43b883a684f711b4335401d803a197c13d824d262d09ee007846d0cbe19b4348824d09a6251c0648667031e075c40281670f5609ec3dc44d3843e4bec2694691849a21b2336c65f08da0ebc333c41f049a12ac404465f8cce197a335cbdb01aa2f5a333c00f0d46000c22d89ac8cbf34c406a881d1a5911b61bc846d0cbe2074007861b048607c46988d591aa2163c0d4821b08b61b14882465f88da003c3518d2d0006116c0d4446d8286003c046c2432a6a100c23681f10d2e06a4a378803121e22a40ba930080b7016c046463d84864cd230ccce90c3218f4027881b19dd18f606a8cee8c331864675461d8432086c021887c8c3707c45dd461999d220746774617a62e3a4cae7461592aa4cf2301d2ff1c2917563f1876a81eb0b9407a45b58cee21822b8c1170f6115b6401886e8a5b16c430a45218c8622b2236c2430f4d08062cb9346810711b41004045808a148203ec24d010601f430882190436063c364406183ae018228ec59311f90ffe18c83fe84bf11c412f438d893a14b21b8c5970a3905fe672966081ab03541c68371090e30ec351874f2dc22b640bf859917662ada0bfc371071a0354243874f0d4630ec58096e115b215b4298868926e2162c2cc87c30d5a05fc55a456d95c62bb41d88ab881ab4dc42c58b01071a0dc42438c3b0e9e15b4b708b8701aa16645d98d4a81ab190c070966301aa216403992351a8115b61b8838d090e15b42b88c3b0e9e5b840398649160206742cc87c30386216c49d871911a6029c6a989ad0b670e4c35a45998caa0b0494c85958ffe1bba2b8cb0118761d3cb708df11a865c6c356932b1b3915b61b884870af226b21c6c9ad18761d3cb7095a326e2162c32a8b0106e2121c35786a30ada117c3a5873f0f5e1eac35087f90f860e342b88393096a233c46883330e322dec5c280a7171d15c656c8a650986298a1c6c6af0d46006c8e7838d072629622b6ca5d16a215e45a9437198761a8c2a786af0e9e006c1b88a5726e25b8458b95a3161e26b41c9845f0f5e473a1b8cc3b0d461d3c2b683712dc22b621b8c9ad18761d3cb7083930ada15c4351854f0e9e2e1c58080b718260dc45ea8849109a117c95688d51dae4f2a2b6c5710d46153c4d6856d00e60e4c2ca85990b4a130c05b837109fe212a2ccc74f17a116564d686a30a9e15c42b6807318761abc3a7801b2e2e)) (q (ReplayFast.packedGroup 6 0x65c0c48b2d034e003c62f847b04a6084c1088bb7190a060c7ea80b70d61069e007801b08e6128c25085b3191a315c62f82ad119d06860df8351038248cc1d781a7037e0eb406c8377103a2cc4323832503410706017881d176106fe40e802f176207c45a0934d0841069e0148a98834320743a78c7e831348cc1a88b40820b08fc028846881330264075c0eb1d0a0fa475840eb87be0f7473d409f813e1ef204bc059012e02fe2ed8e5b05e60bd4756409f9516062451440999e163ad41f18e8680ef00a45424057817e005a029ca6f00531a74014825b00a620744cc80771586120404c8003001e050414e846f22162b345db8ad900ae07a453540578ffa1f7c321819f0656015a04cc9ad08be027a03bc02900a6207412d809f00ee11bc4d6808788be000a03bc02900a6207412d809f159a11ec22c8003053a107c53587e5079e2b6404f8183159a11644b08a9504c212d446888d3115e24ec1fb83690f8601dc99f8ae680a7014c20f802900a6096c04c824103e25b5491981a701d212940df8105020213744c19715004a08e4043870e81332b0404c8ad900a62acc0148adb04b629e40758ac70e9e24fc56a87c30f9e1fcc31a86ef0a822b4a075c1a309321f7c9ed40e988de1d3c49f81f7262e26b430e81e28133277c029c02904b62edc5308ab315b2060c0148adb0d0a096c02987c32c4e17f453c89110e3222d441d892b0132000c4d68adb14c2191c559845d158e1d3c56a80e9078e29fc5168ad681d32acc2908ac08133115c14e83f704c22a32029c02904b62b645308ab30306014a02bc1830bd61a3c3ef848d077e067c21f8bb91efe1f1c3e288b9117a22ec0f681ef115e230c143891512da0fc421681c1102e09ac39580570dea247a029cadb0e961d3c39f8ad50d424cfc41a8ad2805300a434c819510361ad434c8029032a206c5598655271600a434c8195103609dc56c8655003629e40ce8053013207dc49f86e30f8647cc560849d10ba133c16a875928b22b4c56b83711519026634c8029032a206c53c827715b2077456340538d3200a40ca881b14f209dc56c8aab0936014c2088ac680a71a640148195103629e4555849b0ebe067413b8ad903064dc432a880303ee24fc3e18053249a1e0c08891b1151a0ee41c2905480a72aac53c858b0d262b4c0298ad728b22b543ed80a70cd20f0a029c56501d2178c3c181111cea309a014c0d50e9e2b544c7878900361a6434e93711876166459c88210b16171456987c315b207644ba897715ae19040538cb70bd62114484890d255a49ac77693cb2bfe014c04c88130ece00a449380eb034238ea35ac6af14c11a764d0869d103a264234ec99b0caa1a749c589808d3b266c4c886af12fe1a7413b8ad90d6a262cb8d89848d6b266c4c886af12fe1a7413b8ad9127e26143e196cf13411a764cd899101aa2682228c5ed0be656320e9c1d312861142348c69107320e746ee469198d60e7c64344518d2200fc95081d287af19ec33c85f10be61144229849f07ad1a4630f86290a5225240e9d2ef0cf6074c14e821c8d17390473083e71cad074e314861f00925ae42f985ed00920664977867b03a64bec14e821a8cdb0ba4724465f8cda44ac17a865e8bb7176c72d444fab4e573c10e867b12990f6e1ed844f05d60b8c72a466d84660bb432f45798af2211a335c1bd0af2405a32fc23320160ba47fa45f986fa3f1a2edce5305de39222e0d1d105ea44f22d2cfeb1fb60f947f14321a1f20c8417682e91ff5166e89e82a72239165e83d82e520f1165613090688b1f0a34007458d8fee18ec20481148af30bcc172900a8287050c472453b82c6137a29bd1c120660bac8b1452b8d3a250227fc4ff0b2e16b46aa44ff9a8a166c6a144dfa1ce441417490c48973431c7f482f5220d11d6024943888c7087c10d803d0c210cde0638336836307dc30e40bf836202fa1c3ccab1832038c5e443798e622a9c371914e866f184410d427b8e7a110c13d432d8f5e09ca157c9e70d3d09ee39e891924f20b5a111d2ef25f6573a0fcc01f002a475a0a1c14305e60bbc17290b925de3f7a0a1d0dd05da0ba47f092ef217504ce28c86ee81eb03d4177912a812f4abc3ee408d9ea60ba47a84085882e09ca02dc8032dca509a00ec01d012e2d34042805b1a6601cc0468d3b0b5e04cc496800f16721d3c69c911f09fd016e00e8d3f00b634dc00780419ce21c942e0865908c6010459c84b880b7007404b8b4d011a34ec02d8619010a16346244133803a023469d8097169a191c23a8084812f0074b14801d001e025c59c8d38812f00740468d3b00b61864042863f02862f344f1853a811b007404281170a9e2c043578bcd187634dc5a68b031a65016e0428117003a003c0468d3b0e9e153c3578d35179a30ec5a68d3300e6169402d8b031a6d016e61d86af0b8a1de434f8001066e188caed805a811b00740468bcd010a003c69f89ad167234e404b90b31a6d025e342863f010a00743a78d350b5202dc9df892b11ea095ca9c911f106102360a181f1010a0074007808d167234e434281f9012e02b605682250e361ddc1e485d4815b1f3c3e986ef0ee63b6a04bc935109e24b449d801d169a191c0428377189201c4b928d2114fe4d3469b80d9065902362c5801d02862d3432381f1010a003c59c8d39275e) (q (ReplayFast.packedGroup 6 0x9b43c2870124324a1c03f81b681fb12a418883dd07d203f48e241ed9a0a34ec0f682a517f208cc3c487d505aa3a8c3ee82fb28fa573ca09824d02820edc2fc42d588de07dc2b642bd88de07dc13987e729ce363404542a588da08cc69d41ed9a7607b415288fb0467365c22e8232854b34141bf8de30ebe24cc10082a50563365c25482ad87fe228a152c0b308de573ca6b850d017e0162100c789076907b6682837f1bc61d7c3c48d3b03da2fe424d820084672034001420183c224cc1da82611d5e3ab48a091390f0615fca8584a883db34141bf87891a76378c34b81f1036608040f08933076a09840f68ead10020a7a100c0b30f1234ec3ea8ddb1b860804119817d03065c545ba42339b8619040f887c30a363734119880d0c3508ce1db880d05f6143410e4201836603646828909121a4ab442682011baa107c5da8b7527ca05020f6c78906321d7c1da91411d5a4b4c3c14095812a203a0f4c7cf077506c68b38a48831306248b283e1228d06261f583dd23dd05c632f82328297429c8f291ff02e247da08ec11d07ba0f948cb411da30a0fac8c5410f9d720ba478a40e987360e740a040c783da0622055c5c12035023606383370326087a01cc38d00170eb420b800b083e00e2043c405080e0dd2023c8030e7500e6080810f075e021c12a811d075a00e4952874f036100e63a783ad075e040408e810f010e09543d687af0e96000c4aa8615011a02ac29380390ac2011c31784e70c221a6c2ab40ab875e0eb40a584f4810f002c0f886970366128c1d7810f01d23d6c08e8e09075a0d541a68a7f02021eb43d787e5083a007414281e90ff2175432c82a50f7e1d0404380aa854b4b44962831e850b0f5c0c641e98d2e4b443a786d483bb18943119570823b043c08e41a19b7a164c6df411d875a0ebc08081e9023a0ab412a812e823b07a40ee8101075e0eb418c878906920d1c1a187ad0f5e0a141568255000611e425c82a5034213c408e8fc31fba237c7ed411d85ea0472156c41f00150a961d7814083d30eb408081f1054a0d441a380030cbe04240ee83af0f4a1ebc190900d102a07a2152d34d001507761d6810103b90a162c285870cfe57dc276821d0a720952135c4af0005094e2b7821c8017002c35c86bd0ddd08e61559112845b509c1a2930083df07bc8bd82a31f1d07be15882a51eed07b60f6919b05463ec20f6c2b10a2d07a66f1964115bd078e1a28343031307a48b040e9868a0d1c7ad400b88420eb400e81010d5e021c210818903c6197400e83ad01d2002c1308c55174e068c0808b3918e231ac09c84990bd618fc9d786a10f5a1da449687771ffd002e07484210d5e06240f183ad003a0404001845d001631545d38c5b1672068c49f8c7118d604e43f987ed074e1e9424c85eb0c7e4ebc7ff892c80171ebc00541e9a2360aac7b6400b82020eb413c81e308421abc00183af0f5a04e43508ebf1d82197400e87f90ed21f3c3a787d122960f7c84281d700161782074c4210d5e06240f1865d075a09e400e8101075e2fe456d8c6d04c2000c22e8d970e9e200c6e691e9101e03a409c87ad0f4a1ebc05b847d0fda0e9c0e78ec11d7e0c7c2758ee483c707a4210810103c507a6080801d08420eb422e845f075e04e40f681e9028107b62c593711672365c3a7893f1b9a1eb41d38541045907a62d4859d0e9e372402082d883c71abc00141dd8006052e22f801c815702ac0ec41018f5a052c3d781e303120ebc0808141003610840ee8a7f0341078e0a58189075e04040ec81dd831210843f286590579076604984f50001052e5db8101003607a46ed83ad001e0ebc0a587af03b209840a081dd0f86078c86285a90e9e2e1a0f4c3ad001e0ebc080814b176e1ebc0ec826103ba1f0c0f18e911d1e11bc245874f101621543e587b72d41078e1d781010282003c00d82550426084420f846f06c6129c19d81db1fea049c7b641dd875a003c1d7810102962edc0ec8261003611bc0ee8255083e129c19d880d22c9077640690ca83b331ac8a2846f174e003c13a8c5b0e96203439f81eb02da3ef459241c18c9e194497841a1a14a16bcb264185886e10f20a0c02915bd04061d683af034205040a581010309047608e9038834f3ae420e833a830b003c130802f228a1ebc3a7874b101a1cfc0c290c5103a08a42d48a84830b006c12a816d8d42107c2304101831207c4080414b882e0eb20a0c01b005e069c611801b005e069c4e389c9075e050400781a1075a098422b846f17d611ec3fe8503176e233c46888d3183622dc46086ab115e24ec0df8b19083e2f843ef83bf07fa205c91483f307e210b437b828502da1f1c3e28185029506fe0c193ec834f0ebc0d3801b00522c1a0d3c1f1034e06e4080c42103664d342518a7f0fca0d34080841d08de07c434b818d10164a6a0d3c1a7075a07c40d0801b031210840d9934d094629fc3f280d9069a2e4420e83bd08de003c130801b08ae2d9c23d87fd0a06233c46888c1255a22bc21883f30cd21f0cb84933f16fd069e00d81a703122e7a0d3c3ad03e2003c0d082610036115c03881a703664d34251834d0fca10741de8bb71c42060c43d8368834f006c6c5819f0342003c00d83ad08de36e474a8503119e234c45b893b2452183c96741a180360684646846f075a068400d83af152a) (ReplayFast.packedGroup 6 0x5aec14081cb0416063c0c9816d100a019432d925922c61e2c2859160875b0a74099841f001e006c223802503c20cec2538261072244e20b6c65d0d721b0437d816c804b107c0124133883e24fc099802584820092099c74f127e197420f84a706761cfc14e9299001e0eb41268133042a4bbc1504133927e197494c841f026605ee1d4817b042d0eb6253833b0116105c3a585bb0a320f4c08381f90ec50e6e1cd83ad07de484c81a85ff242d0eb68ae8ff50bfe457a1cdcf6d07de3ed2150c2a121810e5e1cb839b1f5d0e961cb816f0737483c27c9214872f0e5c7d684fb24210e5e27b83a4871b152c2a685311ba6130c6df42c5858a56547478e9905de3a820dec1bd0af219aa1c2d19d00e246821bfd2a508924b121b8c4ff009d0d9e93b821902ea243a1b1c3ef21310d1e6e0818316d90d1634a8f44866f42dc86883e521b50b7e16f8e90854341c41f7910e8403466c15091dc83db07b410042e385e20b8c7e842ad80360ab2189c0b505760a8c18943218c4619641904299800e157472241278b4a049c7ab8f5107ca3d8211ac6290be208d20f2c2991b9906460f2819100cd0cae8678870864b169c20a43218b0e062a189d08d23120f9c8d142ff869e45ca17ad3150f510b9e74183ef1e110b7e75283e51d3d0b5613a802f0593528c5d242bb816a03941559175210e0f9c8a6418588721d540c242b1801e0a3410a85a4855b2dd40178b18854b003c14884a91e5d02d605a8f4f1f420fbc7a5426d91f6173a027c01d009d08ce11990a307d2452a119c3df07ba4212100c3ef0c8907b617882e307de3f420dbc28305722ef41f283e706cd069e9dc8cbe834b0f2c0f041058306014a07ec62d034d03ae0af8c9d00ef05040178076816306bc20e4097800e0bfc17182e71c91022e1d9800b0d6501fe03f878903ee11bc49f808b02264c0424e80fd260e573c98b81510d65022e3c4893f0fa611bc0fb807f0e661a841d3914f01160d241a2822d0686025c058805b260e1564ae740b19bc601fc045834703ee1e24401893f0fa61ccc8a783492bca37543ae846f112a0d141168105068610bc20f83cd121e09540ab81e112661fcc7b940978c5e02c2045c789127e1f4c399914f074e200c23781f700fe378c04b8bf901d648dc0458dd50eba06948f481b725060d7c783839103c106de220874729f506963c4829303c224cc3f98e7681d71e2449f8d3b03c224cc1c882611d5902c63f987088117025c5fc8789127e1f4c399914f074e1f0c2178ddb1a76200c0fb8de3034a022c91b831d2b9e37540588d7523e607545ba40b197f21e2420f8b7504aa07840ce830706e2370a04bc789127e1f4c399914f08de225440181f700fe378c34b84a103fa186c082814102120d841cb8dd503221d748f18f05184d01fe3c481b700fe02c434b81f101d611bc49f81ed01fa3a8c04b40fd927e11bc9808747057903ae05881f10d2e341403f837f036e378c3af87891b2e0aec15684a5036622048d780070e6a1dfc2e886f91b860b548d640b19a0a01fc1bf81b71bc61d7c158807f08de24fc40181ed095607fc346811280ff06dc68287891bc60a740758bf9016224fc47f8dcd01fa0804255807f25de3de418b40fd816224fc40180eb053a06dc47581ff2dea01fa058cde31a0a03ac5fc849b053a06dc6cb84a911fe3734100935101fa497c407886502fa1ffc12680b116ea370c36d94d32242219c6f58dda8403126c3af87890282089c1c5959b0e2d03f63c48d3b036e03ac2f783a7100e1f3c2548d971bc634145fc849b053a000c9a892211dee3bd407e91672dea46a410e9277085103ae6828de304021e240d4814107160a7400181b70ebe23fc6e6822701d6203c3ff80b11b8617a48f1860105aa4782075c1a911fe373411385ef0d2e0a743e187d5100e0e9c6ed8d3b046609b405987b7062603140688cb90da6370c32c871f0ba24eb42f9818d141603aa136cdcd0faa376c34487c303e21a5c139821b043a0124120817d0332224c5ba84510bfa048c14f890d0a5e4864ae4423383e23a8c93782df043a2d04a0942018f1206a40a0842f127e23fc0368d3b1bb61f0c6e68b750306461c488883b27da07820dbc78904da0a7410082fd03ee24fc11981b702264c0424f930684db1e241db8d3b04da000c22e8d97127e08cc03682c884db11bc100c201053a0c3c152925f043a1f3c0f8927704d90a960be8d051bc60ddc3af8789053a11c447f8dcd054a203c3ff80b11b8638f42d191211bb64ff448689530f3e0b5638681e0854b1e24973826d03520ee2136c7891a7634146f18d9709221d7c254826d083e07846ba83bf0a9252a48f6426d97f223fc6e687d51bb634ec3e18de316ea45b48c342338f1207dc40181b703fe07b417e856c83ff12ac9839282836f573c98b830f02a20eda03fcde31a0a2fe424d87890f9e07b414e83bb000634ec91080fd00fe23ac490841f04a901fe0f687891a760a7400187cf0776378c6828bf90936488407e88ff03ee07843af87d52ade01fc0db8ead22823abc89d950b0f06180438092190aea326a0dbcd3b07ba1f543f987f5083e15b4197840f080a504c73b85b51dde110a03fc1ed0f1234ec14e80030f9e0eec6f18d0517f2126c91080fd11fe200c0f0875f0faa1f9408981ff1dee3bd48ef91d91d46))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe423781830c8656a40e28d968303033c1068025001e006c0178171045206041568c231036019c1278a93180908a60178025001e207c40e8229184a2c7412781831fe230220b8c02f0036331c60d413f801e0fbcb5040eb81522704061c0a9001e084c0618157027e0a740db846f04860aa43b1833b20860a42061c21301520a74045809703b6006c12a869701fa030c0d98659078203ac3928170820f02a40838213053a0a0c0ab808a820f09e415c810706150ae60548a9d05390aa6202837a84f30a7405490cb21da0bac7f5426f86364222134cff707de40da11fc5ab0b52019a0ccc0a91016025c00d874f246e15440c8844a8243101c07e40d7841a202c06b4107829a022a06bd2c501ad03f6012842081d700949e68184815302a414e40e7836630d2054c90b08de202c3aa885701ce02a42228025282502a6319863101ce02a423783030202215c00f8013101649cc41f880d1eba0094a3987f903321084a8689e91049039e2378857002659e405483030202202c7ae88330eaa0c8c07392a5107e2034485800f003603ac10b848b004a09540ae8365001e006c0f082611d76251476340e78d2e07c407340eb801e18b4315818d083a3d6c19d80fd1d160f8c78740a9901a08fc007893f0eaa1ccc48588571016004c054967901d604843418269020e09bc13c8e671d963abc2028407120a3a9ca4882a91d8909e617882e684df390c73183ef1c9509a615c84e905e2390c1f18e588243003c0c68c330d160bc415c40eb847e24fc3aa890b10ae02a400996790242007c07541219016279c464844504220482075c211141615a4075423f901a08be49f92a481cf039c11f42038332282c02589d4830b009497840b5816a1f943fc81b303e21a5c012821504221b8414594132a52101414e82d70a32198c1da809704d102d63f281b30d2e0f3c05a41718dba2494287826e827322040b8410f95ee1abc027801d1036042c9ae8b5917b612740c282771a62043c6af410b809e007440d881f1ac64d74023827729fa2afc6af8bdb0272013c40d881f1ac653f45ed86af16b24d7455f801d04ee357c023810b021e34c2085c00f022607dc3ca830505a2087430c88750216595209cc1391a62052e17e811282731abc5ac810f9e7e314a02ec6230c520032023c10f0072011c9b88693254a04e42af862b0ead011e087873300ba4dc4931803904ee011c3e9914f0aa21abc403801b0d26113c97d820328265b9c34188570fba08b405f4047821e00e413b801b0d260b0402386af02950176087803904ee006c34987e502720174160841f008e052ea09844e80bb1f4c01c810f0fca04e49b8801b0d261ccc403914f0ba615443598279017e017209cd37102961f4c399855f229d043e09c8039021e1f940a586eb26e2498c0a9801b0d26157c403837924da022c3f3414ba6e21954160855f28e615ac34d410f845e04e401c801b112a498c13b83d505764bbc3db94fd041e043c19d84a7029603d607a945c85774dc4931813902a6022a087c22f29fa129c19d813924c64dc401c801b0d261bac2af880706f249b40878006845f4dc4931813902a600e440182c125de07e604582bc827304e4931937102ba022a09cc01b010900e600d9371007204e420b832c827300e42cc865526e212b400d8693089e4bec057c5c50e9e02bc00d86930f5e113c40380bf28bd00e600d85990fa61f3c09c93710b8a177432a84ad003a1d3c349892303f22554a7e820f291e0aec005822f254a201c01c831f058e026215dd3710e9e195425685990fa6248c09c85c50bba022c751822f80361a4c3f386d483f31d3c35181f8830b00a455f409d85760a7495a820704860844406815702ba05140a883b50d2a003c405809d050208bc16a8ca70f2e1e441308c3325a248dc13282ff06250276012842110161f941da96690d2a003c0c681850812101c04396fb246e220c4a095a30d9e0c3416a8ca704c217843cb90491ff23dc48b4912f013a00ca186c01b018e078215dc80d04770574044416b82d6003a0c7c80d04220c340c783ab01fe08ec10581c1031a56643ff923710fd07060128695001e006c79781e10842329c13087e51d1e202c968923704ca431c3fc878b09260d3c864418f801e006c044815d02b616f42e1830d07560d2c2b5887f03c22494acc826121ae1e3c19b417b8d7a1b0c393408981120a7205ac5ed0c9e0704284912081130094210840f080a1f94197800f00360ed428c8351082e063c0ab817b0422081c05a8659011207841518c3309d209a69688192831f009421084170a321f94007818f042a082c658816114e60b7c968819303c7193c9754193a8e6132c3fc418f882e163a0bdc00f003605140ab824304220a741da81e106960d4c20b8261080a103c1178c330576062c19087e9124905b6b7d867726fd04ce2588bf8824f0a440634025901a0092072c18b0bc10226072808907de0f8c8c54089a11e0f948454065824e09a2012d2ed08de0eb420f865d001e0a74012808b0676129c1268065050205ec0a696ba80cb019420f801b0266111c012833b001e078414e8261094e3ae475d83ad076a072c0eb821502da249406381e322c20d3c3c5853680cb107c00d8133088e009419d800f03c20a7413084a71d723aec1d6808b049a0ed4328865d0112) (ReplayFast.packedGroup 6 0x15142038009053a0224b3480650b2a04da044c077004a009c01d81010f5a049c09b4009810e07cc0fb85450752101c20489e9001201dc02a8025007602a40b4815f053a1d8c148836d0f4621da043c025004e085a03bc07700aa0094013840101920bd436287a901de0f640d683d12e3101de02a8025004e03c42004055853a022c237880d004a009c05488e11382034c06b4033901a0094013858e805f0a440128027001e20341504025853a009401782430115009605480330426025c01781f10d2e009c007801b101a4b449b58283004a4bfc121807700aa02dc04381830bee02245b78b8d103a2e22044c0270152003c406828303da15540cc83932275021e0078033004a009c97f802f048601dc0f8821301521a5c04b92d126d6015405b880d050607b4405801b170e1d3c91b8c27197e180c225859f00cd01de0828ad880ab00ec01380a9001e203414181ed1e5a3fbc0958393023e09a40cc8fc50aee563a019c0270152084c41e82e30c8900be14e80550066084c013803b0152003c03b810108de0a44254880d0f5e1d3c3d680890c120a04293839702420e6c063824d175200bc1a3407780aa00cc10980270152006c237802525fe09540ae8065010e02244068076810f203404340898112424a032c025001e04fc0328cbf0306023a044d08105d63f52043c0550036009411d825480ef006c013803b0152003c65381e104c201941378fcf20f23d24842849521050196012800f027e32fc40f881903062de202ac0330426009c01d80a9001e0a74406880b07b6025c0db8283055207b43b1820708de4dac19d8291080e0e841b593810afe1d3c6138e4d089613240c540338426009c054800f0066015414e880d10160f6c04b81b705521d8c032874f26da004c103846f25360cec148877907410196372829d040e4b4418e914e80ab203400d802504aa05740a2846f053a081c1098055013a006c054800f01fa07841da880b0dca098403285552ca6279c0f3818503161c7c26681b509fa182a032c0270152003c4a0914f010e1cc42748c3326d50156019874f0f5a568c32c818480674bfc013c211041602d410a880d0162009c080846f0066048415240338162009c08087af0f4a00cc23782910f5a1d3c39f874b0186202c406817d0076031c0128bb70d424c4c3e494132ade1fe41cb86212536161c593819718ba2ea406c857a8067009c080880d016224fc2544027901a02c414e801b08de009c01982a90952129c20683530a321754305808b030a04cc32c818f0bbd00ce40680271ce6009423780c310160a7401980550e5a02241aa80650efa1b0c3f19599083a1082032c29d101611bc40680b1007602a40078695246e5524341887f091e56640b0806500ed022629592370f05015614e83b501520dd400d80b1053a00ec045818503c2052407f865901c900ce013801b08de2034058829d0076048428c80fd011606141da8659069a0a4c0b0860b0382177a013c01b01860a7401d800f228a1fbc3fb80fd076a07841308033004e0c9c1a6841302da058474884ee8067202c14e872d11421be491b877c804f006c0f080c30076389c007829d0036078413083b5063203f41fc9145022e1fbc385802506ee202c40680b102fa00ec22b92d10d06099429f9237063a309c29a9121011221d4862818b0e3e12f4305841d09fa0ef401383f11162221c44c82b7056a0bdc17c8055013602ec42092dd051e1aa437b803322d5030e14e80a9053102d6075829c816311bc07e80b1053a2034108820b0d2e00ec00d87e50366128c202840d016a08dc30f87f701860ed40d240c3901620343a7872127021752058c2112466039c210403b807629cc054821504160a74058880d01860f6c9688a7303ae03f401e87e528e61fe421a8725229d030e40680b1053a11bc01d8211041629cc0eb800f01fa1f9401e87f90f5a099443f92d12b320b7a01ec03d03c502c601d81d7020e0a5c28c8a0b02e621d4a09829d042a030c539803d01521d1440687530e9e182c35080b107b650540c940b182b602241da80fd052602c2083c29d0076082c10a80c314e602a414487d7150e1f543a2880b176e156c350831d1e020f6ca48832726aa02241ba83b481d702a410a89c0818700ec0548211042a0a7404589c08077203414e846f018603ac083814f0076035e054800f051a3a5c0b580d6829f02a44e0829c820f022c14e40eb853a03ac0a6815b0186003c012966908de1004099813704c241a409f8107005e05c440e8183163904fe007801b055a060c0b88dda826f003c16a82a0826712a40058088820f041c012966901d611bc0a684010266030c007813716222e9c0c18594826f041c012966901d611bc0a684010266030c09b8b79039a585c13c874f020202e4254813f210104de054800f03063f3483482eb20d504ce007801b08ae376c5fb8ddf16e63654a0783e710e103ae061810700de003c22b80eb029e0094b348137030204cc5fb8ddf16e611bc6ca8a4f051904ceb348181019e0834012800f003608a415c8bf302662c445fd8183049e3fc45f842b9801e009405482b916f2060c44290688573033c1069669004a11bc13c824f25d204fc15c8b6f16da16849a542b9a81e239c83942799032003c22b8ca7011e3664195893084530094007801b055a)) (q (ReplayFast.packedGroup 6 0x6c22e800700ce01fc6cb40d18fda1f3c10484e50d2a0eec36081e301320a7c3a1821101a20314374879d0eca14a4253833b125e072404040998be6074c0c6809909a2080a108c4e50d2a0844b9181df091108462728211027e122405a85c3257a19fc71f421182e6080a0f1c7cf07761b0410481f70a82078c14f8743187a04ac439840f060a12ac118947c83c717cc0e981090406573c4758099060a078c12a4007841a1d5c8a781d3000a1ccc003420d88ba1644123420b8036025449f80af815e091a104c6dd0fe61c7c103c69b01ad08161d380d683ff0d040ae83ca83fb18d41f6883483f31084492840f0df507ce0fb80b5005e24fa0f6c6bb207d04e6831878b20c10026004813883cf00241b3411d801204720f1c0090509073600482528383002413541bd801248720dbc00915c902660048098836300240d841b58012096205fc009017d02560048094835b002422741a5801208b20ccc00903fd065e00492828083002402040ad801202b202dc00900b5064e004850c831f002431e418b8012186a0c2c00908e901f6004807c810b00240424181801208920bbc0090fcd0236004808c82e300240de416d801207f20b5c00904fd05a600484f28043002401041678012136a0b1c0091199058600495f682bf0024a18415b801215b20aac00912dd053e0048316829b00245534149801222520a1c00924bd04fe0048828826f002499a406180120182099c00912cd04be0048cce825700249804127801231da091c00909ad04860048a0282130024201410780121b2a082c0092b4d0406004890e81fb0024a9640f580125362079c00929d503c600494e681df0024a9240eb80121f42073c00927f50396004865681af002440740cf80123e92061c009239902ee004821a816b002410e40ab8012086204ec009043d021e0048a48807b00242294003801202ac04e88ff25ea033c0018273000e117c3a787450ea61a8444a803d0c16021c0a2815d201a02d425d86590e3e4cb205ac5332cdd00f600480cf02ae01f49a7821f08c619d401e88d8816309d4a4982c8815723fc04e80b101561d3c0238009101e000c0fc82468163002447f80ab0e9e203c04e8097000607e405840ab91fe011c00480ab1006027447f80030163117c057c45d0b22365a055c09d11fe0024401874f008e091c00140a98012136c63a8b7d06c5001e00480070bf60bb4336409b8136013a04ec04f012e026e04d881f0c25026e138804e812f011c47f40898012050a043c009025d020600480810da2429a040c08121020f7c8a3408187d2508a03bc6af00a605042a780d5150a30ec575874f15ea4dc403b8ad90762007203bc0090f5e1d2c4d68c3b0e9e192c9b093050db221e40578272806300c498c40658d5e023a017c0090fb200bc05f880700ca5364139894d03ee0c7491b8c270e6611343a7805901024dc4004800300ee064422f810b09424d0a040c00925ea000c1d3830700ee12ec22f837080ef002405582ef05e63fda032c0090fb200bc13994d9017e0164403894d05a61ccc371914f2a16511c03280770b9202b203bc00904e62c049a1844c80cb00240fe84a1021212da017c6e3005e0194002914e80cb002440387d90ab2083c1624045a27a0f748e3402f808a1f640174045808a1ccc1d3404580121f6402280650fce02b47514065808a201c3ec8edb00121d3c36087770eea3a8ca738209192d01163a7880700861f6437187a30f56011400480650146565a032c0090f561e8c36186c10086475c10485c9192e18c431794e70e1225cc751829306ae0e8a022c0090d8218ac2f987e7046a028ca5e8ea28077002413584328067002407a402780161ddc0bb836e800b17bc3a2800500661ccc47085ef000a1cfc35940058e6617bc019800502aa4bbc0134033800a1d142f787330e7e054c10294f525a200cc00481530d661f9a019c6290e5a01140e98e2c800b1cc439780050d4a0814157400580121d1439885ef0e5a1ccc39f86bb00760ce44918005006614ea02ac0090466479a019c0090e8a1cc401d805503e6082436b80c90e5e030401992ff26da132202ac0090e7e17bc3a287310e5a00ec19c86bb12460014040840301921cbc06080330e66279c10c92d129ce0534292930b101d00160048733040a01540b181510fce001202ac0090e621ccc39781e700aa3b9c96840558012592a01dd2ef00121d1400180090e5e1cc435d873f0e6617bc01d81230e5a019402a800724da137a02ac6bb0e5e1cfc39685ef0e621ccc01d812300aa01960238065019211aa032c12901e611aa02ac00905d2079c10284de8077002434986950bbe04a449194f6806718bc09187b4805f083c013c009151d009600480c901824d4436281f10ea21b4cb6680fb0fba4bbc4d8401b8012000a007c97d00134bb4007801b00aa00249a88033004a0984013800b03c1009e2378077095200ba012c03308de002402a815500ee0094013800f25fe2034099906900ca0404044829102420a02019c46f001202cc012880d0562063402a8009019e01dc154935100661cfc405880d041a0094013803b01fa04dc2058407079612fc71481670d06325c2be858c80670024013805526a220343268077004a003c00d80650b2a0782004c033010e07dc0f98077004a009c007825d0752) (q (ReplayFast.packedGroup 6 0x19640068697007e09045ba812f012a00ec3ea87cf0336026c1dd85d10e3e139c0f18098807f0034000812f03e202ac09b80430d2e196404a81a912f61f543e786e90da61d441dd85d113d61c7c9d6400d97f200345ba819d00023734097803b8cb202543e187d51bb6026c01ac6891059003600086590136082c3e780350776003438f84e7049a001c0ed85e52ded00d600280ae801b1f3c4ef83bb0e3e139c20f854109a2129c19d83d501024bbc244400183920004401893f085e1f0c3e783bb007e00d40a580cd014a0c1403c95cf02fa069c033922103c200ec0e0805506223bd477b87f30fea00343868200807700040e48803006a03340a580a5127e0c14ae7842f0f8600fc0be81a72442568c0fb80311b9a376c90c87db0a5e12ca01ac03f0392000449f87cf0776026c3e181f7085e11cc0f0803502560c14ae7817d007606a4af181a700ce01140188dcd1bb62dd4386842a808b019c40d8c23173e1ab4710403f807e011402ac04900ce206c6ff4049903e20747004045808a207c40e8670808b019c2d1881b1c2100fe018803f00ce0c946e6403f8b4216da01dc001039200d443985e703ee04ac03c803b03c2026c00d825b08d617a41c18044806b00ec0f08001127e1f4c0e485ef0d421f3c1dd81f7085e200c2208419029e4d4423585e9007e00d432e80e91dfa3bfcb108c96807f079c12a849f084100ee0e48001127e07dc18782fd01a100c66e28dc71032370a00cc0190026504c07240018392078402e80010bd2177c0d48031007e012402a87cf0faa0eec3f184eb0e1201ac3bd84a90076031a02ac1a903fe2192024c1c9000217a436e872725e61bf43f9814d0406219201fc69526a200dc05a8105028605740ac8147049a17bc33d81b1074e0f2c3bd83730fee07e2018c1c9000217a49a881a90bbe017418492f900f217bc0248185016a050c0a3867f074e13ac101877b0bce12a401d87f5006205ac198400180ba078404d81c9007e018400092ef05161fcc0a140018392026c0f0805d007e018436e80551c7a2a1c3f9817b01361b740f686a10e4e1bf402a959900363c4c06b81330cf21fdcb9186fb084205cc0d9800104aa040202ac6dd00aa018c0af879d0fe6035c3fb856680c3018418485e106120c3c38a8a8700c601ae0eb895680c7050c05a817900a90186035824900f605ba01fc05d03c20724235812926a20184031847100fa00dc01f809080fb10ecacf86db07962a1c4ab4063a6a206a418483ab095200ec063807d02ae058401b80f928d101869a886dd0e4e4bcc37e85870b0203fc33f814d27a2058405a96f5028a021a000c41f0fca06a40f0809b0036018436e872702f61fdc3f9959f0dfa566478980d700c6099c33c803b086a0eac000859b05460472030d35101260c242f0815700c1024e12484712b3d01ae03582a70566467a035d1e10556460201fc1c926a202d40a187cf24ee0eec0fa867f0cf64bfcad187f50fe600dc04d812900621fa427581c102d6103c0d78583010200fc0a283a509c247642a1856280bb0724049935103b214640aa809f02521a540358421065e104c10a8ee100ba52040b4887501f219fc05a416988260a6ca4c8581029a1fd42da406ba6a209340b0803700d605a20aac5df0d2a0724049935102aa1084131865d049a02ec01b88650cf6072ca8f41558bbe1a540e4809303b214640d4809b00361f94209841f081a085401d8155061205740c481090fea061a0aac5df0d2a01749a884710de208440aa92e5010d084697c959f030a02d433f8202813f0c9c0ec85190352026c04f8211083e1034109803b042b0a4c1dd4213803648548ed91eb02d61e641ef80671b32023c4988bfa84231084253833b006a48543cc91da83b3101c0af409f8352026c00d8309075612a401d915f07ba4b248f5409383c2026c0e4801b04b611ac2f4809306120ee41a581d92466107c19d815f23d60f748af4093813e024c20f815f041314641dd409f864e07843818093006a03a48f1878b23c1024e12d81e10036024c0ec832f0bce4b241c191c723b63e64212809e83b3024c0ec42038bbe051c2c441d98ae20764000808f103e0e120e4c01b025e063622f809a825f0014090c09b015f02bc00d4005927e07dc3e9914f000a1ccc068d5cf0256056c9834031800e1f54ad187f30fda1f3c3e1869500360eec27580d108461194465928d0242019c6e68ddb2432370c1928689014e32e448680b311ee51f4ae7812f03aa11447928ebd0e1a00c2090c695000e1f3c1dd84eb01a207dc3ea95a30fe61fb43e1809b0dce32fc2db81c92b26243447b812f0be6063479282c702b6101c7bc959d060a07840908f62825f07dc34a863b2a161d0c297812f025621cc2a3840f2b3a12ac2c5888d044d03463ea87c30136006c0688cbf0b6e0724ac987191256080c0fe8dc484070c949d7418d997e568c00d81c9031a58742d08dc4839332fc261833f1032371a0c6cf1107be4eea068c7d52b461fcc3f680671b9a48646cb832501a232d431d86770cf63c8479285e90f32210c0ae84b281a337343e187d51bb6370c053890924fa1a2403383252432378cad1809b0036066c3a180d1039620b45ba40d181a217a485883df23e103460d4803717f2093459d8b74800f026c34a820b0fa6001c3ea80d0800f) (ReplayFast.packedGroup 6 0xde013805515d600941cf804900761abc5c1803f044200dc6d184a700bb03dc085405580924d7401d4045804a009c024803b0d5e2e0c01f80371afa11fc028878904ee37ec32181c51b4623fc022893e807f009c024803f007501460128007004a009c459802726ba2bac012805118121abc5c180371afa11fc1ca8359096a368c46788d103ee200c93e88f52c1e488c06c86610cd2181cadb8def24c218a491b4051809253f401d40498f1201240124037804a001c01380371b46014460488030f1209dc02382c111fe0112028c025004e00dc6d1802b000d00de0128007004e009401b839f26ba2baa01bc037004e1abc5c1802501ee352201bc03f004f009c0129263000d009e0138037004a0154128804f073e2ad2013c025004e0144003402780c2009c02e802500aa035413b835a80c30094003802700ba009424380d5100609dc1608bb31bf101760128063006e00941cf806100b709443578052806f009440d8065004a015406a824500ba301c01b8d7704ee24fc0278df90f8647ca01bc02500aa03541228c07090e016c687825100ca1274027803710b9016e012805b004e018a02dc02500b60094013804f000e0094242869901aa065460380df2cc221a449d8277246a37e2032c02500b60094032802700ce301a032c02500d6019401280011036017407b804e80d70094033c0d5000d019640d8da080c70174030c81d0075017606a806480b709140034055800e0092028c02501aa091440d8c06808b1abc3e180271bf637bc3448d49106e2e0a01fd4fd1811009e40d8025808a00040128bb71b8100966998045007600040128ad3007e1a142fa801919fa009c5b68347248624b449d93ed18c90096022800100a2090c012403f8e9e0b62013c0450076371c028841f007e5c5435f8d6d004e125c5694051808a34cc0288d8f0036000422e89ac80a301445f88d3300aa12ac49f8803022606643464055808a00ec000893f083e2edc3e18b6d2c4e3702028c04500320002012c137008a062c0128dbd02ca1a02022c655008a131456940459b8e025c6de8045004e1abc5b694fd17e206740d0805119fa00640228097022e195466a405181c24d4c3b38958808b371c3578b6d29fa2fc40ce85c715a601146c78b3b10d224ec58082771b82190c86f81c2808b011c49f87c3012e36f43578b6d29fa2fc40ce89ad04ee370401a8d32807f2d044a780ef0206137201dc0071b8500de22f808b018500c64d68000804f36fc0138df31bee035440d8df4804f36fc34c8006803326b420b89ad001600c400c808501ea06b200cc03b001626b40188037003a00e400d845f08ba02cc3e18bb70e9e1cfc3e786ef00321edc3a6803f0fea01141c781410cce030417a813d05ba009a022c58b18b631ac633816d262e32e41a096c518c900fe2c592770156054c0a080eb071e107c6368c6b2d022c9201dc9ad003a00e400d845f08ba002c0188037007609841ee8b7d07d2316c0518e811d06425c3a787cf0dde0064333950b0fea1d0c2da80ea8077002c4d68031006e1b8c01c801b003a3abc756907b07be44d43f987f50fda1eec3a1877324ee18ec3d9855f0e7e1bbc40384eb192d00de01c801d003600dc01d822f015100ee00e801b006e0bbc172803b07da08bc899403b80360bbc00e8037045e165a01bc12707d60fb40b382f31f9d00c64d6800b00621c6c0178180806326b4005802f025a06043bb929903ba118200cc00b0159003e0659504801b07942d483fa800f000400d818d1359001601b801a8003000447f800d000a193c32c86210c3e026c000801b08be02bc401893f03ee48dc96287c3097602d40be81a6800b006c00780050242116c40f881d1b7500160078005000d003e00d809b08be003c03f8066801f00ec007801b0136117c01885ad0002200c0fb893f082e078438682610fe63b148b78ec3184d003e2178cbf0076006c04d845f029200043058745127e1f0c1ae81f7088e023c0c194070e3224ac01f80510fe6011400c800e80a313ac25d93ae807f05244018745127e1f0c0fb842f008a589c007873917f60d7c02881b68077006c006803b08be207c027403b801a000467881490036026c105820d03ee0d7430587450e3e139c022800f00321dec01d8349007e00bc0c892310169006638480550526111c210400f85b63a8c00780bb03aa006202ac7091006026c000829306ae0a541a1841703c210840cb808d07220984b3b8eaf03bd0116001812b02b61d1a01fc1f710060d241af802f032e06f405a837f2542157c079403b83ee200c2f9866f0cee074c001834905a60d841af802f017e065c02d826d037a157c20f86171f010036033800500fe001e0578d3a800b063400d40018036001c00680671036000422d80051b710006003800d00ce206c000801b006e36e2000c00d000e0704000893f085e1f0c3e783bb0e3e139c2a0809b008a1a5c0f1400d80760034003881d103e006c2238e13011e035c3e187d5197e026c22f9681035208fc12d403b800e207440f801b100636ec01bc45901350036003881d103e07042238c25011e035c3e187d5197e1ab404d4007825e00340008659012a1f5465f80010cb200342db80950f861f3c1dd871f09ce001cab993af277224ac0be87192b26130429185e50b9a00da006c0011b9a)))) (q (q (ReplayFast.packedGroup 6 0x20a03bc01b0bdd01b600d847080d713c426a40258a260092033c51500490196283802480c31c7c01240598e460092026c5110049012e2738024808b006c1dd4035806a001c0ca4035804e012c047819d008a00d4000804d0ff6200c6cc8ca703d6534c43382771bba00e46e78a091bae49341618024809b012c01a808f009a0004484801b04ee0b0447f8ddd0f86373c8c3804e809b3794047819d003649f445b8b3b26a63664683880310ba21cc0668d77077a11cca1940458096216493e80451aee068c45b803500364ea49d98d071b32379443987df093238e2022c045088e023a022c035009601146cc8ca729a501160ce801b1bca21749a98d06806b012c00d80010d3200d4357808f032a329c0228dbb26e209dc2c5804f18c236cc0df807107321ab442c885f0f821f0c199884d01b2053406b8dad0f1a11c434d84eb2d05011602580010d320654357808f111621a449d8277009e48d434880f6806b0004357801b11560014047880305821f0c47f804b006a21740228487085e4dc4027858b0702013468b8c8701be01c43e040458d5e023c40182c10f86016201ac04b00021abc047801b10060b043e18d77006a21cc0228059803623fc217804f009a388a022c01b0002200c16093072b9e03141de819d115600142f788ff0d260fd445e8287148e00949269677008900d6401801b033212ac01a95ce809b0674356882d090e1a24709404b97f6006c6128447011e000440e8277032a307402588ff127e013c60787c3047a00c2025cc25000209dc60e8bfb103a0654223808f17da329c0278459175e06fc1cc929c807b1e5401e4047804a176400240438bae0092020c01b135900e600d88fe8053172c01240158c72189c08b801b005200540f487f8802b006c36f80392a8202f4a05801526e204fc0d583d3041100e631c801b0faa4bfc02581c725c64dc412a81b3022a097a014c6b900521c7c4b48e3d25fd00a600d89ad0c6e18cc3168627005200bc08b80390772073c02080c701da1082020c1cf1ce600e49858743027e0204210810f189100e60268033976e09dc000402f808600bc08f81251f9500be79a811b1e8500a638a85150172499400040278d5e0002011c693000100762ad936c8037011c000400da6e20002004c5bf0049001e34c800080071924382930e8003001c49f8001135a001c00e8003001200bc00c92ef1d4605dc07881f728de131c0ad84aa800f007400080030012006c4d692a5000e00bc00c92ef02c60032003c001000e008a00ec00700020074011d2990301007600080030012008c4d6802f0032058c440801c80470004001800903e626b2003c0010006002400d861f0c4226b400381f30012063c4d6801900b2007602f84a902e1001e3a7873f001200a400392a525de26b400c800d80be12a401940078c42187c0048803127e07dc1028c970fe200e42e483c8800700044d6800100061d3c5db80070032001406b87cf0dde008c0fb8223001a377c6ed8b871a061b9c05b85a906fa007419a80410d2a134c2758061004e51d434185890f5e0bec0bb40619926376a020c025071a374c38988f2803b00645db8d03170e1cfc3a687cf0dde01042a08dd316e6038c3238060801b008c00180d700021cfc3a687cf0dde1f0c3a78bb7000e007400280651b9a02dca8d8025008215040068dd516ea14c40c1864326c50196011800301ae00043a7800700320074002806519fe0df403382d900820032033c7c3277258f431f86850f861db4b4080df16de01b45f940658e7e1d343e786ef0f862edc00e80b70b52546c01280410a82513cb408b708047000c06b87c300021d3c00e801b08ba2edc0038019000a365c6ca8cf51b36364434280b70b52546c01280411b2614c44a881fa8007022c000801d003611745db8007100636546cb8019004619f4002800303260412001c01d08ba33d41be863f0166000c6c8806103fa036428f939f0049000e00180d32541018e9678f83143d01862d486870ed900a6121802880432c946348ba70ce631c2005c1f70079002600480210226002c03084ab001207dc0ad802180120c5400587dd1d46008412695cf176e504a004c0610016017c18a86a31102006c2548417001205440e8405f80be10ca030c243005204da02fc2cd11b6238a02dc0110d990156294802480a7493401240439f2a405c08c90508063461c1e283688053030406493510d2e1d4422a87a901f604ec2f9827b01110016002893f005200c44bd800503ee51f4021887301cd010e00281f7005202ac9838405000a00a4018947d006b0c140894031800a07dc01480ab28fa010c4018031006a014c1db81a502ea4c1c24e80fd020e000434986af10ea04242a9830080a700140fb8031005200bc0554035828201dc0034031927e0012014c1410052011c003402991fe00144d68031048a016c13b893f15b21f0c0148a8515ea2afc0ce8034800b00a40298ad1000a0502029c05500522b44357805300ee050413b805e80ab00a4a7e8a8480a3194c0124049a61a0092022c53d2a1500ee61d802480731dd459540378faa035a013c257016e26b2012c025000e00e401b80271c0100e601c803a807f092c2a7403b806e009c4d68e00806f009c028804900761abc5c1804502fa00dc47c88e9124218146fd81831a91) (q (ReplayFast.packedGroup 6 0x20c32a801b26e2003c02b802100f21f0c012801d012209143498689009e067401f939d02fa060c05a86190166011c01e8cb92cee0024050405780de01cc022404f801a006c9b8800f0caa2f340c1805d230e0114488806f107606ea010c00d00364dc40078a870caa00cc04182450372015c3448059179a060c02e8009003e008402792f1037e1f0c3b0885a80bb5c5c0064021801a00cc1228059179a4dc400d800f150e015c3fe808301222fd4055802110b24ab435594531f2100860dc81bf004101669b8801b001e2a1c02b86550066020c0ce8b3b10d202f449d8a470012011469b806f0651015e0198083048a2fdc0ce8b3b10d202f449d8dd305860022019d263000100360008095011a003401380870066026404b819d013a02c403880570652026a02bc00d004e021c051803f00d2012400d885910be49f44268b3b026a00740128079008e010c0598063039900fe024806b01be126c3e0400d8002003404a403580ee00fa002c005010600d202ac08f00ea1904261841b016e03141f788f111120ada022c045003f007c02c8061040d011602a80418f92012c3e7804480731a0c015c6770ae600e2006c001001a019c32a938b01490036006847f07f21abc033807f0102026401580790f861ab404f402b844202bc00b805c801b0034013806700fd0036000800d0056019c054402b815e00ac00d800f150e026403e804108b202240df893b11a612d4033847300ae0292044d4fd011501f605780f71e7e0222020d4fd00f9004e00980408043008402040c78272010201cc039288d0316296804081870afc02040c18596010205fc039063d02f62718040817725ac02040b98072032a05bd405008100a6014804081630e7402040af873e0102056c793008102ae3ae8040815300e46c040a580723042051c0391ba1027e01c8d50813b00e4633409b807234d204cc039170d025e01c8bf28127168c02040918b560102047c70d0081022e01c8baa811300e4625408780722dba03fc039171901f601c8bd080f70e24020406b87160102034c03919fd00ae0238041007200ac40d8d12805700e402080690056206c608406980820e7c02480df09061f0403880390082206c63f406790360102024c001008216c42c58048803f1f3c03080448033007c00c406380c6006201ec03d0031002e005801880cb25c400c405f8846057a02dc15b0031013e21180b0805700ac00c404d80fe0062023c07d0031010e0668018806b51f400c402f80f60062014c7890f0500964018018803b07dc00c40178846129a009c5b10cca212c03a870d11da022a008d5cf0031003e019801d00260004027801700b6011c0048011011200a4ab7809d2b9e041402186e5006a009c349802500ca019c02692e1005e108403480ed05c21cb4007401580ee1a82007c0190d4218ec00780ed00d200540588093084e06d2017c105059e0bf4350800f01da01a41e5802e809f016c000802900860024349804d0f6e025c9b040438dca17b43db8090806b016c0008035008600243c1403580b600040048047009a4e2c0428043006a009402787930f1609f404c8387010e414a027c00100b601349c58009008e02140218035004a017c3cc838b073e013c83380e1178d017e02d80010012011c026938b010a00a4033805f00d610bc3db405f80be12a48ef830f011d025e3db820f0142201c464402f816200ba049c1ef1eca08e489740918bda502c048406babaa23a202dc6e50ab601ac26c801300b5023e7d990330232418a045c5010c1a141203cc93f0031018e03d803d093a4c1a00fc01f058e01e2027c39f0716340200cc019000100fe34d82048033006404a403b8106023a00cc001012e0064038803f0075006601d8001003200fe04c8c628033000401d8399012e53f49b8858b009e02645f78093033a006401a8081007200fc6d486430762018c0049574809f013c40d8d30807f206c6da403b80024dc401f80090136364401d84c30102365201dc0970076359c3f28c5b00e2195401f81b9001200b45808035073a022c5f2819d0c9214b4478883b259d022e580931115ee06cc1a280871c5d00fe2c5809718b601c46c9803f008600d4866839d2e3e53f45f2403f9b26026c04b808b007e2c0c5f2409b812e316c03880010e9e00d41ce801b250a005c5f2819d001a00a42dc84771b25026606a8098812733ec04b8bef00be04c201dc093007600fc000403b81362f941fc833b0002026c04980970e9e2c0404a803b1b22364c070817e8137024c04b800101aa00fc580809500762fbc5818dae8127026c0498035011a206c5f7409b812602345f240938002025411083f9094e0cec01a809726e2162c04d839f1036285c50a801b007202046d48db5012600246d7966310b248d40854093833e01cc1d8953f067a328406d80dd0126119a04dd371012e08841fc833b1b3600e40408d911b2a026c6c9800900e62a4c693409b81c21e1c9c8822a811f01440474097804e025a04cc81b0069025e0208b6110362daa04ac08324c5024e3c088ca812319ec05a4041808200d2047c0470d4d00d601a808da9fa0002045c1172525022608b810c805b045c0164087822e0ee2042c117022100169a88004810709440024081976e09da03fc01b10e501f600d885c80f7006c38840798036) (ReplayFast.packedGroup 4 0xba00cc019009900c601b80df00721f02006c03100190016087800480d7042c0024069aa360032033c0f70009018e091800480c3222c0024059aa9a001202ac4c30019013e298800c80971a240064047815e001201fc093001900f622c80048073120c002403780f60012003c067000b00340009263010600143578b7926e2001c6ec800929fa2ff40ce80811bbe1a242618003030634fa003c00d000200143578b7929fa2ff40ce800703d6498c04193710b16195429880c32bf65a6c00780ad1092008602b80c0800f001c002801b0042498c6f14021800e009400680051bc634fc357865529fa02049b8808305822de45fe8ddf001e1f0c0ce86890306015c9ce4005804e0034010800101022dcc9b88033010617ac1228b11000a07ac3fe86890a3a2dc40048b4d164a02c402a4005803a0014017c047009a00bc00cc025003a000403c93710d26195403680770f9e0064b3b86a1083200e2002c001001a00843578b43003600140128079006e53f49b8806d00ee1f0c5b98b11017600d435080df09361c640538009003e012c0148085018e00aea6f87088043000400d803301060914349865526e2003c5438021003a009403c806d00ee1f3c3508057009e2fdc01f8d03008e00f40178063003259dc20c80b5005649b2027c00d0066))) (q (ReplayFast.packedGroup 3 0x4c03088691276291a009c07900221f0c059806880130004002801b26e2003c543803f0066020c0398031008e001c68c8d5f00ce00940218065003100160468027000a001c58e400580021abc110800500b2002401d8053010a00a45a2801f00da01dc02080c7006a1a84015400980364dc40078a8724c6020c3578005000e2d2c5cd80df00aa004c5984005800a011c04a4005800a00bc0f58007003600ec02480510d5e4dc4004800f172a011402780e12d36380a002c02f00361abc00b8005007a498c9b880810106003c01680071736407402a80ce802f1abc01b8221002e017c031806a806f001c5af402f803a) (q (ReplayFast.packedGroup 2 0xcc0418081183e01745ed400380060024000801b0046014c012807701720074028869f001e12b454380451416004418280bf0016016cb3b40098002006c002800300a21a7c007803b008e0184435884d0042000400280030076011c0338053000e3562001c0050002067401980830012012c02a800302fa) (ReplayFast.packedGroup 1 0x4680050036000400380030066020c9b886550102003c60f80570012007c5ed800d0f861fe40368014801300140008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35895 : (runProg 6 (evenMask 217) (s35895,get4 s35895 0) p35895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h84 h90 h92 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R u109 Z3139 109) 126),Z6950,(R u1 Z3 1)⟩,⟨(R u109 Z664 109),Z4496,Z7776,(R u109 Z664 109)⟩,⟨(R Z1383 u28 28),Z5278,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,(R Z5813 u127 127),Z2201,Z2201⟩⟩,⟨⟨Z176,Z3501,Z7194,Z176⟩,⟨Z936,Z4779,Z936,Z936⟩,⟨Z1579,(R Z5398 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6186,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z340,Z3684,(R Z7351 u16 16),Z340⟩,⟨Z1129,Z4890,Z1129,Z1129⟩,⟨Z1860,(R Z5544 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z6474,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z474,Z3983,Z7506,Z474⟩,⟨Z1206,Z5025,Z1206,Z1206⟩,⟨Z2043,(R Z5686 u127 127),Z2043,Z2043⟩,⟨Z2836,Z6801,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R (R Z3290 u60 60) u62 62) 64),Z6984,(R u65 Z30 65)⟩,⟨Z724,(R Z4568 u96 96),Z724,Z724⟩,⟨(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),Z5303,(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96)⟩,⟨(R u107 Z2227 107),(R Z5856 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3545,Z7240,(R u65 Z225 65)⟩,⟨Z990,Z4805,Z990,Z990⟩,⟨Z1612,(R Z5436 u90 90),Z1612,Z1612⟩,⟨(R Z2483 u110 110),(R Z6258 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z360,Z3735,Z7408,Z360⟩,⟨Z1152,(R (R Z4939 u84 84) u90 90),Z1152,Z1152⟩,⟨Z1883,(R (R Z5588 u90 90) u96 96),Z1883,Z1883⟩,⟨(R u124 Z2665 124),Z6630,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4047 u127 127),Z7558,(R u43 Z525 43)⟩,⟨Z1222,(R Z5053 u127 127),Z1222,Z1222⟩,⟨Z2060,Z5721,Z2060,Z2060⟩,⟨(R u118 Z2867 118),Z6837,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R Z7059 u16 16),(R u65 Z65 65)⟩,⟨(R u78 Z804 78),(R Z4648 u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1503,(R Z5335 u84 84),Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6034,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u78 Z275 78),Z3589,(R Z7299 u16 16),(R u78 Z275 78)⟩,⟨Z1063,(R Z4839 u96 96),Z1063,Z1063⟩,⟨Z1731,(R Z5469 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z6328,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z385,Z3793,Z7431,Z385⟩,⟨Z1172,(R Z4965 u127 127),Z1172,Z1172⟩,⟨Z1950,(R Z5617 u90 90),Z1950,Z1950⟩,⟨(R u118 Z2763 118),Z6739,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z589 u28 28),Z4224,Z7609,(R Z589 u28 28)⟩,⟨Z1260,Z5218,Z1260,Z1260⟩,⟨Z2081,(R Z5755 u96 96),Z2081,Z2081⟩,⟨Z2942,Z6875,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7147,(R u65 Z118 65)⟩,⟨Z894,(R Z4741 u96 96),Z894,Z894⟩,⟨(R Z1540 u14 14),(R Z5369 u84 84),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2301 45),Z6094,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z309,Z3635,(R Z7323 u16 16),Z309⟩,⟨Z1095,Z4868,Z1095,Z1095⟩,⟨(R u43 Z1789 43),(R Z5498 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z401,Z3866,Z7463,Z401⟩,⟨Z1190,(R Z5002 u96 96),Z1190,Z1190⟩,⟨(R u118 Z1988 118),(R Z5643 u90 90),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2797,(R Z6777 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u92 Z611 92),Z4352,Z7673,(R u92 Z611 92)⟩,⟨Z1314,Z5253,Z1314,Z1314⟩,⟨Z2097,(R Z5779 u96 96),Z2097,Z2097⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6920 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3191 126),Z6962,(R u1 Z9 1)⟩,⟨(R u78 Z702 78),Z4520,Z7784,(R u78 Z702 78)⟩,⟨(R u92 Z1389 92),(R Z5284 u127 127),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2206 u110 110),Z5823,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z185,Z3515,Z7200,Z185⟩,⟨Z958,(R (R Z4786 u84 84) u90 90),Z958,Z958⟩,⟨Z1583,(R (R Z5407 u84 84) u127 127),Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6200,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z346,Z3707,(R Z7367 u16 16),Z346⟩,⟨(R u118 Z1134 118),(R Z4900 u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1866,(R (R Z5550 u96 96) u127 127),Z1866,Z1866⟩,⟨Z2626,Z6488,Z2626,Z2626⟩⟩,⟨⟨Z483,Z4004,Z7517,Z483⟩,⟨Z1210,Z5031,Z1210,Z1210⟩,⟨Z2048,Z5698,Z2048,Z2048⟩,⟨Z2840,Z6810,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,Z7004,(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R (R Z4587 u96 96) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1471,(R Z5315 u84 84),Z1471,Z1471⟩,⟨(R u107 Z2232 107),Z5972,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3555,Z7259,(R u65 Z232 65)⟩,⟨Z996,(R Z4812 u127 127),Z996,Z996⟩,⟨(R (R Z1622 u96 96) u127 127),(R Z5444 u96 96),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u49 Z2490 49),Z6298,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z369,Z3758,Z7414,Z369⟩,⟨Z1156,(R Z4945 u84 84),Z1156,Z1156⟩,⟨Z1887,(R Z5599 u90 90),Z1887,Z1887⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z547 107),Z4080,Z7570,(R u107 Z547 107)⟩,⟨Z1226,(R Z5199 u84 84),Z1226,Z1226⟩,⟨Z2064,(R Z5731 u127 127),Z2064,Z2064⟩,⟨Z2876,Z6851,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z7077,(R u65 Z69 65)⟩,⟨Z810,(R Z4672 u127 127),Z810,Z810⟩,⟨Z1510,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z6042,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u78 Z284 78),Z3598,(R Z7304 u16 16),(R u78 Z284 78)⟩,⟨Z1068,Z4850,Z1068,Z1068⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6342,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z389,Z3800,Z7437,Z389⟩,⟨Z1178,Z4975,Z1178,Z1178⟩,⟨Z1965,(R (R Z5624 u90 90) u127 127),Z1965,Z1965⟩,⟨(R u118 Z2770 118),Z6749,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z593,Z4235,Z7638,Z593⟩,⟨Z1278,(R Z5234 u127 127),Z1278,Z1278⟩,⟨Z2085,(R Z5761 u96 96),Z2085,Z2085⟩,⟨(R (R Z2968 u60 60) u62 62),Z6892,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R Z7173 u16 16),(R u65 Z128 65)⟩,⟨Z899,Z4745,Z899,Z899⟩,⟨(R (R Z1545 u14 14) u62 62),(R (R Z5375 u84 84) u96 96),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2310 45),Z6118,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z320,Z3652,(R Z7327 u16 16),Z320⟩,⟨Z1100,Z4872,Z1100,Z1100⟩,⟨(R u107 Z1819 107),(R (R Z5511 u90 90) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z405,Z3881,Z7469,Z405⟩,⟨Z1194,Z5008,Z1194,Z1194⟩,⟨Z2017,Z5658,Z2017,Z2017⟩,⟨Z2809,Z6782,Z2809,Z2809⟩⟩,⟨⟨(R u45 Z633 45),Z4408,Z7703,(R u45 Z633 45)⟩,⟨Z1324,Z5260,Z1324,Z1324⟩,⟨Z2101,Z5790,Z2101,Z2101⟩,⟨(R u107 Z3045 107),(R Z6927 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3213 64),Z6969,(R u65 Z19 65)⟩,⟨(R u78 Z709 78),Z4536,Z7798,(R u78 Z709 78)⟩,⟨(R u92 Z1393 92),(R Z5291 u127 127),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2214 43),(R Z5831 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R Z191 u84 84),Z3522,Z7215,(R Z191 u84 84)⟩,⟨Z979,(R Z4792 u84 84),Z979,Z979⟩,⟨Z1587,(R Z5418 u90 90),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z350,Z3715,(R Z7386 u16 16),Z350⟩,⟨(R u118 Z1139 118),(R Z4927 u96 96),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1874,(R Z5558 u127 127),Z1874,Z1874⟩,⟨(R Z2650 u60 60),Z6506,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4011 u96 96),Z7533,(R u78 Z492 78)⟩,⟨Z1214,Z5037,Z1214,Z1214⟩,⟨Z2052,(R Z5709 u96 96),Z2052,Z2052⟩,⟨(R u64 Z2848 64),Z6815,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,Z7010,(R u1 Z41 1)⟩,⟨Z756,Z4600,Z756,Z756⟩,⟨Z1489,(R Z5319 u84 84),Z1489,Z1489⟩,⟨(R u107 Z2236 107),Z5984,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z244,Z3568,Z7272,Z244⟩,⟨Z1005,(R Z4825 u127 127),Z1005,Z1005⟩,⟨(R u64 Z1634 64),Z5459,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2495 49),Z6306,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3762,Z7420,(R Z377 u16 16)⟩,⟨Z1160,(R (R Z4951 u84 84) u127 127),Z1160,Z1160⟩,⟨(R u45 Z1892 45),(R (R Z5607 u90 90) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6719,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4100,Z7576,(R u107 Z556 107)⟩,⟨Z1243,(R (R Z5207 u84 84) u127 127),Z1243,Z1243⟩,⟨Z2068,Z5738,Z2068,Z2068⟩,⟨Z2885,Z6858,Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z88,Z3413,Z7110,Z88⟩,⟨(R u78 Z818 78),Z4696,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1516,(R (R Z5348 u84 84) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2272 107),Z6053,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3615,(R Z7309 u16 16),(R u78 Z290 78)⟩,⟨Z1076,(R Z4858 u127 127),Z1076,Z1076⟩,⟨Z1772,Z5483,Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z393,Z3825,Z7453,Z393⟩,⟨Z1182,(R Z4983 u90 90),Z1182,Z1182⟩,⟨(R u118 Z1972 118),(R (R Z5631 u90 90) u127 127),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R Z6764 u16 16),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4276 u84 84) u96 96),Z7654,(R u92 Z599 92)⟩,⟨Z1296,(R Z5239 u90 90),Z1296,Z1296⟩,⟨Z2089,(R (R Z5767 u96 96) u127 127),Z2089,Z2089⟩,⟨(R u126 Z2978 126),Z6904,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z158,Z3488,(R Z7180 u16 16),Z158⟩,⟨Z906,(R Z4768 u84 84),Z906,Z906⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (R (R Z5381 u84 84) u96 96) u127 127),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z329,Z3660,(R Z7334 u16 16),Z329⟩,⟨Z1107,Z4878,Z1107,Z1107⟩,⟨Z1837,(R Z5522 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6458,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7477,(R u1 Z414 1)⟩,⟨Z1198,(R Z5014 u96 96),Z1198,Z1198⟩,⟨Z2022,(R Z5665 u96 96),Z2022,Z2022⟩,⟨Z2816,Z6788,Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4432 u90 90) u96 96),Z7712,(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1328 u28 28),(R Z5268 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5796,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3092 124),Z6935,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3272 64),Z6975,(R u65 Z24 65)⟩,⟨(R (R u78 Z720 78) u110 110),(R Z4552 u127 127),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1398,(R Z5297 u127 127),Z1398,Z1398⟩,⟨(R u43 Z2223 43),(R Z5842 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,Z7229,(R u1 Z195 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z4798 u84 84) u127 127),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1591,Z5426,Z1591,Z1591⟩,⟨Z2435,(R Z6246 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z354,Z3721,Z7402,Z354⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨Z1879,(R Z5576 u127 127),Z1879,Z1879⟩,⟨(R Z2654 u60 60),Z6578,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z509 u90 90),Z4029,Z7539,(R Z509 u90 90)⟩,⟨Z1218,Z5043,Z1218,Z1218⟩,⟨Z2056,(R Z5713 u96 96),Z2056,Z2056⟩,⟨(R u64 Z2858 64),Z6823,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R Z7053 u16 16),(R u1 Z45 1)⟩,⟨Z773,Z4624,Z773,Z773⟩,⟨Z1497,(R Z5323 u84 84),Z1497,Z1497⟩,⟨(R u107 Z2240 107),Z6005,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3574,(R Z7294 u16 16),(R Z268 u14 14)⟩,⟨Z1042,(R Z4831 u90 90),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5465 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6318,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z381,Z3767,Z7426,Z381⟩,⟨Z1165,Z4959,Z1165,Z1165⟩,⟨(R u109 Z1931 109),(R (R Z5611 u90 90) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6725,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,(R Z4204 u90 90),Z7600,Z565⟩,⟨(R (R Z1252 u84 84) u96 96),Z5213,(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2077,(R Z5746 u127 127),Z2077,Z2077⟩,⟨(R u49 Z2902 49),Z6866,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,Z7138,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4735 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1520,(R (R Z5362 u84 84) u127 127),Z1520,Z1520⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6060,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z300,Z3619,(R Z7317 u16 16),Z300⟩,⟨(R Z1090 u81 81),(R Z4862 u96 96),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1780,Z5490,Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z6404,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z397,Z3847,Z7458,Z397⟩,⟨Z1186,(R (R Z4990 u90 90) u127 127),Z1186,Z1186⟩,⟨(R u118 Z1979 118),(R (R Z5637 u90 90) u127 127),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u118 Z2783 118),(R Z6770 u16 16),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4300 u84 84),Z7660,(R u92 Z607 92)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5243 u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2093,(R (R Z5773 u96 96) u127 127),Z2093,Z2093⟩,⟨(R u126 Z2989 126),Z6915,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z164,Z3495,Z7189,Z164⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R Z4774 u96 96),(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨Z1575,(R Z5385 u84 84),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R Z6170 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z333,Z3679,(R Z7341 u16 16),Z333⟩,⟨(R Z1121 u54 54),Z4884,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1853,Z5538,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6466,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3954,Z7492,(R u65 Z449 65)⟩,⟨Z1202,(R (R Z5020 u96 96) u127 127),Z1202,Z1202⟩,⟨Z2029,(R (R Z5671 u96 96) u127 127),Z2029,Z2029⟩,⟨Z2823,Z6794,Z2823,Z2823⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4468 u90 90) u127 127),Z7770,(R u109 Z657 109)⟩,⟨Z1360,(R Z5272 u96 96),Z1360,Z1360⟩,⟨Z2176,Z5803,Z2176,Z2176⟩,⟨(R (R u124 Z3099 124) u128 128),Z6941,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 (R u109 Z3141 109) 126),Z6954,(R u1 Z5 1)⟩,⟨(R u78 Z698 78),Z4500,Z7777,(R u78 Z698 78)⟩,⟨(R Z1385 u28 28),Z5279,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2202 u110 110),Z5817,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z178,Z3503,Z7195,Z178⟩,⟨Z941,Z4780,Z941,Z941⟩,⟨Z1580,(R (R Z5402 u84 84) u127 127),Z1580,Z1580⟩,⟨(R (R u109 Z2328 109) u110 110),Z6188,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z341,Z3686,(R Z7362 u16 16),Z341⟩,⟨(R u118 Z1130 118),(R Z4893 u127 127),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1862,(R Z5545 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6476,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z3984,Z7507,Z475⟩,⟨Z1207,(R Z5028 u127 127),Z1207,Z1207⟩,⟨Z2044,(R Z5692 u127 127),Z2044,Z2044⟩,⟨(R Z2837 u127 127),Z6803,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,Z7001,(R u65 Z32 65)⟩,⟨Z735,(R Z4572 u96 96),Z735,Z735⟩,⟨Z1466,(R Z5306 u127 127),Z1466,Z1466⟩,⟨(R u107 Z2228 107),(R Z5859 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3546,Z7242,(R u65 Z226 65)⟩,⟨Z992,Z4806,Z992,Z992⟩,⟨Z1615,(R Z5438 u90 90),Z1615,Z1615⟩,⟨(R (R Z2484 u110 110) u128 128),(R Z6260 u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z363,Z3739,Z7409,Z363⟩,⟨Z1153,(R Z4941 u84 84),Z1153,Z1153⟩,⟨Z1884,(R Z5593 u90 90),Z1884,Z1884⟩,⟨(R u124 Z2668 124),Z6632,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4048 u127 127),Z7559,(R u43 Z531 43)⟩,⟨Z1223,(R Z5193 u84 84),Z1223,Z1223⟩,⟨Z2061,(R Z5724 u127 127),Z2061,Z2061⟩,⟨(R u118 Z2869 118),Z6848,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R Z7062 u16 16),(R u65 Z66 65)⟩,⟨(R u78 Z805 78),Z4652,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1506,(R Z5336 u84 84),Z1506,Z1506⟩,⟨(R u43 Z2246 43),Z6036,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z276,Z3591,(R Z7300 u16 16),Z276⟩,⟨Z1064,Z4844,Z1064,Z1064⟩,⟨Z1742,(R (R Z5472 u96 96) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z6330,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z3794,Z7432,Z386⟩,⟨Z1175,(R Z4969 u96 96),Z1175,Z1175⟩,⟨Z1956,(R Z5618 u90 90),Z1956,Z1956⟩,⟨(R u118 Z2764 118),Z6740,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4228,Z7620,(R (R Z590 u16 16) u28 28)⟩,⟨Z1266,(R Z5221 u127 127),Z1266,Z1266⟩,⟨Z2082,(R Z5756 u96 96),Z2082,Z2082⟩,⟨Z2946,(R Z6885 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,Z7149,(R u65 Z125 65)⟩,⟨Z895,Z4742,Z895,Z895⟩,⟨(R Z1541 u62 62),(R (R Z5372 u84 84) u127 127),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2306 45),Z6096,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z310,Z3637,(R Z7324 u16 16),Z310⟩,⟨Z1096,Z4869,Z1096,Z1096⟩,⟨(R u43 Z1802 43),Z5499,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6422,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z402,Z3868,Z7465,Z402⟩,⟨Z1191,Z5003,Z1191,Z1191⟩,⟨(R Z1991 u110 110),(R (R Z5646 u90 90) u127 127),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2801,Z6779,Z2801,Z2801⟩⟩,⟨⟨Z613,(R Z4368 u127 127),Z7675,Z613⟩,⟨Z1315,(R Z5257 u127 127),Z1315,Z1315⟩,⟨Z2098,(R (R Z5782 u96 96) u127 127),Z2098,Z2098⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6921 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R u118 Z3193 118) 126),Z6963,(R u1 Z12 1)⟩,⟨(R u78 Z703 78),Z4524,Z7785,(R u78 Z703 78)⟩,⟨(R u92 Z1390 92),Z5286,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2210 43),Z5824,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R Z188 u84 84),Z3517,Z7204,(R Z188 u84 84)⟩,⟨Z959,(R Z4788 u84 84),Z959,Z959⟩,⟨Z1584,(R Z5408 u84 84),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6202,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z347,Z3708,(R Z7368 u16 16),Z347⟩,⟨Z1135,(R Z4921 u84 84),Z1135,Z1135⟩,⟨Z1869,Z5552,Z1869,Z1869⟩,⟨Z2628,Z6498,Z2628,Z2628⟩⟩,⟨⟨(R Z484 u14 14),Z4007,Z7520,(R Z484 u14 14)⟩,⟨Z1211,Z5032,Z1211,Z1211⟩,⟨Z2049,(R Z5701 u127 127),Z2049,Z2049⟩,⟨(R u64 Z2845 64),Z6811,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,Z7006,(R u1 Z37 1)⟩,⟨(R Z749 u16 16),(R (R Z4588 u96 96) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1477,(R Z5316 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2233 107),Z5976,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3557,Z7263,(R u65 Z233 65)⟩,⟨Z999,(R Z4816 u96 96),Z999,Z999⟩,⟨(R (R Z1623 u96 96) u127 127),Z5449,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u49 Z2491 49),Z6300,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z372,Z3759,Z7415,Z372⟩,⟨Z1157,(R Z4946 u84 84),Z1157,Z1157⟩,⟨Z1888,(R Z5601 u90 90),Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z6715 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4084 u96 96),Z7572,(R u107 Z548 107)⟩,⟨Z1230,(R Z5200 u84 84),Z1230,Z1230⟩,⟨Z2065,Z5733,Z2065,Z2065⟩,⟨(R u118 Z2878 118),Z6853,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3394,Z7086,(R u65 Z70 65)⟩,⟨Z812,Z4676,Z812,Z812⟩,⟨Z1513,(R (R Z5344 u84 84) u90 90),Z1513,Z1513⟩,⟨(R u107 Z2269 107),Z6044,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z285,Z3601,(R Z7305 u16 16),Z285⟩,⟨Z1070,Z4851,Z1070,Z1070⟩,⟨Z1768,Z5477,Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z6344,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z390,Z3818,Z7438,Z390⟩,⟨Z1179,(R Z4978 u127 127),Z1179,Z1179⟩,⟨(R Z1966 u54 54),(R Z5625 u90 90),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u126 (R u118 Z2771 118) 126),Z6753,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R u92 Z594 92),Z4236,Z7641,(R u92 Z594 92)⟩,⟨Z1279,(R Z5236 u90 90),Z1279,Z1279⟩,⟨Z2086,(R Z5762 u96 96),Z2086,Z2086⟩,⟨(R Z2971 u62 62),Z6893,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z7175 u16 16),(R u65 Z130 65)⟩,⟨Z900,Z4746,Z900,Z900⟩,⟨(R u78 Z1553 78),(R (R Z5376 u84 84) u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),Z6124,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z321,Z3653,(R Z7329 u16 16),Z321⟩,⟨Z1101,(R Z4875 u127 127),Z1101,Z1101⟩,⟨(R u107 Z1827 107),(R Z5516 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6438,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z3882,Z7471,Z406⟩,⟨Z1195,(R Z5011 u127 127),Z1195,Z1195⟩,⟨Z2018,(R Z5662 u127 127),Z2018,Z2018⟩,⟨Z2810,Z6784,Z2810,Z2810⟩⟩,⟨⟨(R u45 Z634 45),(R Z4420 u127 127),Z7706,(R u45 Z634 45)⟩,⟨Z1325,Z5263,Z1325,Z1325⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5791,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3080 124),(R Z6930 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3216 64),Z6971,(R u65 Z20 65)⟩,⟨(R u78 Z711 78),Z4540,Z7801,(R u78 Z711 78)⟩,⟨(R u92 Z1394 92),Z5292,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2216 43),(R Z5834 u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R Z192 u84 84),Z3524,Z7219,(R Z192 u84 84)⟩,⟨Z980,(R Z4793 u84 84),Z980,Z980⟩,⟨Z1588,Z5420,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z351,Z3716,Z7398,Z351⟩,⟨(R u118 Z1140 118),Z4928,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1875,(R Z5565 u127 127),Z1875,Z1875⟩,⟨Z2651,Z6528,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z496 78),(R Z4012 u96 96),Z7534,(R u78 Z496 78)⟩,⟨Z1215,Z5038,Z1215,Z1215⟩,⟨Z2053,(R Z5710 u96 96),Z2053,Z2053⟩,⟨(R u64 Z2849 64),Z6820,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7013,(R u1 Z42 1)⟩,⟨Z758,Z4604,Z758,Z758⟩,⟨Z1490,(R Z5320 u84 84),Z1490,Z1490⟩,⟨(R u107 Z2237 107),Z5994,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z247,Z3569,Z7276,Z247⟩,⟨Z1008,(R (R Z4828 u90 90) u96 96),Z1008,Z1008⟩,⟨(R u64 Z1640 64),Z5460,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2496 49),Z6308,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3763,Z7421,(R Z378 u16 16)⟩,⟨Z1161,Z4952,Z1161,Z1161⟩,⟨(R u109 Z1918 109),(R (R Z5608 u90 90) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6722,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u107 Z557 107),Z4104,Z7597,(R u107 Z557 107)⟩,⟨(R (R Z1248 u84 84) u96 96),Z5208,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2069,Z5739,Z2069,Z2069⟩,⟨(R Z2891 u128 128),Z6860,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,Z7113,(R u1 Z89 1)⟩,⟨Z821,(R Z4708 u127 127),Z821,Z821⟩,⟨Z1517,(R (R (R Z5351 u84 84) u90 90) u127 127),Z1517,Z1517⟩,⟨(R u107 Z2273 107),Z6054,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u78 Z291 78),Z3616,(R Z7311 u16 16),(R u78 Z291 78)⟩,⟨Z1082,(R Z4859 u96 96),Z1082,Z1082⟩,⟨Z1774,(R Z5487 u127 127),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6372,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z394,Z3829,Z7454,Z394⟩,⟨Z1183,(R Z4984 u90 90),Z1183,Z1183⟩,⟨Z1973,(R Z5632 u90 90),Z1973,Z1973⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6766 u16 16),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z602,(R Z4280 u84 84),Z7655,Z602⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5240 u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2090,(R Z5768 u96 96),Z2090,Z2090⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6905,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨Z159,Z3489,(R Z7181 u16 16),Z159⟩,⟨Z907,Z4769,Z907,Z907⟩,⟨Z1572,(R Z5382 u84 84),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z330,Z3671,(R Z7336 u16 16),Z330⟩,⟨Z1109,Z4879,Z1109,Z1109⟩,⟨Z1844,(R Z5531 u127 127),Z1844,Z1844⟩,⟨(R u49 Z2579 49),Z6460,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z7480,(R u65 Z434 65)⟩,⟨Z1199,(R Z5015 u96 96),Z1199,Z1199⟩,⟨Z2023,(R Z5666 u96 96),Z2023,Z2023⟩,⟨Z2817,Z6790,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4448 u90 90),Z7713,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1329 u28 28),(R Z5269 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5797,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6937,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3273 64),Z6976,(R u65 Z25 65)⟩,⟨(R (R u78 Z721 78) u110 110),(R Z4556 u96 96),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1400,Z5298,Z1400,Z1400⟩,⟨(R u43 Z2224 43),Z5843,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3536,Z7230,(R u1 Z200 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z4799,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1592,Z5427,Z1592,Z1592⟩,⟨(R Z2457 u16 16),(R Z6248 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z356,Z3722,Z7403,Z356⟩,⟨Z1149,Z4933,Z1149,Z1149⟩,⟨Z1880,Z5577,Z1880,Z1880⟩,⟨(R u124 Z2659 124),Z6580,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z512,Z4031,Z7541,Z512⟩,⟨Z1219,(R Z5046 u127 127),Z1219,Z1219⟩,⟨Z2057,(R (R Z5716 u96 96) u127 127),Z2057,Z2057⟩,⟨Z2859,Z6824,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7054 u16 16),(R u65 Z62 65)⟩,⟨Z774,Z4628,Z774,Z774⟩,⟨Z1498,(R (R Z5326 u84 84) u127 127),Z1498,Z1498⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3575,(R Z7295 u16 16),(R Z269 u14 14)⟩,⟨Z1044,(R Z4833 u90 90),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5466 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6320,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,Z3769,Z7427,Z382⟩,⟨Z1166,Z4960,Z1166,Z1166⟩,⟨(R u109 Z1936 109),(R (R Z5612 u90 90) u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),Z6726,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4212,Z7602,(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1253 u84 84) u96 96),Z5214,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2078,(R Z5749 u127 127),Z2078,Z2078⟩,⟨(R u113 Z2928 113),Z6869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,Z7139,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4736,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,(R (R Z5363 u84 84) u96 96),Z1521,Z1521⟩,⟨(R u107 Z2277 107),Z6066,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z302,Z3620,(R Z7318 u16 16),Z302⟩,⟨(R Z1091 u81 81),(R Z4863 u96 96),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1781,(R Z5493 u127 127),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6406,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z398,Z3848,Z7459,Z398⟩,⟨Z1187,(R Z4992 u96 96),Z1187,Z1187⟩,⟨(R u118 Z1981 118),(R Z5638 u90 90),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2787,(R Z6772 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4312 u84 84) u127 127),Z7661,(R u92 Z608 92)⟩,⟨(R Z1306 u81 81),(R (R Z5246 u90 90) u127 127),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2094,(R Z5774 u96 96),Z2094,Z2094⟩,⟨Z2999,(R Z6917 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z165,Z3496,Z7190,Z165⟩,⟨(R (R Z932 u81 81) u84 84),Z4775,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1576,(R (R Z5389 u84 84) u127 127),Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z334,Z3680,(R Z7344 u16 16),Z334⟩,⟨Z1124,Z4885,Z1124,Z1124⟩,⟨Z1856,(R Z5541 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6468,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3958,Z7496,Z455⟩,⟨Z1203,Z5022,Z1203,Z1203⟩,⟨Z2032,Z5675,Z2032,Z2032⟩,⟨Z2832,Z6797,Z2832,Z2832⟩⟩,⟨⟨(R u109 Z659 109),(R Z4476 u96 96),Z7771,(R u109 Z659 109)⟩,⟨Z1371,(R Z5273 u96 96),Z1371,Z1371⟩,⟨Z2177,(R Z5806 u127 127),Z2177,Z2177⟩,⟨Z3105,Z6943,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3151 109),Z6959,(R u1 Z7 1)⟩,⟨(R u78 Z699 78),(R Z4512 u127 127),Z7779,(R u78 Z699 78)⟩,⟨(R u92 Z1387 92),Z5280,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2203 u110 110),Z5818,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z180,Z3506,Z7196,Z180⟩,⟨Z944,(R Z4783 u127 127),Z944,Z944⟩,⟨Z1581,(R Z5403 u84 84),Z1581,Z1581⟩,⟨(R u45 Z2330 45),Z6190,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z343,Z3688,(R Z7364 u16 16),Z343⟩,⟨(R u118 Z1131 118),Z4894,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1863,(R Z5546 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6482,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z479,(R Z3999 u90 90),Z7513,Z479⟩,⟨Z1208,Z5029,Z1208,Z1208⟩,⟨Z2046,Z5693,Z2046,Z2046⟩,⟨(R Z2838 u127 127),Z6806,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3318,Z7002,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z746 u16 16),(R Z4576 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1467,(R Z5309 u127 127),Z1467,Z1467⟩,⟨(R u107 Z2229 107),(R Z5865 u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,Z7246,(R u65 Z227 65)⟩,⟨Z993,Z4808,Z993,Z993⟩,⟨(R (R Z1620 u96 96) u127 127),(R Z5439 u90 90),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z6288 u16 16),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z365,Z3741,Z7411,Z365⟩,⟨Z1154,(R (R Z4942 u84 84) u96 96),Z1154,Z1154⟩,⟨Z1885,(R (R Z5597 u90 90) u127 127),Z1885,Z1885⟩,⟨(R u124 Z2671 124),Z6634,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4056,Z7567,(R u107 Z542 107)⟩,⟨Z1224,(R Z5197 u84 84),Z1224,Z1224⟩,⟨Z2062,Z5727,Z2062,Z2062⟩,⟨(R u118 Z2870 118),Z6849,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R Z7065 u16 16),(R u65 Z67 65)⟩,⟨(R u78 Z807 78),Z4656,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1507,(R (R Z5339 u84 84) u127 127),Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z6038 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u78 Z281 78),Z3593,(R Z7301 u16 16),(R u78 Z281 78)⟩,⟨Z1065,(R Z4848 u127 127),Z1065,Z1065⟩,⟨Z1754,Z5474,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6332,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z387,Z3795,Z7435,Z387⟩,⟨Z1176,Z4972,Z1176,Z1176⟩,⟨Z1961,(R Z5620 u90 90),Z1961,Z1961⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6742,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4232,Z7635,(R (R Z591 u16 16) u28 28)⟩,⟨Z1275,Z5224,Z1275,Z1275⟩,⟨Z2083,(R Z5757 u96 96),Z2083,Z2083⟩,⟨Z2956,Z6886,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7152,(R u65 Z126 65)⟩,⟨Z896,Z4743,Z896,Z896⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z5373 u84 84) u96 96),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2308 45),(R Z6108 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z315,Z3639,(R Z7325 u16 16),Z315⟩,⟨Z1097,Z4870,Z1097,Z1097⟩,⟨(R u107 Z1815 107),(R Z5502 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6426,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z403,Z3875,Z7466,Z403⟩,⟨Z1192,Z5004,Z1192,Z1192⟩,⟨Z1996,(R (R Z5649 u90 90) u127 127),Z1996,Z1996⟩,⟨Z2804,Z6780,Z2804,Z2804⟩⟩,⟨⟨Z618,(R Z4384 u96 96),Z7697,Z618⟩,⟨Z1316,(R Z5258 u96 96),Z1316,Z1316⟩,⟨Z2099,(R (R Z5785 u96 96) u127 127),Z2099,Z2099⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6923 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R u118 Z3202 118) 126),Z6965,(R u1 Z16 1)⟩,⟨(R u78 Z705 78),Z4528,Z7788,(R u78 Z705 78)⟩,⟨(R u92 Z1391 92),Z5287,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2212 43),(R Z5827 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z189,Z3519,Z7210,Z189⟩,⟨Z960,(R (R Z4789 u84 84) u96 96),Z960,Z960⟩,⟨Z1585,(R (R Z5411 u84 84) u127 127),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6212,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z348,Z3712,(R Z7370 u16 16),Z348⟩,⟨(R u118 Z1136 118),Z4922,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1870,Z5554,Z1870,Z1870⟩,⟨Z2647,Z6500,Z2647,Z2647⟩⟩,⟨⟨(R Z485 u14 14),Z4008,Z7531,(R Z485 u14 14)⟩,⟨Z1212,(R Z5035 u127 127),Z1212,Z1212⟩,⟨Z2050,(R Z5704 u127 127),Z2050,Z2050⟩,⟨Z2846,Z6812,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,Z7007,(R u1 Z38 1)⟩,⟨Z750,Z4592,Z750,Z750⟩,⟨Z1487,(R (R Z5317 u84 84) u96 96),Z1487,Z1487⟩,⟨(R u107 Z2234 107),Z5978,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3559,Z7266,(R u65 Z237 65)⟩,⟨Z1001,Z4821,Z1001,Z1001⟩,⟨Z1627,(R Z5453 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2492 49),Z6302,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3760,Z7417,(R Z374 u16 16)⟩,⟨Z1158,(R Z4947 u84 84),Z1158,Z1158⟩,⟨Z1889,(R Z5603 u90 90),Z1889,Z1889⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6716,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u107 Z551 107),Z4092,Z7573,(R u107 Z551 107)⟩,⟨Z1231,(R Z5203 u84 84),Z1231,Z1231⟩,⟨Z2066,Z5734,Z2066,Z2066⟩,⟨(R u118 Z2879 118),Z6856,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z7098,(R u65 Z71 65)⟩,⟨(R u78 Z814 78),Z4680,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1514,(R (R Z5345 u84 84) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2270 107),Z6050,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3613,(R Z7307 u16 16),(R u78 Z287 78)⟩,⟨Z1071,Z4854,Z1071,Z1071⟩,⟨Z1770,(R Z5480 u127 127),Z1770,Z1770⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6350,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z391,Z3821,Z7439,Z391⟩,⟨Z1180,(R (R Z4981 u90 90) u96 96),Z1180,Z1180⟩,⟨(R Z1967 u54 54),(R Z5627 u90 90),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 Z2772 118),Z6758,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z596,Z4240,Z7652,Z596⟩,⟨Z1292,(R (R Z5237 u90 90) u96 96),Z1292,Z1292⟩,⟨Z2087,(R Z5763 u96 96),Z2087,Z2087⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6901 u16 16),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z139,Z3465,(R Z7176 u16 16),Z139⟩,⟨Z904,Z4747,Z904,Z904⟩,⟨(R u126 Z1554 126),(R (R Z5377 u84 84) u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 Z2312 45),Z6134,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z326,Z3654,(R Z7330 u16 16),Z326⟩,⟨Z1103,Z4876,Z1103,Z1103⟩,⟨(R u107 Z1828 107),(R Z5517 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6442,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,Z7472,(R u1 Z408 1)⟩,⟨Z1196,(R Z5012 u96 96),Z1196,Z1196⟩,⟨Z2020,(R Z5663 u96 96),Z2020,Z2020⟩,⟨Z2811,Z6785,Z2811,Z2811⟩⟩,⟨⟨(R u45 Z637 45),(R Z4424 u90 90),Z7709,(R u45 Z637 45)⟩,⟨Z1326,Z5264,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5792,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6933,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3220 64),Z6973,(R u65 Z21 65)⟩,⟨(R u78 Z714 78),(R Z4549 u127 127),Z7803,(R u78 Z714 78)⟩,⟨(R u92 Z1395 92),Z5293,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2218 43),Z5838,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3525,Z7225,(R Z193 u84 84)⟩,⟨Z981,(R Z4794 u84 84),Z981,Z981⟩,⟨Z1589,Z5422,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z352,Z3718,Z7399,Z352⟩,⟨(R u118 Z1141 118),Z4929,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1876,(R Z5571 u127 127),Z1876,Z1876⟩,⟨(R Z2652 u60 60),Z6570,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u78 Z498 78),Z4020,Z7536,(R u78 Z498 78)⟩,⟨Z1216,(R Z5041 u127 127),Z1216,Z1216⟩,⟨Z2054,(R Z5711 u96 96),Z2054,Z2054⟩,⟨Z2850,Z6821,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z7014,(R u1 Z43 1)⟩,⟨Z767,Z4608,Z767,Z767⟩,⟨Z1493,(R Z5321 u84 84),Z1493,Z1493⟩,⟨(R u107 Z2238 107),Z5996,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z259,Z3570,Z7281,Z259⟩,⟨(R Z1011 u28 28),(R Z4829 u90 90),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5463 u127 127),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2499 49),Z6314,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3764,Z7423,(R Z379 u16 16)⟩,⟨Z1163,(R Z4956 u96 96),Z1163,Z1163⟩,⟨(R u109 Z1925 109),(R (R Z5609 u90 90) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z6723,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4108,Z7598,(R u107 Z558 107)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5209 u90 90),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2070,(R Z5742 u127 127),Z2070,Z2070⟩,⟨Z2893,Z6861,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z7115,(R u1 Z91 1)⟩,⟨(R Z828 u96 96),(R Z4720 u127 127),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1518,(R (R Z5353 u84 84) u96 96),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6056,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u78 Z293 78),Z3617,(R Z7312 u16 16),(R u78 Z293 78)⟩,⟨Z1083,(R Z4860 u96 96),Z1083,Z1083⟩,⟨Z1778,Z5488,Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z395,Z3830,Z7455,Z395⟩,⟨Z1184,(R Z4986 u90 90),Z1184,Z1184⟩,⟨(R u118 Z1975 118),(R Z5633 u90 90),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u118 Z2778 118) 126),(R Z6767 u16 16),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4288 u84 84),Z7657,(R u92 Z603 92)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5241 u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2091,(R Z5769 u96 96),Z2091,Z2091⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6909,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨Z160,Z3491,(R Z7186 u16 16),Z160⟩,⟨Z908,(R Z4771 u90 90),Z908,Z908⟩,⟨Z1573,(R Z5383 u84 84),Z1573,Z1573⟩,⟨(R u109 Z2321 109),Z6158,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z331,Z3672,(R Z7338 u16 16),Z331⟩,⟨Z1112,(R Z4882 u127 127),Z1112,Z1112⟩,⟨Z1849,(R Z5532 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2587 49),Z6462,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3887,Z7481,(R u65 Z440 65)⟩,⟨Z1200,(R Z5016 u96 96),Z1200,Z1200⟩,⟨Z2025,(R Z5667 u96 96),Z2025,Z2025⟩,⟨Z2819,Z6791,Z2819,Z2819⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4452 u90 90),Z7721,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1330 u28 28),(R Z5270 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2155,Z5798,Z2155,Z2155⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6938,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3274 64),Z6977,(R u65 Z27 65)⟩,⟨(R (R u78 Z722 78) u110 110),(R Z4560 u96 96),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R Z5849 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3538,Z7236,(R u1 Z206 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z4803 u96 96),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1609,(R Z5430 u127 127),Z1609,Z1609⟩,⟨Z2479,(R Z6250 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z357,Z3724,Z7405,Z357⟩,⟨Z1150,(R Z4936 u127 127),Z1150,Z1150⟩,⟨Z1881,(R Z5580 u127 127),Z1881,Z1881⟩,⟨Z2660,Z6592,Z2660,Z2660⟩⟩,⟨⟨(R u43 Z519 43),Z4032,Z7546,(R u43 Z519 43)⟩,⟨Z1220,Z5047,Z1220,Z1220⟩,⟨Z2058,Z5718,Z2058,Z2058⟩,⟨(R u64 Z2860 64),Z6826,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R Z7055 u16 16),(R u65 Z63 65)⟩,⟨Z775,Z4632,Z775,Z775⟩,⟨Z1500,(R (R Z5327 u84 84) u90 90),Z1500,Z1500⟩,⟨Z2242,Z6007,Z2242,Z2242⟩⟩,⟨⟨Z270,Z3578,(R Z7296 u16 16),Z270⟩,⟨Z1050,(R Z4834 u90 90),Z1050,Z1050⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5467 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6322,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z383,Z3773,Z7428,Z383⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨Z1939,(R (R Z5613 u90 90) u96 96),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z6728,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4216 u96 96),Z7603,(R Z587 u16 16)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨Z2079,(R Z5753 u96 96),Z2079,Z2079⟩,⟨(R u113 Z2934 113),Z6871,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,Z7140,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4738 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1524,(R Z5364 u84 84),Z1524,Z1524⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6068,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z305,Z3632,(R Z7320 u16 16),Z305⟩,⟨(R Z1093 u81 81),(R Z4864 u96 96),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6414,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z399,Z3854,Z7461,Z399⟩,⟨Z1188,Z4997,Z1188,Z1188⟩,⟨Z1982,(R Z5639 u90 90),Z1982,Z1982⟩,⟨Z2795,(R Z6773 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z609,Z4328,Z7662,Z609⟩,⟨Z1312,Z5247,Z1312,Z1312⟩,⟨Z2095,(R Z5775 u96 96),Z2095,Z2095⟩,⟨(R u43 Z3015 43),(R Z6918 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z172,Z3498,Z7191,Z172⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),Z4776,(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨Z1577,(R Z5392 u84 84),Z1577,Z1577⟩,⟨(R u109 Z2325 109),Z6176,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z335,Z3682,(R Z7345 u16 16),Z335⟩,⟨(R u118 Z1125 118),(R Z4888 u127 127),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1858,(R Z5542 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6470,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,(R Z3970 u127 127),Z7503,Z459⟩,⟨Z1204,Z5023,Z1204,Z1204⟩,⟨Z2035,(R Z5679 u127 127),Z2035,Z2035⟩,⟨(R Z2834 u127 127),Z6798,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4480,Z7773,(R u109 Z660 109)⟩,⟨(R Z1381 u28 28),(R (R Z5276 u96 96) u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,Z5807,Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z6944,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R u118 Z3189 118) 126),Z6960,(R u1 Z8 1)⟩,⟨(R u78 Z700 78),(R Z4516 u96 96),Z7782,(R u78 Z700 78)⟩,⟨(R u92 Z1388 92),Z5281,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2204 u110 110),Z5819,(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨Z182,Z3512,Z7197,Z182⟩,⟨Z957,(R Z4784 u84 84),Z957,Z957⟩,⟨Z1582,(R Z5404 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z344,Z3690,(R Z7365 u16 16),Z344⟩,⟨Z1132,(R Z4897 u127 127),Z1132,Z1132⟩,⟨Z1864,(R Z5547 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6484,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4000 u90 90),Z7514,(R Z480 u14 14)⟩,⟨Z1209,Z5030,Z1209,Z1209⟩,⟨Z2047,(R Z5697 u127 127),Z2047,Z2047⟩,⟨(R Z2839 u127 127),Z6809,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z7003,Z35⟩,⟨(R Z747 u16 16),(R (R Z4585 u96 96) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1468,(R (R Z5314 u84 84) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2230 107),(R Z5968 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3553,Z7257,(R u65 Z231 65)⟩,⟨Z995,Z4809,Z995,Z995⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R Z5442 u90 90) u127 127),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R Z2486 u128 128),Z6296,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z366,Z3756,Z7412,Z366⟩,⟨Z1155,(R Z4943 u84 84),Z1155,Z1155⟩,⟨Z1886,(R (R Z5598 u90 90) u96 96),Z1886,Z1886⟩,⟨(R Z2677 u84 84),Z6668,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u107 Z545 107),Z4076,Z7569,(R u107 Z545 107)⟩,⟨Z1225,(R (R Z5198 u84 84) u96 96),Z1225,Z1225⟩,⟨Z2063,Z5728,Z2063,Z2063⟩,⟨Z2872,Z6850,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z7073,(R u65 Z68 65)⟩,⟨Z808,Z4660,Z808,Z808⟩,⟨Z1509,(R (R Z5341 u84 84) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2249 43),(R Z6040 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u78 Z282 78),Z3595,(R Z7302 u16 16),(R u78 Z282 78)⟩,⟨Z1067,(R Z4849 u96 96),Z1067,Z1067⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6340,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z388,Z3799,Z7436,Z388⟩,⟨Z1177,Z4974,Z1177,Z1177⟩,⟨(R Z1964 u54 54),(R Z5621 u90 90),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6745,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z592,Z4233,Z7637,Z592⟩,⟨Z1276,(R Z5225 u96 96),Z1276,Z1276⟩,⟨Z2084,(R (R Z5760 u96 96) u127 127),Z2084,Z2084⟩,⟨Z2966,Z6889,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7164,(R u65 Z127 65)⟩,⟨Z898,Z4744,Z898,Z898⟩,⟨(R (R Z1544 u14 14) u62 62),(R (R Z5374 u84 84) u96 96),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 Z2309 45),Z6112,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z318,Z3641,(R Z7326 u16 16),Z318⟩,⟨Z1098,Z4871,Z1098,Z1098⟩,⟨(R u107 Z1818 107),(R Z5505 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6428,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z404,Z3880,Z7468,Z404⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨Z2006,(R Z5653 u96 96),Z2006,Z2006⟩,⟨Z2807,Z6781,Z2807,Z2807⟩⟩,⟨⟨(R u45 Z631 45),Z4404,Z7699,(R u45 Z631 45)⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨Z2100,Z5789,Z2100,Z2100⟩,⟨(R u107 Z3041 107),(R Z6926 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 (R Z3207 u110 110) 126) u128 128),Z6968,(R u1 Z18 1)⟩,⟨(R u78 Z708 78),Z4532,Z7797,(R u78 Z708 78)⟩,⟨(R u92 Z1392 92),Z5288,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2213 43),Z5828,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3521,Z7213,(R Z190 u84 84)⟩,⟨Z962,(R Z4790 u84 84),Z962,Z962⟩,⟨Z1586,(R (R Z5414 u84 84) u127 127),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z349,Z3713,(R Z7375 u16 16),Z349⟩,⟨(R u118 Z1137 118),(R Z4924 u90 90),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1873,Z5555,Z1873,Z1873⟩,⟨(R Z2649 u60 60),Z6502,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4009 u96 96),Z7532,(R u78 Z486 78)⟩,⟨Z1213,Z5036,Z1213,Z1213⟩,⟨Z2051,(R Z5708 u96 96),Z2051,Z2051⟩,⟨Z2847,Z6813,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,Z7009,(R u1 Z39 1)⟩,⟨Z752,Z4596,Z752,Z752⟩,⟨Z1488,(R Z5318 u84 84),Z1488,Z1488⟩,⟨(R u107 Z2235 107),Z5982,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3564,Z7270,(R u65 Z239 65)⟩,⟨Z1002,Z4822,Z1002,Z1002⟩,⟨(R u64 Z1629 64),(R Z5454 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2493 49),Z6304,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3761,Z7418,(R Z375 u16 16)⟩,⟨Z1159,(R Z4948 u84 84),Z1159,Z1159⟩,⟨Z1890,(R Z5604 u90 90),Z1890,Z1890⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6717,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u107 Z554 107),Z4096,Z7575,(R u107 Z554 107)⟩,⟨Z1237,(R Z5204 u84 84),Z1237,Z1237⟩,⟨Z2067,(R Z5737 u127 127),Z2067,Z2067⟩,⟨(R u118 Z2882 118),Z6857,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩⟩,⟨⟨⟨Z87,Z3399,Z7109,Z87⟩,⟨(R u78 Z816 78),(R Z4692 u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1515,(R (R Z5347 u84 84) u90 90),Z1515,Z1515⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6052,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u78 Z288 78),Z3614,(R Z7308 u16 16),(R u78 Z288 78)⟩,⟨Z1072,Z4855,Z1072,Z1072⟩,⟨Z1771,Z5481,Z1771,Z1771⟩,⟨Z2522,Z6356,Z2522,Z2522⟩⟩,⟨⟨Z392,Z3823,Z7442,Z392⟩,⟨Z1181,(R Z4982 u90 90),Z1181,Z1181⟩,⟨(R Z1969 u54 54),(R Z5628 u90 90),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u126 (R u118 Z2774 118) 126),Z6762,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4252 u127 127),Z7653,(R u92 Z597 92)⟩,⟨Z1293,(R Z5238 u90 90),Z1293,Z1293⟩,⟨Z2088,(R Z5764 u96 96),Z2088,Z2088⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6902,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z7177 u16 16),Z141⟩,⟨Z905,(R Z4750 u127 127),Z905,Z905⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R Z5378 u84 84) u96 96),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z328,Z3656,(R Z7332 u16 16),Z328⟩,⟨Z1106,Z4877,Z1106,Z1106⟩,⟨Z1833,(R (R Z5520 u90 90) u127 127),Z1833,Z1833⟩,⟨Z2575,Z6450,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z411 1),Z3884,Z7474,(R u1 Z411 1)⟩,⟨Z1197,(R Z5013 u96 96),Z1197,Z1197⟩,⟨Z2021,(R Z5664 u96 96),Z2021,Z2021⟩,⟨Z2812,Z6787,Z2812,Z2812⟩⟩,⟨⟨(R u45 Z638 45),(R Z4428 u90 90),Z7710,(R u45 Z638 45)⟩,⟨Z1327,(R Z5267 u127 127),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5795 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6934,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,Z6974,(R u65 Z23 65)⟩,⟨(R (R u78 Z719 78) u110 110),(R Z4551 u127 127),Z7806,(R (R u78 Z719 78) u110 110)⟩,⟨Z1397,Z5294,Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z5839,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z194,Z3528,Z7227,Z194⟩,⟨(R (R Z983 u81 81) u84 84),(R Z4795 u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1590,Z5425,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z353,Z3719,Z7400,Z353⟩,⟨Z1142,Z4931,Z1142,Z1142⟩,⟨Z1877,Z5573,Z1877,Z1877⟩,⟨(R Z2653 u60 60),Z6572,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u78 Z503 78),Z4024,Z7537,(R u78 Z503 78)⟩,⟨Z1217,Z5042,Z1217,Z1217⟩,⟨Z2055,(R Z5712 u96 96),Z2055,Z2055⟩,⟨(R u64 Z2857 64),Z6822,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,Z7025,(R u1 Z44 1)⟩,⟨Z772,(R Z4620 u127 127),Z772,Z772⟩,⟨Z1494,(R Z5322 u84 84),Z1494,Z1494⟩,⟨(R u107 Z2239 107),Z6002,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z263,Z3572,(R Z7293 u16 16),Z263⟩,⟨(R Z1015 u28 28),(R Z4830 u90 90),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1678,(R Z5464 u96 96),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6316,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z380,Z3765,Z7425,Z380⟩,⟨Z1164,Z4957,Z1164,Z1164⟩,⟨(R u109 Z1930 109),(R (R Z5610 u90 90) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6724,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,(R Z4120 u127 127),Z7599,Z559⟩,⟨(R Z1251 u96 96),(R Z5212 u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2076,Z5743,Z2076,Z2076⟩,⟨(R u49 Z2898 49),Z6863,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,Z7137,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4734,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R Z5358 u84 84),Z1519,Z1519⟩,⟨(R u107 Z2275 107),Z6058,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z296,Z3618,(R Z7315 u16 16),Z296⟩,⟨(R Z1089 u81 81),(R Z4861 u96 96),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z6402,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z396,Z3845,Z7456,Z396⟩,⟨Z1185,(R Z4987 u90 90),Z1185,Z1185⟩,⟨Z1976,(R Z5634 u90 90),Z1976,Z1976⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z6768 u16 16),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4296 u84 84),Z7658,(R u92 Z605 92)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5242 u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2092,(R Z5770 u96 96),Z2092,Z2092⟩,⟨(R u124 Z2986 124),Z6910,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z161,Z3493,Z7188,Z161⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z4773,(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨Z1574,(R Z5384 u84 84),Z1574,Z1574⟩,⟨(R u109 Z2322 109),Z6160,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z332,Z3675,(R Z7340 u16 16),Z332⟩,⟨(R Z1117 u54 54),Z4883,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1850,Z5537,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6464,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3888,Z7489,(R u65 Z446 65)⟩,⟨Z1201,(R Z5017 u96 96),Z1201,Z1201⟩,⟨Z2026,(R Z5668 u96 96),Z2026,Z2026⟩,⟨Z2820,Z6793,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4456 u90 90),Z7769,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1333 u28 28),(R Z5271 u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2175,(R Z5801 u127 127),Z2175,Z2175⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6940,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3284 64),Z6980,(R u65 Z28 65)⟩,⟨(R (R u78 Z723 78) u110 110),(R Z4564 u96 96),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5302 u127 127),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2226 107),Z5853,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,Z7239,(R u65 Z221 65)⟩,⟨(R Z988 u81 81),Z4804,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1610,(R (R Z5433 u90 90) u96 96),Z1610,Z1610⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z6252 u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z359,Z3733,Z7406,Z359⟩,⟨Z1151,(R Z4937 u84 84),Z1151,Z1151⟩,⟨Z1882,(R Z5583 u127 127),Z1882,Z1882⟩,⟨(R u124 Z2662 124),Z6620,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4036,Z7552,(R u43 Z522 43)⟩,⟨Z1221,(R Z5050 u127 127),Z1221,Z1221⟩,⟨Z2059,Z5720,Z2059,Z2059⟩,⟨(R Z2863 u54 54),Z6833,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R Z7056 u16 16),(R u65 Z64 65)⟩,⟨Z776,Z4636,Z776,Z776⟩,⟨Z1501,(R (R Z5330 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u43 Z2243 43),Z6008,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z272 u14 14),Z3579,(R Z7298 u16 16),(R Z272 u14 14)⟩,⟨Z1051,(R (R Z4837 u90 90) u127 127),Z1051,Z1051⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5468 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6326,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z384,Z3774,Z7429,Z384⟩,⟨Z1168,Z4962,Z1168,Z1168⟩,⟨Z1943,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1943,Z1943⟩,⟨(R u126 (R u118 Z2762 118) 126),(R Z6732 u16 16),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4220,Z7605,(R (R Z588 u16 16) u28 28)⟩,⟨Z1255,Z5217,Z1255,Z1255⟩,⟨Z2080,(R Z5754 u96 96),Z2080,Z2080⟩,⟨(R u113 Z2937 113),Z6872,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,Z7142,(R u65 Z117 65)⟩,⟨Z883,Z4740,Z883,Z883⟩,⟨Z1530,(R Z5368 u84 84),Z1530,Z1530⟩,⟨(R u45 Z2299 45),Z6070,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z308,Z3633,(R Z7321 u16 16),Z308⟩,⟨(R Z1094 u81 81),(R (R Z4867 u96 96) u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1784,Z5495,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6416,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z400,Z3861,Z7462,Z400⟩,⟨Z1189,(R Z5001 u127 127),Z1189,Z1189⟩,⟨(R u118 Z1985 118),(R (R Z5642 u90 90) u127 127),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2796,(R Z6774 u16 16),Z2796,Z2796⟩⟩,⟨⟨(R u92 Z610 92),(R Z4332 u96 96),Z7664,(R u92 Z610 92)⟩,⟨Z1313,(R Z5248 u96 96),Z1313,Z1313⟩,⟨Z2096,(R (R Z5778 u96 96) u127 127),Z2096,Z2096⟩,⟨(R u43 Z3018 43),(R Z6919 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z174,Z3500,Z7193,Z174⟩,⟨(R (R Z934 u81 81) u90 90),Z4778,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1578,(R (R Z5396 u84 84) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z336,Z3683,(R Z7347 u16 16),Z336⟩,⟨(R u118 Z1128 118),Z4889,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1859,(R Z5543 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6472,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3975,Z7504,Z463⟩,⟨Z1205,Z5024,Z1205,Z1205⟩,⟨Z2038,Z5682,Z2038,Z2038⟩,⟨(R Z2835 u127 127),Z6800,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 Z663 109),Z4484,Z7774,(R u109 Z663 109)⟩,⟨(R Z1382 u28 28),Z5277,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2196,(R Z5810 u127 127),Z2196,Z2196⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6947,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35895 ok35895)
