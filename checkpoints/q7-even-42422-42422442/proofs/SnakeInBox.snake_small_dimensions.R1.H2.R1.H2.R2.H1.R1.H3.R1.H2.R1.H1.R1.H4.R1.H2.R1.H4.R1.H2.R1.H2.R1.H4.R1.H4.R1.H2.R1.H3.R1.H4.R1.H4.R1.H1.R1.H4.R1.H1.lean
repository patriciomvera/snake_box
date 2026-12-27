import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s38599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8781695088973470040072) (lf 57349)) (node (lf 33538124898341) (lf 900825489529700416) (lf 1044939574134423612) (lf 33538124898341)) (node (lf 141300197744817) (lf 6715398561528040243240) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 954873080621727816) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044522893318) (lf 3391829) (lf 792723698397610020) (lf 81605370723245044522893318)) (node (lf 62126769446953) (lf 711652306961285144) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262142083443769480) (lf 954858784151683116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 1004403881503293454) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972861642219094152) (lf 3416479) (lf 8560226090190170095654) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 7600923333064909127704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 7084387489496965791790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007269) (lf 1004407182319927344) (lf 2007269) (lf 2007269))) (node (node (lf 8486322024707362447522) (lf 95668450738220) (lf 9002839867066505691184) (lf 8486322024707362447522)) (node (lf 1423172670715281452) (lf 783713204097630238) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056403) (lf 864793391492759610) (lf 2056403) (lf 2056403)) (node (lf 70927023808577) (lf 6493920521460625080328) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 8560081961807954444302) (lf 1409359877)) (node (lf 34637904994319) (lf 107215269642304) (lf 1071984262045827132) (lf 34637904994319)) (node (lf 97926681079912863791333380) (lf 7084387486198430908456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 123152819290188) (lf 16040911015) (lf 16040911015))) (node (node (lf 1450121) (lf 3408225) (lf 8781478931584518651940) (lf 1450121)) (node (lf 11289920813158002606098) (lf 756688305382555672) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12249124504285601153092) (lf 900822184887795756) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1076488969238724782) (lf 1004403882979688484) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2080563215) (lf 900809545872900120) (lf 828755793951522858) (lf 2080563215)) (node (lf 11511056563710617518104) (lf 83570400526360) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777863) (lf 1116988373153185838) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 1004407182856798264) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786647049) (lf 116561319460908) (lf 7674728336952530599984) (lf 26940786647049)) (node (lf 34638576148511) (lf 9150422816960100646942) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1008908578629353530) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 747672308961034248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 6789167512429386874900) (lf 11208302727)) (node (lf 97318524510351) (lf 13087146060) (lf 8560226106682844512324) (lf 97318524510351)) (node (lf 13490512007) (lf 900812289551695912) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 9150593983432754987092) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268876947) (lf 3342697) (lf 8707745998485074772004) (lf 10268876947)) (node (lf 16443187365) (lf 83570400264216) (lf 16443187365) (lf 16443187365)) (node (lf 8781650092566125265038) (lf 109956263641132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 1004407181648838694) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 819744752982736926) (lf 7674701312056231444522) (lf 303139)) (node (lf 12953526425) (lf 83571340345368) (lf 12953526425) (lf 12953526425)) (node (lf 8120901717) (lf 837769593765707830) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 129756532932668) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128105521160359) (lf 927848737299611694) (lf 8560118010396182773810) (lf 128105521160359)) (node (lf 106115691307167) (lf 900806795349000222) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 105560633081920) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 7674638242969750470664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490004103) (lf 3408201) (lf 6789149506826970382372) (lf 13490004103)) (node (lf 131403384938639) (lf 123152819290147) (lf 9445804950002544263272) (lf 131403384938639)) (node (lf 99135754527527676485877828) (lf 8265096200508301541416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 1004403881100640264) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546503) (lf 3539313) (lf 8560081975002093977638) (lf 10671546503)) (node (lf 93696104703966975552176150) (lf 7822239225953552613400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027448521) (lf 1117005965339246636) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 1044928579018317866) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 1116999920575774750) (lf 8781713122063677227050) (lf 1368103)) (node (lf 67624059232299) (lf 819741997224263710) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564270233) (lf 100064014467126) (lf 14564270233) (lf 14564270233)) (node (lf 17249034477) (lf 1153044114113036368) (lf 17249034477) (lf 17249034477))) (node (node (lf 32438747504683) (lf 1116999922186387510) (lf 1153022668267028536) (lf 32438747504683)) (node (lf 35738356228145) (lf 1008893186406088734) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 105561572900928) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1071931485487333384) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 6493992582353198022670) (lf 90119)) (node (lf 59926672416805) (lf 107215269232704) (lf 1153025966801928252) (lf 59926672416805)) (node (lf 140750441922744) (lf 7600842277067709333544) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 1117002666804641864) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3359063) (lf 8560081973902582349860) (lf 11745353871)) (node (lf 11216124835161333678124) (lf 711652309108768792) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7181279307) (lf 95665967710252) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574827) (lf 1004417075643023374) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 972878684850651272) (lf 3441023) (lf 9445804913718660546598) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 9150449835259330035736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070630109332) (lf 837765196658720814) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 1044957720908464176) (lf 8121147447) (lf 8121147447))) (node (node (lf 1384489) (lf 102265520603180) (lf 936845484885508144) (lf 1384489)) (node (lf 1564735) (lf 7379517371482252951582) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 900822187572265018) (lf 2056347) (lf 2056347)) (node (lf 70926621089889) (lf 8707529810309797806088) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 936826793187835918) (lf 4630683653)) (node (lf 25841409253391) (lf 1008916280780783688) (lf 1099008059235991612) (lf 25841409253391)) (node (lf 125357748953282) (lf 8264979106917989695528) (lf 125357748953282) (lf 125357748953282)) (node (lf 1908841) (lf 8456634444) (lf 1908841) (lf 1908841))) (node (node (lf 114361021612168) (lf 3514795) (lf 882795691481989156) (lf 114361021612168)) (node (lf 16308953267) (lf 756688307798474776) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 1008908577555300396) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 950373881590972452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999886538786652302) (lf 954870333587488792) (lf 8781478934883053535274) (lf 999886538786652302)) (node (lf 11511308769138242289688) (lf 8265069170114444247064) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023635) (lf 8265096203806836424750) (lf 2023635) (lf 2023635)) (node (lf 113643491687329514818043960) (lf 1071972722139840568) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727112224777) (lf 7516741676) (lf 8560226095687728234544) (lf 57727112224777)) (node (lf 69823216705567) (lf 7600923336363444011038) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 102263038017594) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326211) (lf 6494019600652427411464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3244351) (lf 792714902304587796) (lf 13356032135)) (node (lf 131403519221927) (lf 954876383787122766) (lf 8781695121958818873412) (lf 131403519221927)) (node (lf 57729259987013) (lf 900812291967615016) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 1117009264277127252) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295441557) (lf 3244397) (lf 9002947946860493013028) (lf 14295441557)) (node (lf 134152768077988) (lf 7084333434206809341976) (lf 134152768077988) (lf 134152768077988)) (node (lf 53331750412365) (lf 109958679560236) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084153425) (lf 950356289807319082) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1351843) (lf 900809546275553310) (lf 7674728333653995716650) (lf 1351843)) (node (lf 16711622809) (lf 6715371534432717832222) (lf 16711622809) (lf 16711622809)) (node (lf 6510288921) (lf 7600923349557583544374) (lf 6510288921) (lf 6510288921)) (node (lf 9187586568371679461560) (lf 140746078969916) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128104984289445) (lf 95668451278894) (lf 1153019369732145202) (lf 128104984289445)) (node (lf 105015642808479) (lf 86868935409694) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876131) (lf 8265069192104676802624) (lf 1876131) (lf 1876131)) (node (lf 3293455) (lf 9002803816279254106120) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11342651529) (lf 3391821) (lf 8560036937906308562980) (lf 11342651529)) (node (lf 8781505959783715651726) (lf 1117015863829921888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147973) (lf 1008898683024703528) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 936823494854443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 13745439023113) (lf 3309941) (lf 7674674288259443916838) (lf 13745439023113)) (node (lf 101717107957927) (lf 819738703521300504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1117009263874179116) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 1062965521945559082) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120685952419553314) (lf 783718705078321192) (lf 9445831937515448074282) (lf 88859811120685952419553314)) (node (lf 94905178124557991190806554) (lf 86866519228446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761939) (lf 954863184077553718) (lf 761939) (lf 761939)) (node (lf 17181917420) (lf 1153049062921994344) (lf 17181917420) (lf 17181917420))) (node (node (lf 90068884478223274941366282) (lf 900827140340645946) (lf 9002893914660080746552) (lf 90068884478223274941366282)) (node (lf 35738222010417) (lf 783718697226567720) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 1008916274136842312) (lf 7047258149) (lf 7047258149)) (node (lf 3244321) (lf 8560145008904202862600) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 8560027918612425900046) (lf 548875)) (node (lf 1433647) (lf 1008911880586788928) (lf 1071964470836232252) (lf 1433647)) (node (lf 581699) (lf 783718702595293224) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1008919572671742028) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198828687) (lf 3490135) (lf 9445525689442251440164) (lf 113811198828687)) (node (lf 11879702697) (lf 9150296712871999160344) (lf 11879702697) (lf 11879702697)) (node (lf 44535388921925) (lf 100060658843692) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856700463) (lf 1153044109683851278) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 95668450910254) (lf 7231916403891613597738) (lf 1269907)) (node (lf 66524816023607) (lf 7822320290746845429784) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 8265006131814288850990) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 1071979318672736304) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112241189) (lf 107215269134380) (lf 1098975073886765104) (lf 57727112241189)) (node (lf 69823350956091) (lf 9150404802561591132190) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 1008908577555447866) (lf 6241820749) (lf 6241820749)) (node (lf 17249018081) (lf 738665109706276872) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 1152999578522845198) (lf 2617319431)) (node (lf 61026049810447) (lf 1117002671837872200) (lf 7674728344649111994430) (lf 61026049810447)) (node (lf 5302198343) (lf 7379562412976084877352) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 954876379156611150) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3260771) (lf 1071946878650122276) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 819738698689380376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 900825483422728236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084202601) (lf 1062972118612672548) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140077751713934) (lf 107212585173016) (lf 882798990016872490) (lf 8191210140077751713934)) (node (lf 16711622839) (lf 8265096191712208519192) (lf 16711622839) (lf 16711622839)) (node (lf 1826967) (lf 1008901981559586862) (lf 1826967) (lf 1826967)) (node (lf 141303956300009) (lf 122608297689148) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57728185999369) (lf 13087260716) (lf 9445669811227397324848) (lf 57728185999369)) (node (lf 69823216607263) (lf 9150449838557864919070) (lf 69823216607263) (lf 69823216607263)) (node (lf 1153045214564909264) (lf 7822320312737077985344) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3514795) (lf 7231889363602151653384) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 828743699323617300) (lf 9740061028098481635332)) (node (lf 105015105904807) (lf 113262784806990) (lf 8781695128555888640080) (lf 105015105904807)) (node (lf 57729259986953) (lf 1008898681950797864) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425576) (lf 136347898544240) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3691192343) (lf 3285391) (lf 9445777891021384646692) (lf 3691192343)) (node (lf 1499191) (lf 7822203197156533583896) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 116553870311468) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 1004403883382341674) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1351717) (lf 927848736225869854) (lf 8707800044979138199594) (lf 1351717)) (node (lf 136901614182553) (lf 756691603917439006) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101272277) (lf 9150449851752004452406) (lf 15101272277) (lf 15101272277)) (node (lf 8523833451) (lf 1004417078864248894) (lf 8523833451) (lf 8523833451))) (node (node (lf 101716705222793) (lf 95668451393582) (lf 9445669812326908952626) (lf 101716705222793)) (node (lf 864796144299262110) (lf 927828392173748254) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892515) (lf 8265096213702441074752) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 8560117987306438590472) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652502150) (lf 3359055) (lf 7010528450110397169700) (lf 900812294652502150)) (node (lf 26941189365801) (lf 123153758814275) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107668906181) (lf 92367433367592) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1044957718224109576) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410069) (lf 3408249) (lf 882796790993616934) (lf 3825410069)) (node (lf 135802102669479) (lf 7600896311467144855576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 123153758814252) (lf 1990867) (lf 1990867)) (node (lf 1675403390463279188) (lf 1071979318270083114) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 100617059377319) (lf 878307491728326696) (lf 8781451916583824146480) (lf 100617059377319)) (node (lf 102816351084699) (lf 86868935147550) (lf 102816351084699) (lf 102816351084699)) (node (lf 680011) (lf 1116992771199991862) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747998) (lf 1153055659991761012) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 102266259726498) (lf 1008908577555300387) (lf 9002947957855609290808) (lf 102266259726498)) (node (lf 70922862567473) (lf 900812289283031080) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852564549) (lf 7822347338732888768584) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 8707745983091911983112) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 765690006005432334) (lf 1597575)) (node (lf 61026184060971) (lf 105560633008192) (lf 1071971067906097212) (lf 61026184060971)) (node (lf 1663171) (lf 8264961092519480180776) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1008922871206674508) (lf 16040927463) (lf 16040927463))) (node (node (lf 1712271) (lf 3490139) (lf 7231952429390097743908) (lf 1712271)) (node (lf 1466419) (lf 6715371531134182948888) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 100063074762796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361574202983892762670) (lf 950352990869733412) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12550627475) (lf 783715955561054232) (lf 8781442906086034505770) (lf 12550627475)) (node (lf 35737953443865) (lf 900803496814116888) (lf 35737953443865) (lf 35737953443865)) (node (lf 974871) (lf 8265042160611307880494) (lf 974871) (lf 974871)) (node (lf 70926621139061) (lf 1153044112099770418) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 31338833174537) (lf 13086851116) (lf 8707718983484380266544) (lf 31338833174537)) (node (lf 35738356146207) (lf 837756397210255390) (lf 35738356146207) (lf 35738356146207)) (node (lf 778271) (lf 8265069188806141919290) (lf 778271) (lf 778271)) (node (lf 141303889002688) (lf 8560027915313891016712) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 6272631656766815633428) (lf 2617434119)) (node (lf 61027123585039) (lf 116559171977292) (lf 8707800055974254477374) (lf 61027123585039)) (node (lf 5302181895) (lf 8265006128515753967656) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487820840) (lf 1117005965339525198) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 46730922074131) (lf 3211625) (lf 8560145024297365651492) (lf 46730922074131)) (node (lf 12013838485) (lf 83567984345112) (lf 12013838485) (lf 12013838485)) (node (lf 113813078204559) (lf 1008911876090232876) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084202545) (lf 1004396186532397094) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6510092313) (lf 878294296917508126) (lf 1071950177185005610) (lf 6510092313)) (node (lf 101717107875993) (lf 1008889886931681304) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 95665968250926) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641238713) (lf 127550328823868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 128104447402149) (lf 878304193596047406) (lf 8781713125362212110384) (lf 128104447402149)) (node (lf 106115691405487) (lf 7822320294045380313118) (lf 106115691405487) (lf 106115691405487)) (node (lf 876647) (lf 900825487046672448) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8781415865796572561416) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170950) (lf 3293509) (lf 1062930883168141332) (lf 9740205152083657170950)) (node (lf 131404458746027) (lf 1008922877850550356) (lf 9445804936808404729936) (lf 131404458746027)) (node (lf 48933166948361) (lf 8265069178910537269288) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020815994978472) (lf 1004393985495842824) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10268893319) (lf 3441009) (lf 7010528451209908797478) (lf 10268893319)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192777) (lf 8456339500) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279994892218925104) (lf 1004407181917274154) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10773348921001831055364) (lf 86868935073822) (lf 8707908131370195288106) (lf 10773348921001831055364)) (node (lf 34638710399019) (lf 756691606333358110) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272265) (lf 954863182198439990) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 1071972722542493758) (lf 2056379) (lf 2056379))) (node (node (lf 8560081976655523119240) (lf 927848737836482614) (lf 1044936275599523896) (lf 8560081976655523119240)) (node (lf 35738356260921) (lf 9150539910550412492830) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 1008911877164236864) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 882780298319200264) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9961448981879698046982) (lf 3490127) (lf 8707628904894762926116) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 10939777136) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262142083443769540) (lf 864786790262095916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1004393985898496014) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 3506553) (lf 1071947978161750054) (lf 101715094462601)) (node (lf 135801968418983) (lf 9150422813661565763608) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 6863008546213539004462) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 950360688256548912) (lf 16712114405) (lf 16712114405))) (node (node (lf 100617059360903) (lf 1008913530189774888) (lf 7674674293757002055728) (lf 100617059360903)) (node (lf 1126004372998013082) (lf 6862972508620426952734) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 7822284280641524072506) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 7674485120582419595272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1053944579064422562) (lf 107214866874426) (lf 9003074058645175894072) (lf 1053944579064422562)) (node (lf 8657575985) (lf 1008898681950535720) (lf 8657575985) (lf 8657575985)) (node (lf 16443580645) (lf 927851482857455688) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 8781587002582412951560) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 9445777875628221857800) (lf 155653)) (node (lf 59926403964965) (lf 900825483422752832) (lf 1062953972912341052) (lf 59926403964965)) (node (lf 141300197695665) (lf 6862972514117985091624) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 1008916275210747976) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3424597) (lf 7010555471708161441828) (lf 10671480967)) (node (lf 11215908654132681343016) (lf 6862900447727854010392) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8560262142083443753096) (lf 1008901980485435436) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749317144620) (lf 122605076447246) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 972878684850667668) (lf 3359103) (lf 9445669805729839185958) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 7822284261949826400280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 7600896323561772761134) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007253) (lf 950373882396278832) (lf 2007253) (lf 2007253))) (node (node (lf 8486285992611741450374) (lf 100066497314860) (lf 9445561724836340236336) (lf 8486285992611741450374)) (node (lf 173727132655674) (lf 783713205037154334) (lf 173727132655674) (lf 173727132655674)) (node (lf 1728667) (lf 900822185156345914) (lf 1728667) (lf 1728667)) (node (lf 70927023743073) (lf 666607515668217864) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 8707655914397899292686) (lf 2483101701)) (node (lf 61027123601455) (lf 109964249628744) (lf 1099005860212703292) (lf 61027123601455)) (node (lf 97926681115941660810297348) (lf 7379535391378320605224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1117015860944044108) (lf 16577781927) (lf 16577781927))) (node (node (lf 1712265) (lf 3440993) (lf 9002839860469435924516) (lf 1712265)) (node (lf 11289920815357025861650) (lf 7600815246673852039192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12249124504285802504260) (lf 102259682132012) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 131407344681134) (lf 116009483075620) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 4228112399) (lf 89620398833688) (lf 7010591503803715354666) (lf 4228112399)) (node (lf 11511308769138242404392) (lf 1116976278525280280) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023641) (lf 95665967956014) (lf 2023641) (lf 2023641)) (node (lf 70926621024313) (lf 1004417078461595704) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 57727649128485) (lf 123156241842220) (lf 8560172052492199690288) (lf 57727649128485)) (node (lf 69823216705591) (lf 837756400565698590) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321745) (lf 9150593969139103825978) (lf 6510321745) (lf 6510321745)) (node (lf 3285391) (lf 7010510420318724866056) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3309885) (lf 765693304540315668) (lf 13355786375)) (node (lf 131403519221931) (lf 136352529055820) (lf 8707800059272789360708) (lf 131403519221931)) (node (lf 13893165191) (lf 7600959370658021179432) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915945) (lf 1008922873220038740) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220755) (lf 3391851) (lf 8560226089090658467876) (lf 1220755)) (node (lf 16443187349) (lf 1116976278525018136) (lf 16443187349) (lf 16443187349)) (node (lf 8781650092016033906830) (lf 927851479636181036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186193) (lf 1044957720237375526) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 319523) (lf 878301993499017246) (lf 8560145027595900534826) (lf 319523)) (node (lf 16711688377) (lf 1116976278928293912) (lf 16711688377) (lf 16711688377)) (node (lf 5973385241) (lf 837769594705231926) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360920) (lf 129749620613180) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104447402121) (lf 954858789453594670) (lf 8707691962986127622194) (lf 128104447402121)) (node (lf 105015911309487) (lf 927828389892030494) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925349) (lf 1116998268757835840) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 8560081958509419560968) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325703) (lf 3424585) (lf 747687702123823140) (lf 92919001325703)) (node (lf 131404458745999) (lf 123156241973344) (lf 9445804952201567518828) (lf 131404458745999)) (node (lf 99135164195684672269221896) (lf 954855487496159272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7181262891) (lf 116007604027400) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282224791) (lf 3178869) (lf 8707655927592038826022) (lf 12282224791)) (node (lf 93696104730989123407757334) (lf 8264961083723387158552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206735) (lf 113258154016812) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 1044951123436044330) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 107212987940894) (lf 9003074050948594499626) (lf 30239724216359)) (node (lf 34638576115755) (lf 837756396002181150) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 8265069186607118663734) (lf 16711884953) (lf 16711884953)) (node (lf 16846332141) (lf 1071984262045827155) (lf 16846332141) (lf 16846332141))) (node (node (lf 58827831894059) (lf 107214598553654) (lf 8560145035292481929272) (lf 58827831894059)) (node (lf 4362592313) (lf 1116979577060458526) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 1116998269160849472) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 1152996279987961864) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 6789140487533087719438) (lf 155655)) (node (lf 59927477755949) (lf 927848738507571264) (lf 936856480001851452) (lf 59927477755949)) (node (lf 140750441922736) (lf 8264925063722461151272) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 109959619412040) (lf 1892455) (lf 1892455))) (node (node (lf 13892837519) (lf 3408215) (lf 8707655926492527198244) (lf 13892837519)) (node (lf 11216124835161333678120) (lf 7822131139562495524888) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5167996939) (lf 837769590141796396) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574823) (lf 1044957718626762766) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3473791) (lf 6789194546121779052586) (lf 1269787)) (node (lf 1515577) (lf 864774699795087384) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 7379562416274619760686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 1062946276331118640) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786663461) (lf 102259078152236) (lf 1044931877553012784) (lf 26940786663461)) (node (lf 35738356244535) (lf 819741998700740638) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021966727823514) (lf 9150485882748046737466) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 70926621089857) (lf 6125057697579801018376) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1044913185855340558) (lf 4630814725)) (node (lf 61026049810471) (lf 109962102440008) (lf 1153051255569743932) (lf 61026049810471)) (node (lf 1026937276696404162) (lf 837761897184313384) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642343) (lf 136347898544204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3162467) (lf 936838887815741476) (lf 1204243)) (node (lf 12550824083) (lf 9150341748868272947224) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465414) (lf 102262098051116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926084202605) (lf 1004417077119418404) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 999903581552459926) (lf 1008895936929988632) (lf 9002839863767970807850) (lf 999903581552459926)) (node (lf 12953526455) (lf 927825093638864920) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 954858786031042606) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445145505848) (lf 1071979319209607224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31339370061833) (lf 13087146028) (lf 8707800048277673082928) (lf 31339370061833)) (node (lf 34638307647519) (lf 7822284265248361283614) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709958062288) (lf 1116994970625966138) (lf 123709958062288) (lf 123709958062288)) (node (lf 3350935) (lf 6789167505832317108232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7010555462912068419604) (lf 7305658333200028598407)) (node (lf 105015240155279) (lf 1008919577168183374) (lf 9445777908613570691140) (lf 105015240155279)) (node (lf 40136939708425) (lf 9150485872852442087464) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1117015860944175200) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1745045) (lf 3342701) (lf 9445669804630327558180) (lf 1745045)) (node (lf 134152768077972) (lf 7379481339386699038744) (lf 134152768077972) (lf 134152768077972)) (node (lf 62127843434573) (lf 1117002666804314156) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084153393) (lf 1004399485335765034) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1368227) (lf 900827138461597726) (lf 8560172049193664806954) (lf 1368227)) (node (lf 106115288604825) (lf 6862945487022662680606) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901705) (lf 7822284278442500816950) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 140751649374268) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101716168319113) (lf 107214061568046) (lf 8560145031993947045938) (lf 101716168319113)) (node (lf 7084410014100092207262) (lf 1116979577060163614) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1925351) (lf 927847083871420480) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 7674647250169005228040) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490135177) (lf 3440973) (lf 6494019616045590200356) (lf 13490135177)) (node (lf 8781505959783715618958) (lf 1117015865977405536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 9150593959243499175976) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 950373879711924232) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910025) (lf 3342709) (lf 8560118003799113007142) (lf 1677910025)) (node (lf 105015777091751) (lf 7084387477402337886232) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 116556688949292) (lf 696403) (lf 696403)) (node (lf 66528306045013) (lf 1062942977796333610) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88859811084653856798556166) (lf 819747502097350696) (lf 6789203556619568693296) (lf 88859811084653856798556166)) (node (lf 105015911276715) (lf 927828389891768350) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 954863185017077814) (lf 761931) (lf 761931)) (node (lf 16779215084) (lf 1071986468652433516) (lf 16779215084) (lf 16779215084))) (node (node (lf 90068884532266470469812234) (lf 107214866579514) (lf 9445615772429915291704) (lf 90068884532266470469812234)) (node (lf 4362575929) (lf 819747494782402600) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 109958679593032) (lf 7852630117) (lf 7852630117)) (node (lf 3277089) (lf 8781505937789120135176) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 8707601871202370748430) (lf 548883)) (node (lf 26941189349415) (lf 1008913531800387648) (lf 1153029265336860732) (lf 26941189349415)) (node (lf 614467) (lf 6863008542915004121128) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 113257214492748) (lf 7449927751) (lf 7449927751))) (node (node (lf 927837191354310790) (lf 3359067) (lf 9445534696641506197540) (lf 927837191354310790)) (node (lf 12953460911) (lf 711652312464211992) (lf 12953460911) (lf 12953460911)) (node (lf 59928551710789) (lf 927841584031383596) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 950352989795991572) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1532059) (lf 878288798956634136) (lf 7674638261661448142890) (lf 1532059)) (node (lf 31339772715033) (lf 8265042148516679974936) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 864786793483468846) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 1153044111965552688) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061863) (lf 109962102112300) (lf 1153018270220517424) (lf 31339370061863)) (node (lf 35738356211759) (lf 819742002056183838) (lf 35738356211759) (lf 35738356211759)) (node (lf 794719) (lf 1116994970222952506) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 7010501413119470108680) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 8560172033800502018062) (lf 4764803079)) (node (lf 34637770711055) (lf 109962102554696) (lf 8560172060188781084734) (lf 34637770711055)) (node (lf 6912811079) (lf 864783492532666408) (lf 6912811079) (lf 6912811079)) (node (lf 62129453998121) (lf 1008919573745631310) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013756563) (lf 3309923) (lf 1153011673150750756) (lf 12013756563)) (node (lf 12416606373) (lf 837753097467297816) (lf 12416606373) (lf 12416606373)) (node (lf 131405666967755) (lf 105558217064492) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856913489) (lf 1071979317867429924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4362330137) (lf 1116999920173121560) (lf 936842186350624810) (lf 4362330137)) (node (lf 106115288719529) (lf 954846691403137048) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 9150593962542034059310) (lf 2023623) (lf 2023623)) (node (lf 141303956299961) (lf 116011630624828) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 97318121824421) (lf 819750800632234030) (lf 8707908134668730171440) (lf 97318121824421)) (node (lf 96111964126363120197550110) (lf 864777998329970718) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 843877) (lf 8265042170506912530496) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 7674611221371986198536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3195205) (lf 8707691946493453205524) (lf 9740205143286557491204)) (node (lf 96218744414351) (lf 1117005970372755534) (lf 9445777915210640457808) (lf 96218744414351)) (node (lf 57729796874309) (lf 92366493548584) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 122609505820752) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3691241495) (lf 3342703) (lf 8781713118765142343716) (lf 3691241495)) (node (lf 34638441930803) (lf 8264925054926368129048) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 123151745384492) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225898279995991999184944) (lf 116009885728810) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10773096719422698307588) (lf 954870333990141982) (lf 8781587021274110623786) (lf 10773096719422698307588)) (node (lf 9150449853405433495704) (lf 7600815249972386922526) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14564368585) (lf 864791192469504054) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 1044939574134595646) (lf 8523833403) (lf 8523833403))) (node (node (lf 128105521225897) (lf 107214061682734) (lf 9445795913116475555890) (lf 128105521225897)) (node (lf 864796144030826654) (lf 927828393113272350) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 954868681635692608) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 8707691939896383438856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2885804043) (lf 3408207) (lf 7231889378995314442276) (lf 2885804043)) (node (lf 35737416622125) (lf 123158389571680) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595131529) (lf 1116985075021316136) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1071979315988381704) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 3424633) (lf 936839987327369254) (lf 31337759285257)) (node (lf 105015642841255) (lf 7822257240352062128152) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 136347495825452) (lf 1728659) (lf 1728659)) (node (lf 1675405039932047444) (lf 1098994318964588586) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 96218610196615) (lf 900827139132686376) (lf 828759092486406192) (lf 96218610196615)) (node (lf 855786745484361882) (lf 1116979577059901470) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 100064014762038) (lf 1007699) (lf 1007699)) (node (lf 115457138711704186634616894) (lf 6272532570977943535624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1053944579064422562) (lf 1008908582051905594) (lf 9445669815625443835960) (lf 1053944579064422562)) (node (lf 8657575997) (lf 92364077367336) (lf 8657575997) (lf 8657575997)) (node (lf 7852564517) (lf 8265069196502723313736) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 8781532959386884407304) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 8560054940210190172174) (lf 1335443)) (node (lf 34637904994343) (lf 107215269527616) (lf 1098992666072973372) (lf 34637904994343)) (node (lf 1613893) (lf 819747498674798632) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 116555749425228) (lf 16577798375) (lf 16577798375))) (node (node (lf 11879440521) (lf 3539291) (lf 7674674287159932289060) (lf 11879440521)) (node (lf 63225878470707) (lf 6862945483724127797272) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249052440094493458500) (lf 1116992771199516716) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407411798191) (lf 1004396186398179364) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1269909) (lf 878304192119652376) (lf 9002803834970951778346) (lf 1269909)) (node (lf 66524816023593) (lf 927825091357147160) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038938879508502) (lf 9150485876150976970798) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528440393833) (lf 116010825252920) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57728185999399) (lf 113260637044780) (lf 8781505959779352690736) (lf 57728185999399)) (node (lf 69823350956079) (lf 7822257243650597011486) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843423) (lf 8265096210403906191418) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 8707601867903835865096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 6493992585651732906004) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 116561319460940) (lf 9445777905315035807806) (lf 91277957943850287122169870)) (node (lf 98531217785703672605851654) (lf 864783494948585512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 113258154295374) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074117) (lf 3228009) (lf 8707718976887310499876) (lf 46730922074117)) (node (lf 16443138213) (lf 927825091356885016) (lf 16443138213) (lf 16443138213)) (node (lf 8781650092566125297862) (lf 105560632983596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856716849) (lf 1004399485067329574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 158333969612824) (lf 89620801224734) (lf 1098971775351881770) (lf 158333969612824)) (node (lf 136901614297257) (lf 9150593950447406153752) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 1116988373556199470) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 127557509644348) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 101716705222823) (lf 878307492130979886) (lf 9003074054247129382960) (lf 101716705222823)) (node (lf 106115691405471) (lf 8265042151815214858270) (lf 106115691405471) (lf 106115691405471)) (node (lf 942183) (lf 927847081589702720) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 6789194527430081380360) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083657170948) (lf 3342661) (lf 1153002877057728532) (lf 9740205152083657170948)) (node (lf 131403384971407) (lf 116559172206676) (lf 8781713156148537688168) (lf 131403384971407)) (node (lf 57729259970569) (lf 927833889731887144) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 950352988990685192) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 3457393) (lf 8707628905994274553894) (lf 12282175639)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716465226540220488) (lf 954876376337989676) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1990771) (lf 950367284923760682) (lf 1990771) (lf 1990771))) (node (node (lf 10773348923200854310916) (lf 89620801781790) (lf 8781695107665167712298) (lf 10773348923200854310916)) (node (lf 33539064487979) (lf 9150341752166807830558) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711950553) (lf 1008906378532192310) (lf 16711950553) (lf 16711950553)) (node (lf 16846315707) (lf 1071979319612260414) (lf 16846315707) (lf 16846315707))) (node (node (lf 8560118009301034123400) (lf 1008913531129298998) (lf 1062950674377441336) (lf 8560118009301034123400)) (node (lf 35738356260913) (lf 954849990877544478) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 9150593972437638709312) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 936823494652952584) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9961593105863866925062) (lf 3211601) (lf 8781415881189735350308) (lf 9961593105863866925062)) (node (lf 35737416605737) (lf 13087260784) (lf 35737416605737) (lf 35737416605737)) (node (lf 7969930299079227113608) (lf 900815587817930796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722712141) (lf 950352989393338382) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 101715094446217) (lf 3539321) (lf 1153012772662378534) (lf 101715094446217)) (node (lf 105015642742935) (lf 837753102030815256) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 7084369475098456277038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114389) (lf 1004403883784994864) (lf 16712114389) (lf 16712114389))) (node (node (lf 127005875364007) (lf 107213658914856) (lf 8560118009296671146032) (lf 127005875364007)) (node (lf 1126002723126591642) (lf 7084333437505344225310) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 8265006138411358617658) (lf 2056415) (lf 2056415)) (node (lf 2105473) (lf 8559928836122088685576) (lf 2105473) (lf 2105473))) (node (node (lf 26941055131685) (lf 1116999922454822970) (lf 9445795916415010439224) (lf 26941055131685)) (node (lf 96718788228421268288241712) (lf 92366493286440) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 8265096218100487585864) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 9002947931467330224136) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 9445804897225986129928) (lf 286725)) (node (lf 59927477723179) (lf 900827140743299136) (lf 1071961172301299772) (lf 59927477723179)) (node (lf 106115624272048) (lf 7084333443002902364200) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 9150593976835685220424) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3473749) (lf 7231916400593078714404) (lf 11745222791)) (node (lf 91882494649641645491191848) (lf 7084261376612771282968) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1663051) (lf 95665028186156) (lf 1663051) (lf 1663051)) (node (lf 15906717924) (lf 950363984509779982) (lf 15906717924) (lf 15906717924))) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 8707908129171172032550) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 8265006119719660945432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098997070630109380) (lf 8264979110216524578862) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 1004417077924724784) (lf 2023543) (lf 2023543))) (node (node (lf 8486322021408760414342) (lf 107214597963820) (lf 855780690384879664) (lf 8486322021408760414342)) (node (lf 173726931304492) (lf 6863008537417445982238) (lf 173726931304492) (lf 173726931304492)) (node (lf 2056395) (lf 7822320309438543102010) (lf 2056395) (lf 2056395)) (node (lf 70927023743041) (lf 7010429355525432049672) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 828740400788733966) (lf 4630585349)) (node (lf 61026184060943) (lf 927851487487967304) (lf 1153049056546455612) (lf 61026184060943)) (node (lf 97926681115943859833552900) (lf 837761894768394280) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 123153758814284) (lf 15503777959) (lf 15503777959))) (node (node (lf 1712305) (lf 3473761) (lf 9445561718239270469668) (lf 1712305)) (node (lf 12550856883) (lf 7822176175558769311768) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 927843783054671916) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 122606552842276) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86441664369572064459407374) (lf 107212584878104) (lf 8560118005998136262698) (lf 86441664369572064459407374)) (node (lf 11511308769138242404376) (lf 83571340050456) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1777815) (lf 7822347324439237607470) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445950943320) (lf 1044957721445335096) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 31338833158153) (lf 123158389325868) (lf 8707746005082144538672) (lf 31338833158153)) (node (lf 34638576082975) (lf 7379562407478526738462) (lf 34638576082975) (lf 34638576082975)) (node (lf 8657838161) (lf 1008908579568877626) (lf 8657838161) (lf 8657838161)) (node (lf 3293443) (lf 7674593206973476683784) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 7674611227969055965204) (lf 11208351879)) (node (lf 105015240155303) (lf 10939777100) (lf 8781587035567761784900) (lf 105015240155303)) (node (lf 8486430125394151096454) (lf 7822320299542938452008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 1117009263874408532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408787) (lf 3178861) (lf 8707800041680603316260) (lf 14295408787)) (node (lf 16443023509) (lf 83571339788312) (lf 16443023509) (lf 16443023509)) (node (lf 1712209) (lf 954873077803057196) (lf 1712209) (lf 1712209)) (node (lf 70926084186161) (lf 1071979318001647654) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 352291) (lf 878304192522305566) (lf 8707718980185845383210) (lf 352291)) (node (lf 12416524441) (lf 756691601769955358) (lf 12416524441) (lf 12416524441)) (node (lf 6510288969) (lf 7379562420672666271798) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812360888) (lf 129757338239036) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101716705222821) (lf 1008901984982138926) (lf 855781789896507442) (lf 101716705222821)) (node (lf 105015911309471) (lf 954849988058906654) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 105561572606016) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 8707655911099364409352) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187370119) (lf 3457353) (lf 7010510435711887654948) (lf 110511187370119)) (node (lf 7010555477762724118670) (lf 123152819290179) (lf 9445831973799331790956) (lf 7010555477762724118670)) (node (lf 99135754527527676485877768) (lf 9150539916047970631720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 109412288176133265261412394) (lf 122604673794056) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12282159239) (lf 3195253) (lf 8781442903887011250214) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 819738702581776408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206729) (lf 1008922871206674476) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 1044957720505810986) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 56628540153895) (lf 92369915838504) (lf 9445795908718429044778) (lf 56628540153895)) (node (lf 32439015923739) (lf 864777994169057310) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187708924056) (lf 927841586313281590) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17248985325) (lf 1071984269629177960) (lf 17248985325) (lf 17248985325))) (node (node (lf 90067113590792198824411146) (lf 878307492936286266) (lf 8707718987882426777656) (lf 90067113590792198824411146)) (node (lf 70922862583865) (lf 86869875228702) (lf 70922862583865) (lf 70922862583865)) (node (lf 7852597349) (lf 927851479636213832) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 7231979435594699227144) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 738668408241160206) (lf 548871)) (node (lf 59927477723173) (lf 954868685058244672) (lf 1044942872669356092) (lf 59927477723173)) (node (lf 140750441873584) (lf 783718701655769128) (lf 140750441873584) (lf 140750441873584)) (node (lf 7449944167) (lf 1117002667207360584) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892968591) (lf 3424599) (lf 8781442902787499622436) (lf 13892968591)) (node (lf 11216124835161333661736) (lf 8264852997332330070040) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15772278987) (lf 864791188308672556) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 1062972117136277518) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959676955) (lf 3506559) (lf 792726996932493354) (lf 3959676955)) (node (lf 35737953558569) (lf 900803493458673688) (lf 35737953558569) (lf 35737953558569)) (node (lf 778329) (lf 7600923345159537033262) (lf 778329) (lf 778329)) (node (lf 16712130803) (lf 1062965522348212272) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174565) (lf 107214866432044) (lf 1062946276330930224) (lf 31338833174565)) (node (lf 35738356244527) (lf 8264961087021922041886) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 900822188511789114) (lf 6510321749) (lf 6510321749)) (node (lf 70926620958785) (lf 6272631650169745866760) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3506487) (lf 1062927584633257998) (lf 1105927)) (node (lf 34637770743823) (lf 109964249923656) (lf 1153052355081388092) (lf 34637770743823)) (node (lf 125358554259650) (lf 9150422822457658785832) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642341) (lf 954876378217087054) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3422724115) (lf 3195235) (lf 1044925280483246116) (lf 3422724115)) (node (lf 16308986035) (lf 756688308737998872) (lf 16308986035) (lf 16308986035)) (node (lf 100948774286038799349235726) (lf 1116994970222805036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946257) (lf 1044957720103157796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552459918) (lf 1008913529116033048) (lf 9445561721537805353002) (lf 999903581552459918)) (node (lf 12416639145) (lf 9150512885654113337368) (lf 12416639145) (lf 12416639145)) (node (lf 1827015) (lf 9150539919346505515054) (lf 1827015) (lf 1827015)) (node (lf 113643749955257345633878072) (lf 1153037515432656952) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57728186064937) (lf 136352529055788) (lf 8781587024572645507120) (lf 57728186064937)) (node (lf 69823216672815) (lf 8265006123018195828766) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752589668568) (lf 900825483691229248) (lf 140752589668568) (lf 140752589668568)) (node (lf 3449251) (lf 765686707470549000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3375425) (lf 7674638249566820237332) (lf 1122313)) (node (lf 131404458762415) (lf 1008919579315667022) (lf 9445804930211334963268) (lf 131404458762415)) (node (lf 57729796874311) (lf 900812292907139112) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835670185) (lf 123153758945376) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3162479) (lf 8707908128071660404772) (lf 1237015)) (node (lf 134152365310100) (lf 783709903146827800) (lf 134152365310100) (lf 134152365310100)) (node (lf 53331750412361) (lf 109959619084332) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 950357389318963242) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400995) (lf 89620801486878) (lf 8707746001783609655338) (lf 1400995)) (node (lf 136902151184553) (lf 7084306415907579953182) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973286937) (lf 8265006136212335362102) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 140746079068220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128105521160357) (lf 1116988376039227438) (lf 8707718984583891894322) (lf 128105521160357)) (node (lf 864796144299327662) (lf 86869874933790) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1990887) (lf 9150512907644345892928) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 828737102253850632) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490266249) (lf 3457357) (lf 6789167521225479897124) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 123153758814243) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 1008898683964227624) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 936823495659749384) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301641) (lf 3252619) (lf 8707691956389057855526) (lf 31337759301641)) (node (lf 135802505339063) (lf 7379535382582227583000) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 123152819290156) (lf 1745107) (lf 1745107)) (node (lf 1675405039932162148) (lf 1062972119015325738) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 88859811120682653817520134) (lf 878301994170105896) (lf 801737494722134064) (lf 88859811120682653817520134)) (node (lf 105015911211163) (lf 954849988058644510) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 1008906379606097974) (lf 1007709) (lf 1007709)) (node (lf 17181868268) (lf 1153051261945249900) (lf 17181868268) (lf 17181868268))) (node (node (lf 90068884532267569981440010) (lf 927848738104918074) (lf 8560226100085774745656) (lf 90068884532267569981440010)) (node (lf 70922862567481) (lf 837761893560320040) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693637) (lf 1117002666804346952) (lf 7315693637) (lf 7315693637)) (node (lf 3293473) (lf 7674728314962298044424) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 747675607495917582) (lf 77978150488493595035746308)) (node (lf 34637904994347) (lf 105560632983587) (lf 1044949469739221052) (lf 34637904994347)) (node (lf 1614019) (lf 7084369471799921393704) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1117005965339246668) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171593) (lf 3391835) (lf 828752495416639524) (lf 1171593)) (node (lf 12953460905) (lf 756688303235072024) (lf 12953460905) (lf 12953460905)) (node (lf 59928820162629) (lf 954863182198259756) (lf 59928820162629) (lf 59928820162629)) (node (lf 110621361578709332567834670) (lf 1153044110086504468) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671579283) (lf 89620398571544) (lf 8560081977201117233194) (lf 10671579283)) (node (lf 66524279136297) (lf 900803495874592792) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 9150449847353957941294) (lf 974919) (lf 974919)) (node (lf 1117028513516142774) (lf 1004407182454145074) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 26940786663433) (lf 109964249595948) (lf 7231979457584931782704) (lf 26940786663433)) (node (lf 35738356211743) (lf 7084387480700872769566) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 102263037722682) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 7231862342004387381256) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3227961) (lf 8560226076996030562318) (lf 2617368583)) (node (lf 61027123585063) (lf 109964250038344) (lf 9445615775728450175038) (lf 61027123585063)) (node (lf 4899528711) (lf 7600923341861002149928) (lf 4899528711) (lf 4899528711)) (node (lf 66527500509225) (lf 9150593980134220103758) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7231979450987862016036) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 864774695634173976) (lf 12416606357) (lf 12416606357)) (node (lf 131405666967695) (lf 927847081589604396) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 1153044111160246308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6509813785) (lf 89620399243288) (lf 1044928579018129450) (lf 6509813785)) (node (lf 106115288719513) (lf 9150539907251877609496) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630359) (lf 1008901982499110958) (lf 1630359) (lf 1630359)) (node (lf 136905775456441) (lf 116012436029500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101716168335525) (lf 878301994572759086) (lf 8781695110963702595632) (lf 101716168335525)) (node (lf 96114251527134608856891438) (lf 900806791993557022) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876645) (lf 900825486107148352) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 8560054936911655288840) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3227973) (lf 855765297222090772) (lf 9740205152082650513412)) (node (lf 131403384971431) (lf 113262784921678) (lf 8781713142954398154832) (lf 131403384971431)) (node (lf 44535120437257) (lf 1116985074618302504) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 1004380791356112904) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893331) (lf 3375473) (lf 9445795905419894161444) (lf 10268893331)) (node (lf 31339772796967) (lf 783709905562746904) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 7516815404) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991998988336) (lf 122606955495466) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10773348923201055662114) (lf 1008895937332641822) (lf 9002947950159027896362) (lf 10773348923201055662114)) (node (lf 1531963) (lf 7822176178857304195102) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8265042165009354391606) (lf 16711885013) (lf 16711885013)) (node (lf 2056435) (lf 1044957721847988286) (lf 2056435) (lf 2056435))) (node (node (lf 6789194545579406164104) (lf 878304194132918326) (lf 855785088431390776) (lf 6789194545579406164104)) (node (lf 860289795624386718) (lf 8265096195010743402526) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925315) (lf 9150539929242110165056) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9002839845076273135624) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171471) (lf 3440975) (lf 7674611236765148987428) (lf 1171471)) (node (lf 62125695688749) (lf 136350381572208) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668971721) (lf 819750793317302316) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 1153044109281198088) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410057) (lf 3449251) (lf 1044926379994873894) (lf 3825410057)) (node (lf 105015642841239) (lf 8264979098121896673304) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 8456634412) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 1153037514493132842) (lf 16712114419) (lf 16712114419))) (node (node (lf 127005338443943) (lf 107213658619944) (lf 7010591507102250238000) (lf 127005338443943)) (node (lf 1126004372998078634) (lf 86869874671646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 7379562422871689527354) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186097745982) (lf 639585917903945736) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128654538793122) (lf 1008908577555374138) (lf 8707908139066776682552) (lf 128654538793122)) (node (lf 4362543153) (lf 927833887449907240) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 927851481917931592) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 8560226073697495678984) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 8707628892800135020558) (lf 1597587)) (node (lf 26941189316623) (lf 1116999922857476160) (lf 1153035862406725692) (lf 26941189316623)) (node (lf 46734412161093) (lf 9150404808059149271080) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1117009263874179148) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026924169) (lf 3318163) (lf 8560118002699601379364) (lf 14026924169)) (node (lf 11289668611578869858322) (lf 7084306412609045069848) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12249124497688531386436) (lf 100064014286892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407344877774) (lf 950356289404665892) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1261716) (lf 864780748853870616) (lf 9445525692740786323498) (lf 1261716)) (node (lf 66524816023577) (lf 954846689524023320) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777875) (lf 900815591442022446) (lf 1777875) (lf 1777875)) (node (lf 70926621122665) (lf 122607895019576) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 57727112241161) (lf 113262784528428) (lf 9002866888664269963312) (lf 57727112241161)) (node (lf 69823350956063) (lf 8264979101420431556638) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 954865383100809274) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 6494001586253917896712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3195197) (lf 738671706776043540) (lf 9597689991)) (node (lf 97318524510375) (lf 123156241842252) (lf 9445795919713545322558) (lf 97318524510375)) (node (lf 13893181639) (lf 9150449844055423057960) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 1117005965742243918) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1243039678052057092) (lf 3260777) (lf 7674728330355460833316) (lf 1243039678052057092)) (node (lf 16443138197) (lf 954846689523761176) (lf 16443138197) (lf 16443138197)) (node (lf 8191291231262545068174) (lf 1116998268757737516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084186217) (lf 1004403883113906214) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 158336117375000) (lf 107212987269150) (lf 1153014971685634090) (lf 158336117375000)) (node (lf 136901614297241) (lf 1008889887871205400) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 7084387493895012302902) (lf 6510288981) (lf 6510288981)) (node (lf 141303956185273) (lf 127558314950716) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 97318121824393) (lf 95668450983982) (lf 9445795912016963928112) (lf 97318121824393)) (node (lf 106115691372719) (lf 900806794409476126) (lf 106115691372719) (lf 106115691372719)) (node (lf 942187) (lf 954868679756578880) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 792708305234821128) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268778631) (lf 3293511) (lf 7674728321559367811092) (lf 10268778631)) (node (lf 105015105872015) (lf 116561319690324) (lf 9003074085033454960744) (lf 105015105872015)) (node (lf 57729796874249) (lf 9150512894450206359592) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1004396184519131144) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 3482023) (lf 6789194543922755797030) (lf 10671546515)) (node (lf 34638307680295) (lf 819738700165857304) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396716473473078755400) (lf 1008919572671741996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8255348851) (lf 950373881993625642) (lf 8255348851) (lf 8255348851))) (node (node (lf 15369314469) (lf 86868935335966) (lf 9003056036550084984874) (lf 15369314469)) (node (lf 33539064487963) (lf 756691607272882206) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272217) (lf 100063074943030) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 1153044112905076798) (lf 16846250171) (lf 16846250171))) (node (node (lf 8560118009301034107016) (lf 100066497790006) (lf 1071957873766400056) (lf 8560118009301034107016)) (node (lf 4362592317) (lf 1008893185466564638) (lf 4362592317) (lf 4362592317)) (node (lf 1597603) (lf 1008911878103760960) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 1044909887320457224) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9961593105864873598986) (lf 3244369) (lf 9445498667844487168036) (lf 9961593105864873598986)) (node (lf 62125695672361) (lf 136352529105016) (lf 62125695672361) (lf 62125695672361)) (node (lf 8560226109437932765320) (lf 95662612267052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722662989) (lf 1004396184921784334) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 119309428007049) (lf 3187075) (lf 8560145025396877279270) (lf 119309428007049)) (node (lf 135802505322663) (lf 7379562404179991855128) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 8264961095818015064110) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2040053) (lf 116010288382000) (lf 2040053) (lf 2040053))) (node (node (lf 127005338427527) (lf 1116985077504344104) (lf 8707691961886615994416) (lf 127005338427527)) (node (lf 35738222026797) (lf 7600842271570151194654) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826971) (lf 864793390553235514) (lf 1826971) (lf 1826971)) (node (lf 70927023808625) (lf 8781289765007005958152) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 33538393350187) (lf 107214866989114) (lf 882809985133166652) (lf 33538393350187)) (node (lf 106115691389105) (lf 1116985074618040360) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 954873079682203720) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 9445669789237164769288) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 6272631653468280750094) (lf 548869)) (node (lf 33538393350181) (lf 105564055633984) (lf 1098982770468175932) (lf 33538393350181)) (node (lf 1153027620231119024) (lf 7379481348182792060968) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 1008916276150272072) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706439) (lf 3539285) (lf 7674638258362913259556) (lf 13892706439)) (node (lf 11216124826914795126824) (lf 7379409281792660979736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302231115) (lf 1116988373152940076) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1004407180038225934) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850667656) (lf 3408255) (lf 8781695105466144456742) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 864774698855563288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 972894631594852500) (lf 837765195719196718) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 1044951123838697520) (lf 8523817079) (lf 8523817079))) (node (node (lf 8486322024707295297670) (lf 102258474057763) (lf 882802288551755824) (lf 8486322024707295297670)) (node (lf 173727132655660) (lf 7084369466302363254814) (lf 173727132655660) (lf 173727132655660)) (node (lf 1663131) (lf 8265042167208377647162) (lf 1663131) (lf 1663131)) (node (lf 70927023611969) (lf 7674512142180183867400) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 882783596854083598) (lf 2483200005)) (node (lf 34637770743847) (lf 1008916278633300040) (lf 1071986461069115452) (lf 34637770743847)) (node (lf 116561655931074) (lf 7822257249148155150376) (lf 116561655931074) (lf 116561655931074)) (node (lf 9076870068535266164902) (lf 136347495825484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027202697) (lf 3490145) (lf 855774093315112996) (lf 14027202697)) (node (lf 12282388627) (lf 8264898033328603856920) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 954865381221548076) (lf 61028331806735) (lf 61028331806735)) (node (lf 1076488969238724782) (lf 1004407181514620964) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 105014031999119) (lf 927848735823216664) (lf 8707691958588081111082) (lf 105014031999119)) (node (lf 11511308765289750265880) (lf 7822347312344609701912) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728711) (lf 8265069182209072152622) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950812216) (lf 1062965522885083192) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57728185999397) (lf 10939662380) (lf 9445615768031868780592) (lf 57728185999397)) (node (lf 69823216705583) (lf 864777994974527518) (lf 69823216705583) (lf 69823216705583)) (node (lf 106390194929471084095537232) (lf 1116994970223247418) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3211583) (lf 6789194534027151147028) (lf 11208417415)) (node (lf 97318524477583) (lf 13087260748) (lf 8707908145663846449220) (lf 97318524477583)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 116556689178708) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253525) (lf 3195245) (lf 8781587017975575740452) (lf 1253525)) (node (lf 101167016476820) (lf 6862972505321892069400) (lf 101167016476820) (lf 101167016476820)) (node (lf 44535523156041) (lf 1008916274136809516) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 1153044111294464038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 417827) (lf 878307491057238046) (lf 9445588743135569625130) (lf 417827)) (node (lf 16711622825) (lf 6420223629252828135454) (lf 16711622825) (lf 16711622825)) (node (lf 8120967257) (lf 864791189114060854) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812229816) (lf 130856849883196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97318121808009) (lf 1008913530592428078) (lf 1062947375842558002) (lf 97318121808009)) (node (lf 105015911243935) (lf 1008893184392658974) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876163) (lf 7822347334334842257472) (lf 1876163) (lf 1876163)) (node (lf 3260687) (lf 8781442887394336833544) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261111943) (lf 3375437) (lf 7674593222366639472676) (lf 110512261111943)) (node (lf 8781442908838841073806) (lf 123158389456992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135754527527676485861384) (lf 954855488435683368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 1004407179635572744) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 3277173) (lf 828753594928267302) (lf 1253401)) (node (lf 105015777091763) (lf 9150404799263056248856) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159329751240) (lf 116555749425196) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007157) (lf 1062942977796235306) (lf 2007157) (lf 2007157))) (node (node (lf 88858040197222780681601030) (lf 107213658357800) (lf 9445804915917683802154) (lf 88858040197222780681601030)) (node (lf 94905178124558541550600218) (lf 900806791724892190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778333) (lf 8265096208204882935862) (lf 778333) (lf 778333)) (node (lf 17181917428) (lf 1153049056546455635) (lf 17181917428) (lf 17181917428))) (node (node (lf 90068884532267570048622626) (lf 900822190994817082) (lf 8781505964177399201848) (lf 90068884532267570048622626)) (node (lf 4362592305) (lf 1116979577463177246) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 954873077803089992) (lf 7047258181) (lf 7047258181)) (node (lf 3211553) (lf 7674701293364533772296) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 7674584203072756809742) (lf 155659)) (node (lf 11068532859376786292772) (lf 954870336271843392) (lf 1062957271447273532) (lf 11068532859376786292772)) (node (lf 565315) (lf 9150368779262130241576) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 954876376337989708) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 3473751) (lf 9002803831672416895012) (lf 96217938911367)) (node (lf 106114751783081) (lf 711652311524687896) (lf 106114751783081) (lf 106114751783081)) (node (lf 128656686538946) (lf 900819985864507436) (lf 128656686538946) (lf 128656686538946)) (node (lf 69826572574767) (lf 1071979316391034894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 3539327) (lf 7010555475006696325162) (lf 1302683)) (node (lf 35737953558553) (lf 7600959361861928157208) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 7822284274044454305838) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 1062972119417978928) (lf 16712130791) (lf 16712130791))) (node (node (lf 22542605918217) (lf 105564055535660) (lf 1071953475719888944) (lf 22542605918217)) (node (lf 35738356244511) (lf 819742001116659742) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 927843783054819386) (lf 6510321741) (lf 6510321741)) (node (lf 70926084087873) (lf 6493992579054663139336) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1071934784022216718) (lf 1006706695)) (node (lf 61027123585067) (lf 1117002669690388552) (lf 1153055653616320572) (lf 61027123585067)) (node (lf 1630279) (lf 837761898123837480) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 9150539936938691559502) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3228003) (lf 1062939679261163556) (lf 10134659219)) (node (lf 16308920467) (lf 783709901133545496) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 102263037575212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946225) (lf 1062965521542905892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999903581552427150) (lf 89620399128600) (lf 855777391849996330) (lf 999903581552427150)) (node (lf 12416639129) (lf 927825094578389016) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 954858786970566702) (lf 2023647) (lf 2023647)) (node (lf 136905775554793) (lf 1153044112502423608) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727649128457) (lf 10939777068) (lf 9002947953457562779696) (lf 57727649128457)) (node (lf 69823216672799) (lf 864777997390446622) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589668560) (lf 7600959383852160712768) (lf 140752589668560) (lf 140752589668560)) (node (lf 3482023) (lf 7010528434717234380808) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 8781442893991406600212) (lf 40134926082057)) (node (lf 131403519221903) (lf 113260637323342) (lf 8707908152260916215888) (lf 131403519221903)) (node (lf 44535120453641) (lf 927833887450169384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 1117015861346893920) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080579607) (lf 3211631) (lf 8781695104366632828964) (lf 2080579607)) (node (lf 134152767963284) (lf 7600842268271616311320) (lf 134152767963284) (lf 134152767963284)) (node (lf 62127843434569) (lf 113254932774956) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926083956785) (lf 950360687853895722) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1466531) (lf 107212987531294) (lf 8560226092389193351210) (lf 1466531)) (node (lf 136902151184537) (lf 7379454321087469649950) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901657) (lf 864791191529979958) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 140752454680636) (lf 2056315) (lf 2056315))) (node (node (lf 128104447385737) (lf 1116999921649516590) (lf 9445588747533616136242) (lf 128104447385737)) (node (lf 864796144299327646) (lf 7822347315643144585246) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 927847084810944576) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 7674674271766769500168) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261243017) (lf 3490125) (lf 765702100633337892) (lf 110512261243017)) (node (lf 1450033) (lf 123156242088032) (lf 1450033) (lf 1450033)) (node (lf 128107132035269) (lf 1116985074618597416) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 1004417075240370184) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677893641) (lf 3375481) (lf 855775192826740774) (lf 1677893641)) (node (lf 101717107859607) (lf 837753098675372056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707)) (node (lf 13724918087124272316500) (lf 1071972721200316458) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811120685952352403462) (lf 864783498371137576) (lf 8707664940288851722288) (lf 88859811120685952352403462)) (node (lf 138001528610987) (lf 1008893184392396830) (lf 138001528610987) (lf 138001528610987)) (node (lf 778315) (lf 1008906380545622070) (lf 778315) (lf 778315)) (node (lf 70927023726655) (lf 1153052361456877678) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 129205167055019) (lf 954870335869190202) (lf 8707800052675719594040) (lf 129205167055019)) (node (lf 4362575921) (lf 864783491727196200) (lf 4362575921) (lf 4362575921)) (node (lf 7315693605) (lf 109959619117128) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 8560172030501967134728) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 6789167509130851991566) (lf 1204359)) (node (lf 26941189349391) (lf 105564055928896) (lf 1062963868517138492) (lf 26941189349391)) (node (lf 1630403) (lf 7822239234749645635624) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 113258154016844) (lf 6912794663) (lf 6912794663))) (node (node (lf 1450127) (lf 3440987) (lf 7010591500505180471332) (lf 1450127)) (node (lf 105564995961000) (lf 6420223625954293252120) (lf 105564995961000) (lf 105564995961000)) (node (lf 59929625468997) (lf 1008906378532012076) (lf 59929625468997) (lf 59929625468997)) (node (lf 110620845065368920025317422) (lf 1004393987374891044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12550660251) (lf 107212584615960) (lf 8707655929791062081578) (lf 12550660251)) (node (lf 66524279136281) (lf 9150485864056349065240) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 864786794422992942) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 1044932977064828978) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128487) (lf 10939367468) (lf 8560145030894435418160) (lf 57727649128487)) (node (lf 69823350956087) (lf 7379535385880762466334) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 7822347331036307374138) (lf 1040479) (lf 1040479)) (node (lf 141303956119745) (lf 7674584199774221926408) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 9445669792535699652622) (lf 4764852231)) (node (lf 61026049777679) (lf 113262784528460) (lf 8560226103384309628990) (lf 61026049777679)) (node (lf 6912860231) (lf 7822284270745919422504) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487820872) (lf 1008919574685155406) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1220629) (lf 3178857) (lf 7674701308757696561188) (lf 1220629)) (node (lf 16443187379) (lf 900803493190008856) (lf 16443187379) (lf 16443187379)) (node (lf 131405532717255) (lf 954868679756480556) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084202577) (lf 950352991003951142) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6510092319) (lf 107212585287704) (lf 1062942977796046890) (lf 6510092319)) (node (lf 136902151184567) (lf 954846692342661144) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023575) (lf 1116988373153480750) (lf 2023575) (lf 2023575)) (node (lf 141303956283625) (lf 122609505796156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 92919941079177) (lf 837765199141748782) (lf 9445777897618454413360) (lf 92919941079177)) (node (lf 106115691405495) (lf 7600959365160463040542) (lf 106115691405495) (lf 106115691405495)) (node (lf 942181) (lf 9150485886046581620800) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8707628889501600137224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 936830091722719252) (lf 79791760605869319544422404)) (node (lf 105015105904783) (lf 1008922875703066708) (lf 9445795929609149972560) (lf 105015105904783)) (node (lf 57730333745221) (lf 92367433072680) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129196200) (lf 1004392885984198664) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10671562903) (lf 3408241) (lf 765703200144965670) (lf 10671562903)) (node (lf 34638441930791) (lf 783709906502271000) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 136347495530540) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991730552880) (lf 950363986388828202) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 88255274378863047984037892) (lf 1008913529518686238) (lf 9445669807928862441514) (lf 88255274378863047984037892)) (node (lf 34638710399027) (lf 8264898036627138740254) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368537) (lf 900819988549009462) (lf 14564368537) (lf 14564368537)) (node (lf 2056427) (lf 1062972120357503038) (lf 2056427) (lf 2056427))) (node (node (lf 8560118009301034123428) (lf 878307492667850806) (lf 936849882932019256) (lf 8560118009301034123428)) (node (lf 1581121) (lf 954849989938020382) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 954868682575216704) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 855758700152324104) (lf 3490073) (lf 3490073)))) (node (node (node (lf 43433863667727) (lf 3457359) (lf 8560054952304818077732) (lf 43433863667727)) (node (lf 62125695688745) (lf 136352529055856) (lf 62125695688745) (lf 62125695688745)) (node (lf 128107668906121) (lf 837765192095219756) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 1004392886386851854) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252196339615170568) (lf 3473785) (lf 1062940778772791334) (lf 84628054252196339615170568)) (node (lf 135802505322675) (lf 837753101091291160) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327672045589) (lf 136347898544172) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007283) (lf 1153044111562899498) (lf 2007283) (lf 2007283))) (node (node (lf 100616656707719) (lf 1008898686447255592) (lf 7231952435987167510576) (lf 100616656707719)) (node (lf 1126004372998078618) (lf 6715398556030482104350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007643) (lf 864793388137316410) (lf 1007643) (lf 1007643)) (node (lf 115457138711701987074490430) (lf 7010402333927667777544) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128655344099490) (lf 1008913531397734458) (lf 9445777902016500924472) (lf 128655344099490)) (node (lf 8657575993) (lf 954855485616783400) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 9150512912042392404040) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 8707800026287440527368) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 106663500726406) (lf 3162419) (lf 792711603769704462) (lf 106663500726406)) (node (lf 61026184060967) (lf 105564056043584) (lf 1062977062656868412) (lf 61026184060967)) (node (lf 55531042086981) (lf 819747499614322728) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 116556688949324) (lf 15638257831) (lf 15638257831))) (node (node (lf 14027202703) (lf 3375457) (lf 8707691955289546227748) (lf 14027202703)) (node (lf 11289920815357227327522) (lf 7379454317788934766616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12249124504285802504266) (lf 864793387331960876) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131407344877742) (lf 1004399484933111844) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1302559) (lf 878307490654584856) (lf 8707664936990316838954) (lf 1302559)) (node (lf 66524279021593) (lf 1008889885857775640) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827033) (lf 1008901980485681198) (lf 1827033) (lf 1827033)) (node (lf 70926621122617) (lf 950363987328352312) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31339370061861) (lf 116559171977260) (lf 9445588746434104508464) (lf 31339370061861)) (node (lf 34638576148527) (lf 837756399626174494) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 954865384040333370) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 6789149491433807593480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 6494019607249497178132) (lf 10134560903)) (node (lf 105015240155307) (lf 123158389325900) (lf 9445804926912800079934) (lf 105015240155307)) (node (lf 15503794375) (lf 864783495888109608) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 1008922872280514644) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268876947) (lf 3309929) (lf 8560172045895129923620) (lf 10268876947)) (node (lf 12416491669) (lf 1008889885857513496) (lf 12416491669) (lf 12416491669)) (node (lf 8781650092566125297806) (lf 105561572507692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 122606687060006) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1335331) (lf 878297595452440606) (lf 7231979454286396899370) (lf 1335331)) (node (lf 12953526441) (lf 1116976278525575192) (lf 12953526441) (lf 12953526441)) (node (lf 5973385289) (lf 8264979114614571089974) (lf 5973385289) (lf 5973385289)) (node (lf 141303956054201) (lf 129749620514876) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 128104984289447) (lf 107214061273134) (lf 9445804919216218685488) (lf 128104984289447)) (node (lf 106115691372703) (lf 9150485867354883948574) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 1008911876090331200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7010555456314998652936) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11342520455) (lf 3375433) (lf 6494001601647080685604) (lf 11342520455)) (node (lf 131404458746023) (lf 1117009268907638868) (lf 9445795942803289505896) (lf 131404458746023)) (node (lf 57730333745161) (lf 927833890671411240) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 1004399483054063624) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 3506545) (lf 792724797909237798) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 7600878297068635340824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573321) (lf 113257214492716) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 1004417077522071594) (lf 7852679219) (lf 7852679219))) (node (node (lf 125355601207458) (lf 107212987826206) (lf 9445777894319919530026) (lf 125355601207458)) (node (lf 33539064422427) (lf 783713199668428830) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885001) (lf 1116992771199696950) (lf 16711885001) (lf 16711885001)) (node (lf 17249034485) (lf 1153037517043269712) (lf 17249034485) (lf 17249034485))) (node (node (lf 1400875) (lf 107214598438966) (lf 1098979471933276216) (lf 1400875)) (node (lf 70922862583869) (lf 9150593953745941037086) (lf 70922862583869) (lf 70922862583869)) (node (lf 8929278100447367282850) (lf 1116998268758130752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 1062924286098374664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9961593105864873598982) (lf 3375445) (lf 6789194542823244169252) (lf 9961593105864873598982)) (node (lf 62126769446957) (lf 6198817661073102192664) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262138234951729288) (lf 927837185984806956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722662957) (lf 1004399483456716814) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 828746454143238280) (lf 3219847) (lf 7674728331454972461094) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 864774696439644184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 819750798149206062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 122607358148656) (lf 16712114405) (lf 16712114405))) (node (node (lf 6715398561535624495238) (lf 1116999921246863400) (lf 8781478938181588418608) (lf 6715398561535624495238)) (node (lf 1423172670715281452) (lf 8264925058224903012382) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 9150449853951027707962) (lf 1728715) (lf 1728715)) (node (lf 70927023808609) (lf 6272559592575707807752) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 59926672416811) (lf 900825483422728227) (lf 936853181466918972) (lf 59926672416811)) (node (lf 141300197744825) (lf 92367432810536) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 9150539933640156676168) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 8707908112678497615880) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p38599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d234cc1b3029205140a38fb31f9608f40af85c10b86060415286989a5b05241aa87b51f661f3e11e81f08f6b0d647ed4699847a07ca192d2c9024e06cc95f8fed0f6a3fec9608fcf0292057c2fe8ff50e421a641928fda88af3f2c36f84570dde207c379c8fd11c50c967c384f90be23f3c1ec86f311ca1e7c419926d06491a663018ff70b82049c0d992c11f9e0524168818503020114108823d1ef23ecc7ed8073040a0f6434c83808f6b049c0d987ad8292181c0af4127824e3f6a22bc0ad05390b6611387b51f65049e0938fe705b23fec3d6835708ad1eb63d687cf1f65215e08983768f9f3e949608fcf024e3f9c16b82d91ff6181c0a192c91f0e05240af818903920aec7fa8fcb0c2202b414e88210f3e1ff40b487b5842208d495647ada5823f3c0938fe71f4a0b5c16c8ffb0c0e050c9648f870292089c1ac815f0312072415d8ff51f961844056816925a20a7234cc1e525a620ea093c2d91ff61a647ed8ff7024e3ecc102865f1f4a050c9648f8725823f3c15d8fcb015a0b541ad829d10461e8440581eba57a07aa093c2d91ff6181c7d292c925823f3c0a4823f02be06240e482bb1fea3f2c16a8f871f9602b430881431cd639bc0fa81f10baa19dc339835506da3fe414e88210f3e1ff40b48483046e00b47bc801f016a14d409384bb01251a667ed82d91ff6181c0a486991f66057c0c482d91ff6052430382bb1f960d6c7d2814325823f3c16a92c91f0e02b414e88210f3e1ff40af81c91fea184404b92b08dbb207c47e88308d3319b411f81f488af0aec7e542d99f4a05243e782d91fea072496a42d9a5823f3c0cd86110e4217949648f8725ba18f422392e10de6238c3ce87fb25823f3c39085e525923e1c0cd861125ba18f422392e10de6239c3d188570c720b6c16c82d7092e115c7f64497882a18242144457a5923e1c22392e125823f3c0cd87210bca3f9c3738e6d1cd239ac207841b0052115c22484250a36222444687b50f5a227c43a89090a1634b434c8ff7092e1a0435e85a71ffa1e446724699919a22ac30885e5028639b430186850cb6199c33685bf1ff23ecc7f986dd0d624a9c3b98699090e12b2696d2c11f9e066c3088c6519d205743408ff70d0a199c3368fb31fe64a9c696824b1ef14b8627a84f91fda4b7e20a860908554b769608fcf0e4217949648f8711721e7c47286f325b713d427c8fed25971054304842c917b19b40fb47cf9f4a4b247c392c11f9e1f3c0c481c91fea1794390861125b613d427c8fed082a182421584470c7a22f43d1883725954b6e7d292c90f9e07247fa92c11f9e1c842f28189259620cc96cc79f11ca1bca965d2cb1f9d1f3e9648f8725823f3c95f8fed0be213e496b8ff50e424b6437947a78f4e1f3a96cc19b0c22050c47188e50f3a1e7c3fd883302d20c8c10883d7052d4b5e0a492d58bfa057a969c8fd100d4b2e9368326a59305249648ff70c06057c0e482b9058a3fd47e58ffb0bca4b2a968c7fd259b23fc41052c9a5823f3c0a482b9058a3f6c7e58ffb028e1b7c2f592cb02be17042e185fd1fea1c8437688e30f3a1fec40f92c91f4a4b3414f835506b64b3e0fb8fb2a59b0b441698181048a3f9a964c14703360b5496452cb8dbe051c9608fcf031206cc0e48fa51fea0b5439086ed11c61e743fd881f2593120c963c00b05414b162a9850890ab23b442a52c3847e07c2960c1c5257e3fb40a4815f057e0acc16085c30bc23e1c7e58ffb1fb602b427c81470dbe1bc4471879d103e0a8c1aa835b06ae3ecc7f3823f03e54afe0a4860902bd4af603992bb812e3de295cc2c11ff54ade47687f2a56b17bc013815aa56719dc0fb52b1a54e3de2957c7a1115e16fa956cff9255719cc0fa52a98aa216aa953c145006a08a40b547db920a1f6a952c6190c9d2a6618d8311063a2a6256cc315063e2b62951c4d50c5e493a950c0310c2205aa7f5cbfd0c66332a7dcc1db03aa17f43274f7d867e10327bbc66d03f13dce7bb8f731efa08b47dc4f73847208bc7b94f779f5e3ddc1188fea8f6307f41ad8c768cb319645a78bbf0c622ef23d7c8f711f21ebc3d888650fae119428b80f6a53f23dc94ec8dd10c94a6e7d28fc104263eca94cc59b0ab213942d5408381064a527f9d29904563fe42298ff2a5333ecc2298fb08cb319645ad862f16b11966319863517c5195e32c85c10cad4a5e0cb818b1f314a560878128a5071674941529388e211a429c52918cea07d2947d28f0d9a1b1c8fa528fa2f61afc8be475d86f61d743ad85de890718440b6447d8906148423e528d882a140c302842ca51719c4337858aa513044400f52878ac2041a942c8a10c832404440463f8c8216cc31f449b890e126a43cc7b110f14a0e21e84c0a5031d643b5527f9f3a3eec0cd8fc28d4b19cc0fc46a38d4a172c351527d867a21ee2b1810689bb1f8c454890c821307c40fa81130cea19dc2c540ff8212149407f437588aa108426e885311fe21ea1b9c3750b120dca93dc65f0d0549e614a815ea4ef09840c352758bf2193a939c5cb0b821a12938c11702552ec62a783170e4d2a4635986ad243d159e2b38bb11bb604d4584456795222f7c0998b3a8a1b13ac286856709fd49be087812a952304e409b8a90a4db3e1c0788fcea4d73fe47fb86af1f8149a60a2822f06b2079a933c14102ad) (ReplayFast.packedGroup 6 0x6247e083e9106207a400489a99352059a418c1271f823f3c1f482af11d23e94006929b1f6605140c4880710121e743cf88310ffa0c840b38009258e3f2c15c926c855f0524474812703b617f47d286151ff2182c7e78e6b1cde0b547e592e1003a0abc059928b0bbd4bb63ce883b070d4b86006812725363f3c47481db0b723e9430a8ff902920b547e58fdb25da0d5416b8fe705a23ecc0a280050562174c970879d100e07a40398f7904c64ae2970cfcf1fb620ec97052ed824e3f04973c3e9001a3ecc0a2800503ce201c3ce883b07014b860938fc107d200141c352d99ff2098c7bc47a386aa1e8a963c00d024e4a6c7d28fb3028a001447481890b7216ec30881e91fea202440581cd0f3e1e847e787fd10460b549638166a55b241447748c78cc23fe23d8c5d30d3d101e0068fb3024e3f041598fdb0f623f2a006c1271f8200347e784070bd70fa47ed4407880e3f9c2f58fa504a200140938fc102924c0c0f881f50ce63fe465d8c85076e08949808f788bd7101c7f3800d1f9e00144748189024e3f040a492ad05aa3f2c1b582bb25ce3fec0f881f704b2196c3368ff724d617ac46352ad8286101c7f3800d1f9e00144748189024e3f04956821104b2095c7bc87cb0ff61e7440b883b050a4b8493552ad880e3f9c00281271f8205240f881f50ce63fe410f8c79076e31d2203c00d1f9e23a40c481271f820524976879d0ff6101c7d2814304360b5c98381690c2a4ab2203c407000a23a40938fc102924c0c64c92d902e24be2981c8e903723fd40938fc102921b0435a8ff71ff219b412a81f4a5b332140b88c98880f23a40dc8ff5071205740068fcf000a049c7e082d31f960aec7ed8ffb0e424b647fb86c1197633cc3c98406a603094c02281f50b96061a97cc22325594bb641d8817000a23a40c481271f824b8497686731ff249ac1118284a5db20ec002814925b607da970c1490cda07dc00292db86aa0e047ed52b98c321a7a3e5c211260e00d47f387cb02d526a63fd88c591fa205c141400d918a19cc00648c591d206d47d28143039a3fd400281271f823fe435a82c105663fec7e585e50dbe00343368ff713522312006c00d06aa05240fb400da5b600343d148b191da20fa3d1c8e9036a3e940a182c1057e3fec7c386df015a0a8a006c8e9031206d47d281cd1fea1844410879f0ffa207c0938fc10292003410f92ac801b4ae447481b51f4a20843cf87fd028606240e68ff50c2205ac006881f104a1e8c45881490bca1b7c2df865b03e9207e0a1821102d205ac16e80351fce095c7bc4005824e3f0497688e90312049c7e081491fb607f41058fb31fee19b40fb81f506aa08440028ffb058a0b0415d8f871f9e3f2c1f48147015a4b847d281b904a209547fa8fe71ff20b4c35a829d103e1e7440b828aa5c3051c10888e903120b5414e88210f3e1ff498381691fce1f2e30a82591ff100167ed81271f82082c7fb81fd1f6619b40a481f706aa07d41088e6b25f23fb400288e925b23f3c0da81cd05660afc7d2847d1f963e1c0a192e10f954b66735866d25f23fb42f8814903ee0d540fa88e903124c0c3ce87fb103e4c047e582b906d63e1c7f392fd260e3e940dc93051fea22e439092d8a60f08440a182d702d2059c30a80351ff2096c7bc530591d206240938fc1037209547fa8ff90e42183435a8638a603051c36f9301053d4c0e0938fc107d219b40a481f706aa20ec1c1400591d206240008003000a00a47c382c505720afc7fd8fcb1f9e17c436f82a3103e20843ce879f11c61ff437687211fea06e47d282d502cd4be620a842d01961c0c97c530185a60b547f382511f494bfe379828aa5fb13d427c92f51fd94be620a842d258a125a3e5c6df015a1f2a474c14902be23a40938fc125db180c7fb820b1fb51f2e05e82a30f961f6647e881e8f671ecc3ec48e98f5a4bec3b687ad1ff64bb47e788e90dbe4b6a474d2ed1f9e23a496dc2b31f9523a697d87ad1ff63f6c7fb85eb25f23e1c9768fcf024e3f040a380ad25b61e7440f82a305420d541ad835705a23ecc7f383ff25c617f43048ff51fda1b0420788c51ff209641e647a78de202f43d388e8a5b71eb47fd92fb1fee17ac97c8f8711c64b6c37852fb8292180c0af48c58cba183434185bf118a23f445552f9a5da0afc7e752f784be3f9a39dc61f030a194402380490e761cc429c52f5882a10b2979c0490a714bc630c8652a5df234447348c78d060a1497488c6a5db049c7e0814902be17f43018ff51fee1b040d68bfaa5d701140c152e991fe2062973c211024e3f040a4821f0d4a3fe2972c61f1fe94b8e0a4815ea5bb16fc3fe88ff11594b5647e87faa5931e843ff48b58b7e1eac45a47eb91a21faa960c65f03cd4ac6334866b0b1534b6333869e8f373ecc7e0929b042a0bcc7f346f38ff623f440b46ef81ca0c1a34cc6671fed115e3fe832591fe2022093c12703660c947f382450292115c0af4325824e1a64696832488af4b247c386071ff6049c0d992bf0bfa11f497092c11f9e3fd439085e10b823fcc7d986991fda00a420781490302060c01680451ef201cc22b87b51fce0bcc7e580ad0dbe005437786f30f35115e16892c91f0e181c7fd812703664afc2fe847d25c24b047e78ff50e42178434c83251fce0bcc22b4ff38366052411e815f0b86)) (q (ReplayFast.packedGroup 6 0x3de400c8181042205041aa82ad056a0adc7c38fdb1ff6009c2f98039040e3ecc0ad81ef0fde1fcc2ef88fd11da17dc403883f0f3a3fda01cc14103f601cc0f2880b11da1fcc0ad40119f8200e4008835511d208442818fb303c620a40028f970c42187c7fc8ff50bd222ea281cfc100720044474821105d2053c0028f971cd639bc12a82511ff23f9c7ed82070a0649ac35a86b91fea3ff42fb81c10e7523a61aa82e9029e00147cb81e302fe061c0e086211fea3fe42f486b511763ecc1b58fdb1fce081c1118502917700147cb814103f608643cdc66109ef02040f341e386aa00147cb80451ef23f6c27b87ef0fe623f44768807107e078c7d98217043701cc15741e3800a3e5c103879a8103202c47687f302a9004601c82e91f82053c0028f970282078c10d88450e9a07e47d988bb0b9a1b6c370818703023fec0168045038217cc7bc8ff5067e01cc0aa8fdb0fde23f440387c311560abc00883591ff23f9c1e586a1023e129404048bb829e0ba4422874d03c60ac400b8fdb02fe061c0e0833f0c423fd47fc86b50a060f347f34845829e172c2e981870cc7005c158421b9f8200e417481e3029e39ac73788bb108a005c0248047008a05cc1588f790b8a1b8c7ed853909ee1fbc47e880704363ecc33187410ca122ee7e0803905d2078c0a780051f2e05042e586210c3e1d347fc8ff50cc61ad42f48fb302aa3f6c28187ef1fce23f412e88071ef2086e039821a908b3f0401c82e903c6053c0c281c10cc63ecc414c8291fb50046330860d002120a60028f9703f60ba40a784f70fde23f4403821b00e63de493b825d0f6b3fe47f3875d8cc249a2331cff51f8200e417481e3000a3e5c12a82511ff23f9c35a8fdb040e140e27b83db0fe24ba4142421b800a3e5c103814103d20abc330835925ee3fe20f1c211029e086c0c38017008a0ac47bc85d3042e078a10dc2110b9618840fc8ff904323eca01ccfc1029e3e9401c82112536087c10d8ff91fce19cc1b581f880733f0401c88fd0fde3f6c27bc0051f2e081c09382b71ff50d7e2ff80051f2e00ac0138fed1f0e1054281842c824f05042f9815480733e947e0830b0532053c0028f9702821fec4038127056a0adc7c38fdb1ff6009c10381530fe623b446487b5108a3ecc3cf836106b20d7c7f3875d000a3e5c0a0802702a61fd446888e70be639b473488bb03d216e42de866302d205ac37686f100721c2427b82df0af220a44808894917700147cb85f3028200240b585bb0c221bc47fa85f725f91d760028f970be63f0410381411fee197c93d883103d21b140398ffd1ef20ffc3ae4845800a3e5c0a08fc11fb6081c01381530fe623b446485f303ee19cc33688319fee3fe493586838cba1a0a3dac0051f2e05047e082071f0e009c0a987f311da20fc7d283550f3e1e6c7d94127900e1fec0028f9702820b4409381670c1616e430a8009006a3fe47bc87ab03d23ecc339825b0d3d1eae0028f970f47081c7ed479f900e1fec0f381e50b7200240b5479b86aa0dac3cd8fe68f3b0d540028f9702824b047d9836b1fce3f6c3cdc3db07011d7613183cc8e9b00147cb81fb259d101e3f988ed107e0dfa157c14103f607920f1c1f91f65049e0028f9702820b441748fa5031605a208cc5530a71003e39c8fce801b01240c24005880e23a400781b51f9e00347d981271f8200140f18215055e3f9c3cd8fdb07d20462002cfdb001a3ecc203865f1fee16f42da88e9001e06e47fa81b51f9e00140c481271f820fa43a68fe706b21d7414286cb1ffa1d941c08ffb108a1c8437687ab11d51d760068fb3024e3f04474800f036a3f3c1f4874d1fce0d6400288190f3e20f41c0474d801e00347d984070cc23fe4310865b0d33097c34f440791d2003c0dc8ff50f4618347fc8fdb0d321d747f3879d05e60d5415784068e8b1d14291874c8f471e8c7ed401183d200442df47a391d2003c0dc8ff5036a3f3c0028189024e3f041f4869905763fec2f287210eba3f9c17982af080e0d543ce8ff90d6a0a1431c87a1903623b445d479d801e0bcc0a4825f0c42061c00b87b105610abe007800d1f66049c7e08149055d1d760068fb3024e3f0410a87b5080d1a660938fc111d2003c0da8fcf07d200347d98fcb06b6101c10a81191fcd101e47481271f82003c0da92e71f9d0466474815d001e00347d98005024e3f040a482110432085c7fc8f790c4201140c381191956003c0068fb3024e3f0410c8ff90c42084447481b91fea1b0434c869e82330edc4c8875d0232007a157c219042e3fe47bc8621008a49da007c2af05663f2c007880b0f42208c157800d024e4a6c3ce87a3080d1e767d288e9031200347d98145024e4a6c15781cd1fea184400788090f3e1ff40b482dd1fce4a9c7bc88070f3a205c0028fc104c63fe435a8286801f3e9447482af039a3fd4308800d024e4a6c7d980050312003c2f5c35b1fb5003e0a281e703ca16f4004800f02d64b4415142af824e3f3c7e085eb055e0034093929b1f4a3ecc00288e903123f6c4188ff70cbe4bb4945483191d2049c0ed85fd10622316333868490633fe40938fc1001a4a6c7e788e9106200140c48fb31f4a0abc33088c5251705143fd880702d649b600481e89063049c2f58fc0855f3f6c15788e9024e3e942dc8fcf001a4a6c7d98145000a) (q (ReplayFast.packedGroup 6 0x7ae0088fcf000a3e5c0558fc1033e049a0f2c35506d600447e780051f2e3f6c0558fc11f6607ec1f4819f0cc502f639186b10c7102ae0a781e5015602f47ed40ab8156053c0f292c31f663f6c3e781270fde23f440380ab03d60b6612688c7000a3e5c0a08211049607a40398f7883d74aec3e781e5024e1fbc47e8807015600147cb88291f4a0bcc3da8295079907963e780ab000a3e5c0a0835506d63ecc7ed8201024e1fbc47e880703ca07ac7fb41e581560dac7d980051f2e3f6c10083550f9e049c3f788fd100e050416c92bd03c91f3e05580111f9e00147cb818d034e3e949638ff485b302ac1b58fb3012e3de411882d90cce3fe216cc211046208a47fc8fa50c421a7a055c14f000a3e5c16c80ab04223f6c10682011fee3ecc3cfc66d03e902ae05582d906aa3f9c0088fcf029e00147cb8fdb041a08047fb8fb30cda07d411e88e91f4a1ffc16b875d91da212445d44f7842208f44738fb285b302ac15282d907ae02ac1aa84f703121d723cdc8b10fe513de16c83d701560d5427b875d9fb6198e203812689ef0d540088fcf029e00147cb818d034e3e947fa861f030208f47d98663100e23f441d84f68dc7157c29c44f787ae4b6a16ccfe700223f3c0a780051f2e39ac73782d909ee3f6c1ec8c8d17de0c4c16b8315034e2ad47d28cbd1fea158c30f8181030a092402480471ff214e43988ffd0ede32fa331c0111f9e053c0028f97028206340d38fa51fea187c94581811ef2084403981e489ef0a9405542d981560d547f3814f000a3e5c0a081890cc63ecc27b8fa505b220cc3cf44f78312198c7d980ab06aa00147cb8141037e3fd42f484f7042209243cd8ff889ef00147cb8ff50bd2198c7d980ab054a0d547f3814f000a3e5c0a086e3030e18847fc8661045e13da371cfe700223f3c0228f79045a31e41ec8fda8cc702ac7f380111f9e3f6c1ec81270fde0a9447e8c8d0ff623a463c83ad197d02ae7f380111f9e053c05581891fb60f6405e81270fde23f43fd8663193e0d649678fb28cc706240a780bd024e1fcc476883f0cc63ecc1ac92688cc70a3c1d9c14f03e102ae3ae8fe700223f3c0a780051f2e0504055818d034e1f3c7d28ff51f664a2c7bc822d00e63f6c1ec80bd06b22acc0f28313101223fc42383b285f3053c37182f90cc60612055cfe7029e02ac7d98fdb017a0d645f640ab829e4bdc0558fda906723f43f781268ebb3f9c0a78fdb017a1d744198fb325ee1f3e0088fcf029e00143e78f969067053c05e80111f9e0f640028f97028239ac737835917da06340d38fa51fea187c9458f79045a01cc0f2880911fe211c41982d1076520ce5f6814f1916061418a80170092011c65682b10ac61b8c29c475da5da053c7ed80bd00223f3c7f383d901ce062414781270fde1fc447e88ff0ff6201c419832125c20b4416b8fb31f4a0d643ae8c771ff208b43108f7925f301140c352ed829e3f6c05e80111f9e3f9c1ec8c9f06b23ecc976818925ef049c3f788fd0ff64b82976c0111f9e0f640a780bd193e0d647d980051f2e2fbc3e7c18d0f9e3e9205ec005017a3e5a973c5f725cb187c0df8650a5c300447e7814f259f23a40f852c7829e0bcc30f81bf048a0602736c6611cd91ed60a780051f2e05043da8181002e01142e6862105623de47fc835500e6198411881eca5273fe47bc92778cc208c403981e88f6b49dc09387ef11fa201c0a7818302fe188417987b4a517091c30f81bf25d549de0088fcf029e00147cb8189034e4b940c14127800a3e5c0a08126905300d41148141251605ac2d985b902aa20a493b528b82821fec3fe88fd11fe1fbc40481550b6a49da093c155024e054c2f78ffb06be3fda93dcc01054a300a420c8d1108149de039822903d149a60088fcf07d60dfa736c22b0c2a4a2a734c7110abe19343a448eb8282063411a816891d300147cb823d047e3e947f3818d260d239e0028f97040205043ae81e51ff201cc1278f78919316e40b748bb812e3de41ee83b382460eca42cc20d1fb507ae32f81ea90534b4c3f740118022044c34147cd913a21623cec24103e91d3696a87ee8e770ff40dd8245052d1b6e0a0815a8d070ad408e450383223e92216c1bb030902ae0028f97041a02aa008c14f000a3e5c7ed8011017b08041068fb3015722f47fb4011800a3e5c15b8ffb0be60ad47c380271fb600440a7814102b61fbc47e87fb100e140c05582b105a20b9c1748fe71f4a02f47d981f703e20b6433982411ff23de430a8385806a05ba05ec22706b2079c0f285b9001205ba055c0051f2e05042f9802702b61fd446887cd029e02ac15380bd003a13d427c8fed085a0e147d9442d83ee170c216438589f23fb40028f97028217cc013815b0fe623b441f88c90db617ec3008ff51fee0e141c3868306b20f5c7fc8fe7049a0f3236dc4f91fda13d400e842c8d071aa43414503856a3e1c15b8ffb000a3e5c0a085f3004e056c3fa88d111ce1b6c2ec85c50de213d427c842d1fd900e6220801e8023053c0028f97028239ac7378fc1002206240c581a31f4a3fd4174861f030a005c024804700720ac415a82b70b8a174c3718f871ff61d3429c80270be6056c3a087f70caa2274223929310b23fb40f1c40f09f2108a01ccfc1000a3e5c008818b1f4a0624174814f03463fd430f8185008a) (ReplayFast.packedGroup 6 0x1b7c0028f970be6001c7f38211028239ac73780811f6602ac7d2814b0492091c0138ff91ef201cc0f6880b11da1fcc41188af053e0a8c16882d30006004c7e7815b0b7e080c305860d1fee10b47fa92e70092011c39a87410a7102ae0408fb300223f2c0078ffb0dbe00147cb80071fce08440a082dd053e20944688801101a07e47bc824f1ff2198430a80aa83f301cc01a88c903d902060088fcb001e3fec36f80051f2e001c7f382110282090411e82431ef23e947fc82dd006a185414f92d102dd003e0028f9703f2003c2f085ef1fee0204142c66d0d0902060fc800f000e3f9c0088fcb000a3e5c7d9836301023de41238fa5050a0b7440588ed03d50a160038fe700223f2c1b18211050907ae2db814103d502060038fe700223f2c7d9836305b23fe40028f9703f2003c2f48ff50bde3fdc108814100ea01cc13681ed25ce202c40487390e6e23b447f8fcf1ffa1ffc423876f01010b660fc800f0b66001c7f3821100223f2c0028f970282090c124824f1f663e947bc836305ba00d4039816f08ae07b20fcc0071fce08440088fcb000a3e5c0a085b9004e3e9416e81f91ff2090c1278fb31ef20d8c01a816f0ffa23fc404828591ce3f6a0fcc65b0cc23ecc0a681f906aa07da0fcc211000a3e5c0a080271f4a16e40088fcb000e3f9c16e86611f6609047bc803502de1ff447f88210b7a0a7a013c23d0492231c7d9400f800e3f9c10880111f9600147cb8141004e003c16e82d31f4a3f3c11e8249048e3ecc7fc8f7906c618340398ff503da1ce440592e711da3fdc3f982030765003e30580071fce08440088fcb000a3e5c0a081f91ff2090c124824f1f663e947bc83630c2200d40398ff503da17e440588ed0ffe059c0c4818d001e19420fcc5bb000e3f9c10880111f9600147cb81410c2a3e9411e82471f663de41b1807303da202c47681eb90460a7a013c1f91fee07ac0138ff883d7001c7f3821100223f2c0028f970282090c124824f1f663e947bc81eb05ba00d440592c902dd009e0fc8ff7000e3f9c10880111f9600147cb802711fe1fc4404882103d63ecc142829d86ae3f6a142c0051f2e21640088fcb000e3f9c11e8fa505ba00147cb8141053a000c0ad41eb82820d8c10192c08103001c7f3821100223f2c16988e907ca3ecc1b183b4804f07e47fb80071fce084446780271ffa1dbc3558694804f1ff40038fe7000a3e5c0138ff50bf21cdc0408fcf0f6a4b947d240818e6e17e40fc8ff7000e3f9c10880111f9600147cb814103a6194430f8fa505ba05bc00080351ef209047d9820303d63f6a013c7fd03f23fdc0028f9701023f3c7ed8285004e0b0c7c34081800e3f9c10880111f9600147cb814111d2069c7d9836304060204960415982820562142c0071fce00447e580051f2e05040f582011f66090411e8f791f4a00d416e819109061d340ac41f986be001c7f3821100223f2c0028f9702823f6c1ab81eb04023ecc120823d1ef23e9401a82dd02de1d743ff41eb80223f2c0028f97000e3f9c1ab82110282056c3f788fd0ff6201c0f384f71f663e9412082dd070a3de2055c16f001207b2003c0051f2e02ac7d9800704023f6a055c0ab000a3e5c11f82511f82062c7d24007815600147cb8141000e23b440582d91f82062c7d2825f04ba4a4a003c0ab00223f2c0028f9702821fcc45781eb03f209141268fa51ff2063433086151f9e001c7fd83b3050a3fda003c1410dbe001c0ad43b3800a3e5c0a083b283f307ac41187f3015600147cb81411f82062c7d2825f04ba3fe47bc92771022212c46581f910610ece16192b51f0d07e60088fcb000a3e5c0a083b31ff61b7c0ad800303f10ece0028f9702820a161af815a83d7208c0088fcb000a3e5c0a085b703d63e1c05681f98bd60a8a0f5c0051f2e17cc7fd85f5251a3fb2055c0051f2e05040558fa5048a094412f825d1f823ecc7fc8f7903f649dc40588ed0fe6049a0f2c1410fe61ffc0ab800102cd02ae7ed80ab1f6600147cb820101563ecc0028f97024e20a43f78f7911fa098c7368ff8800f001c2df40ab80223f2c0028f97047e09647e08ff90c2a207c3fd88fd0fde1e8c0934011800a3e5c0a080111f9e02ac7e0819f07c207ac3f788fd0ff607947d281f9050a3f9c1d98fb304ae1f2c7bc43b3850a3f9c0fc81e51f4a0f840f587ef11fa00447e780051f2e02ac7e0819f1cda20a496c428583f208440f28fa507c207ac3f788fd100e1fec0088fcf000a3e5c0558fc1033e050416b930702d2059c7d985b924d907e60f283e100223f3c0028f9701563f040cf83b303aa4a6c5f441e583ca0f840f587ef11fa201c0558011029e00147cb8141050a3f9c17987cf108a1eac0fc8f791f6649dc7fc862103024ae40ee47cf850a3f9c1f081eb0fde23f440380051f2e0504128825f04ba4a4c7d947ab808a198c0ee817e87c302ac3d58fc0850b00447e780ab1f820f840f280051f2e067c0a78141106608443e78fb304aa22f47fb926b0bde0824142840702a91f3e419821100223f3c0558fc107c200147cb819f03f61f3a419c0111f9e02ac7e083e1000a3e5c0cf83b31f6607ec10a87cf83d61fc447f881905050ece0f283b2880f4ba43f841e580223f3c0028f9701563f041aa81e51fce0f847ed8207080e07aa3dac2d70c2a23aa331c61f25f1)))) (q (q (ReplayFast.packedGroup 6 0x232e2ae884d81b60cbc42344e980d64a1a12ac8cb168a13a454a813517f225942a88bf7109a4a645f8813317de09545fe89670f2a2fec32b8bf30c5e2fae20e8427249525964658b4509d22a5409a8bf90b3604cc4248bee89d325945fc859b0aba16ac27480db018e028c0804be98c8223c24b2c8cb168a04dc5f784e9066a25944b387ab818e1eac08e49a980ba007a475c4ed258920e64808838904f241441348cf82261fec466c2c30239216695688269057031c1a08859014203fa274c4e912ca259c415879517f2232c5a28135152a22be2da80c706821eae3d580fe905720ac5fc8beb04aa2ff42cd84e91092157454a83170ab22fc42d7884d0e1222ba415cbff0b2e13a4426825517fa2fac384854711962d140698135075e2a54466829317f62fa434787771206242448288f511de20ac467830b08120f54474c0c711cf044c08e48cf89d2213412a8bfd17d61c2439382df0dce0a6406383410595233642c84e8919725944b388c98b3e231e087811d010622c6061801e914f16e447748898862219648288890a3521364268bfe909f155c28447d390a2213a274c8a717d609545fe8bef06221c243e98b450b32034c0998137152a2fe42ae859b0b564a6426284e317e22fec5fa854b0c5e10c439588ef11ee241446e888910ca146c23084eb09d2106c5fb80c90a0d1f4e4538beb04aa2ff45f783110fa622c45fc48bb921621de46e88769163167c12a8bfd17d61c2494c8bf10a9622bc0fb85ab17ee14942ae84eb252a2a5404580d117ea1654218851b11122414477872b0c5e2fea457c25517fa152c26284e317f62fd45f9862f0b2a10c4243872b11de241443884ab0d1a2ffa3e9c59f114e09545fe8bef12ca259c2c9854702722a5406b8083252a01d40458bf50fa6155c2b08bf717e2163426684310b4e227c4828871095a121c5f948a784aa2ff45f7878117fd220e381876691030d0407f485986821032426c25517fa1df45fd48498f2a16b2422c54b085b18bc3954255885a2fe41e2825490470edc20247b5821e1ed2216c8230f2610b241fc0c701fd20a62a284d90b4d208e4148b45107e0f145fc88230dfa04d454a85630e8e14dc4234829907e0f145fc8849152a15245ff810f0f6a2fac385859f108a208c2cb86fd109a1d1c29285550abe20c494a926f17ee2fc45f6808b071216343a98bf50ee61334414484d907e167c4118537252a025c20648499046158c06b8847818e040a422c83f078a2fe45ff878317f520fe2168bf91077166c2ad85ac90671454232442d97de25944b3842c9063167c1dd92708fcb21443f2482f813a041a414c5bd0b4d20962c4876690470d0c12a482185be207e47a882a8fab23d43ea470d8e1e1c342ef40c5818a007a3fdc7590ecd09565f787fb168a04cc09b8a9517f2158c2cd82548ff72fbc3fd8821103e1e445fc41f983f2240a410c59f103e16b45fc481f97de207c09c8a94903f25944b3810f0b3e035c09480830fa52046118918e901b022c25e480b89da1422282c4ed0a09202645488a6900f032428447ff8cce02023fdc5630ab62a5409c8bf88fe718643f1c5f70ca51f5e15283728fa702fc04a81008f9f0a941bb47cb8ac6040a3dac59f077e038c095475d8ac61d723d5c05d25110a7e2b1829e8107038404147a390a220ba3cbc563069e1d76063869485a70b4c44046958206189606a85eb81b2007a1e2c59b0ab60f122dec89f0b73241448145b78b2e1c2c1cb87728b6b031c08e44f781ba007a241c0c90239115e2cb870b075e1dca216c139026e2a545a283e58ac6035c2cf8083017e0d2408140bf817e007a151c59b05450f8621e8480878b1e5c2d643b588ce0ece4408385920221821afc8f511050b661e280e324e10b4e4808906855f220448087d28547156c12a429f81b6040a14ec6f50df2177a144c8a90fc509563c885ac8437229c45488f883f3241442641f78b364aa20abc02b02ad07ae12a92aa83cf01540f2c7fb11fa1eda0adc6250c4614e2006c14b0c4a0032007c5d70b9601040c14007800a3e5c0078fc10f46001a055c8f9004f22a43eb4007801e3f040038fe707ce009c0078fc1000e3f9c10880111f9600147cb814103f23f3c0558f7903ca3e9413082531ff23ecc33081e7101223fc40c8283051206240d186b924d63fd40ad8ffc83cb0b740c58283103623b40f581e48157003c7e080071fce08440088fcb000a3e5c0a080ab1f4a0b740c58035135102ae0fc8fcf03ee3ff410d88ed0155086e0fc8fcf03ee3ff4013800f1f8208440028f971016206c10d828305123ecc0c481a304aa3fd4935815b8c3e1cf4093c5f70ca102ae013800f1f8200447e580051f2e05043f98823024e068c7fa861f02b61cf40938189015507e60078fc1042200147cb819f0506101c09341f7804e003c7e080071fce08440088fcb000a3e5c0a081f91ff209547d98073055e202c40488ed11fe1fcc411881903ee056e7fd85f30dbe056c00182a283f3050435c876f0512206c40b88ed11fa1fcc41188cd03f2056c00182a30b7a16ec34a41f98b6616d434a41f7801e3f0410880051f2e0a0c14481890316068c35c8fa51fea3fe43108739015717e432840818bee1a12013c0071fce004414e8fca802705340fb400f800e3f9c0088fcb053a00447e5800f1ff6) (q (ReplayFast.packedGroup 6 0x3c455a4fed956a231c0fb8cb70a864c9465e93231fda4a642d78cb10ef632ec65f862f0e0e1ebc3954feda6462fac46381f7196e263c4c880b7253232c4983811d0222007c213805f1fd92fa65f484faa647231c55a81f7196e150c9928cbd09d64c8c07592990b5e32c43bd8cbb197e18bc2cb87070e5623bc47888650c82112c27e859119654c962ad85aa880f499c203828ca64703bc55a53218a16125c167442d8f1210b23d2c7a5112d4c7e3a987728023004400282c8a63b0234260531b8876225a980c5fb08514aae0b883068ddf05dc3774e6b9cd61c92950c62f08cd4a5e33980129cd714542304bf3890e12aa56cc2b903720c12482c2a505fd2406299874891ff1a3c1d6877691fb05c417f48f58d1a12aa479c64d08f923b62fd842a91cb010c29c48dd8bfe18043a1853308f1234e06f801e91a31264255887110cd0dd6207837491871df473547af8a9a1eba084c14d021123063858bf282af17d40ab48b3829a4c02456c14d255522ae18d8ad89153065494b4851833a4a820b3c14302cd0a860a382a082d7050c0b5416f828605ba0b4c14302d107a60a281e883db05140f64421881e1082211c40f0845109620784248a0313ac280415582820552256c595095913fe27584fe89f713ac27d45a78b26169a3b9c5970ee504962cc81248eeb165c3ba47718b2e1dc23bcc5970ef112c62ca84b08957165425544af8b2a12ba0a9c14102a5204e4288812912322a4448485d915221723ddc8ed0f7520d64768834912b23fc44a489d91fe2392429c8ff10a520f647f883c8fe323fc3f8486d91ba21b2445c8f51115226e47a88f28ccb2404332488d92022232434c90110d1223e482888e9097212c46948999096230242dc84b10b510ee44e843a8fdb22743f647c9913a1f223dfc89d0f7d20de46888368b7f23f42df47c391fa1f0a332c8c30cc916fe45585be912f22cc2df4895915a16fa2bcc89b0af1224e44b8578912322642bc488f912615e2446c8950af1146e447851a9117223428d485d9122146a3d4c88b0a3510ee42e843a802b1ea400a53198c2205b60a1816c9053164c41452b5821e035c09547778b2e1dda5d8c70917614a1e2b192869093158495a429f867a0a7a311c59b10910be631182f88cc7052c3315277828a49da3cec14d0f3939a619d8e68a5d7052c97541eb829a07aa041c59f01054a562cf92949eef05347bb5291829a4a42352c14d0d4910ae20a842a8dcb13c437240b589e602d20c2c14b0309061e0a5818683e305340f845af8b3616ba2d5c59b0b55060e0a581828303052c0c0417f829605fa285c4ed0a15141e2768506891f10642474427882a109a214c415085112f62ce84bc8b63166c2d84445882e11120f9c14d03e507d60a681f4897f167425f44bb8b3a12ea260c59d0981130e2ce84c29f2f00147cb42b1829e0ac293ec0db24f904be2cf812e8253167c094412b8b3e04aa45ec14d11794a2e0a5928aa56705349595317803e02fc06a810097d7231c98b8cbd17d632ec3be8cbe8b5b166c2ac85aca4db1dec41d4beba62e49b465e8255197618c42cd89910b5a4a642a88cb10cae32dc5f58cb2a4db4c5c65e8255197618c494c865724da15442d4929919624c6465b8cb1132232cc20e842724814c6626a8cb2a4db2ad412a926d19754c5e65d855b156a0954936ccbf0b2e166c2d584c52532138c6598cb1196a1534027863324d904c62cf8130a4df0e24387c59f24dd14262aa85088c8f157c37e87470e8a1d9c38786472581142627680cb0a114c569838466a627167c0418095003e037494a5311887a1384240530f8f0632fa986c089022e0f1c096c59f02594c2e4538726918f231c65c5309818a047254ac4ed01962a52983c41d1965231e55a8135118e167c5b248c7931e264409a88c716c94c16458811ca60714dc08152fd8b3a10f429c52f9820603fc29b804d0e9218a423352f7833a418a936c431090e1a34232926d09554bb620d847a91b311b429c486391b2218a437c8a910dd4ba6218849b08c60e161c28868a5cb1a1c36852e18766118296dc57910be241444952d991e21c92967c32f16894b1e26c86d6a58b1bf43a352c18eae1d542ef52bd8b121daa95dc8f510c54ad606b806b02014ab62638cd2a5531cac4778903920a165c4818772a5371c4437e83310e8d4a4e3a9859707461c2c3b952878e220cf43a5480d8b3e10f4270880ca4ff0c54938c7090e55201e2ab8806a4db21c442f44fd89d613f2935c59b0b5949a612682969ffb18c431a8cc89ff710749254ff9886211927e5c6d911e6236647a88d89f8305241644fa5883a11820afc15f05911e9600a889d0f49201e38188069f0f17dc2ef4f798a6a04025fdcbfb0ca12ffe395868d17fe23da737c59b0aba16b2438c90510e139b63ac86fd0ecd39ae2cb87071cd51e7e0a6879e97e70eb45f94e6b8d1e1b5c3bb8c798b7223525ffc6d711b7237446d4bfd8a4a14dc3a34bfb8e021daa284c6fb0a112fe62cf9270900f13b44034bf7a1c206c493f4bf58d1a1b5a40ac85110292fce0b182e297e32fa43934bef8a6a14cc1814bed859e0ba4166484f890a162a180c4ed0196213a055c0ab0e4d0bfe17f8537060120ce4198724968b032406d855702052a56381850892cf18bc36b42d98b3e0b624b2c0850151) (ReplayFast.packedGroup 6 0x12244328897006610eaa0ec08b26274c4c054541b91321fe2a0cc4d11205505e1dd840aa6ff1074218858d26fe126c435886925762284230871d0b4d50563a98902a827017c9445411a75a1d9aa07c3bb022e0ddaa06c1170259502e292853508fd502622180870979501e08a80dd025510b62168420a80b043c08e54038c760154a00c7bf117d4ffe24384aea7fb2cf43be8b38a7f71d641bb44f781c213da47ac4d5090e10c447a53f9811204b29fbc4e30b5d4fd62a0854b162123ee38488faa7e738c43488d2ea7e30f04044812ea6f74dec39548898b2a22229a0c59508624d02972c67925c9365e2188d96a7df174c34253ed82224fae247858aa72b4e5409253818b2210749c053e98a4a49aa9f3c1fb0412081c89b53e58402080c8c653e3a7c64f941d883a717094f965bb83a919f14f8e5d083a3075e2de29f0c62f11852e861d5839f075a2e8a57ccaf9026a2e829edc54727b51126275844910fe221c32088650f6623c407b84510e514cf604680a8a617164424392e10d7a4cf247dc77d261514363bb8501914e1caa224c4eb0a1a14049f080f70fa21ecc43288fb08914f86225845b10ca23bc39445bd8eee16f42d353df8efa36829eec12509521de29edc5410a9e2cc29ecc59109fd11ae23a846b0a71187630e861b0a714f5e34e8266a79f4f3c25e53d58d024a8a9e9d3d327a2151c2a7854b16254f4e29e85430a7e2c4a9e8cb350a9239029e7c26309754f363a99336a79704d45f153c9968204d45f253c7826a2b0a9cdc5f927354f160a281fb02ad4f0e100820722394f060aa879b070d4e3e9c780f69207240c2d353bf8b1a2fc29dec41d09f94eee38387091ad54ee640485a6a76f1c9c9dac21b0b4d2ba6383870915d14ece38387091add4ec63cf837aa75f170c0fa47a38f46243a9d6c58902394eae45392929043208448453a9864a2062985d30b25254e9e1d783b118e9240e481889ea74b187c0c353a38e421b4a9d0c53f2679005642d8014a73f1a3c3bb539d8dfa1d129cdc5f70ed94e662258864a72f17f40dc92e2a72b1f8425853938ea60e9c3b953918832162a9c7c04d08f94e3619f81da88931124394538b8a4212ea9c4c64325814e1e20e920aa6930e9c9a453858efa33c29c1c3b70c97044c3ac87ce8c8b191432585de997f05cc0ea4cb78cce177a65ac31f0c621cb2659c64d0e952d965b28abd0a9233925b2c5430a7a2afa36dc6db085b216c3fc4011885a2d943bd8e6f00213236300842896cb00445b280c91919327e317854b0e0e165c24384310d1a12ac43a887726f2242c2b98770991b2d9421680110aba141c4058605253210a2222c4450a712d9665b8011018e32cc2c884eb002210b42ae8cbf11ce327c3a985970b560474465810b021e32345b28457120e223424384e319694e0627d933b09454dfe2c8849b267613ea437c86f12194df6433849ea68b21d44849344a6f3226c95d888b0e561194066830b26f14dee42e88f8a64f1c2c4458908931f0d1407f442d931e10b400889918192155c993498f802201ac21680110aae03244c7899126c54de60268106a6e710f425d536580d603fa9afc5230a6e040299ac6e70ecd4c56302842aa61f10c45f94cbd8b1a14f4269841d266932ee043801e811f023c00f4cb9a57a0472658c63524fd10b69af8cb9196e4d946588cbb261e32f4216858d0f1220a445192bb0c5e136429e8011262a03fa216c58d0f1220a4451889b0a7a0c2c9b9842ca62b013498a5373865e0042987ccb919764c3c9b9435186a24dde03480fea6e732e49b28cb126be4dca9bac083017d4dce008829f191a32ec65b858d1052227c2dc88e7193e4a4c65f46498c92177a216c42d0e1232329b8c0d725294dbe29b8106a6db21dc452536b81ae041a9b4c5fb25e94d9e2ba849ea6cb00442b0898f132201ac9af936382024d8606c9316a6bf031c008535d869203fa9adc41d25d14d662a88a94a6af21dc4858776876b10742c883b509f92fc65f884fea6ab032c283535390d2128a9a8c4ab11761dc29a7c04d08fd4d36089875926991f8643b87e0a69b1da43b3858b0bfe19ac342534b8cf2128a9a4c68f0ee94d1e299874aa68b12ac9a1c5750ee14d0628d929d08c94cde22b88a717614ca623383b3876613ea06fc0df265149c618b9270a65710f425e48c7886212b2008c011118e32cc94c8cb109aa32ea469c0e511a54a1694284fa956b01b42af864d2621004655a8011266e13942718cb3196232ec65a854d0862121c9a08cbd0c5e4cac9708cb70aa249ac65f877b0e0e1a34255887511364aec39580f508c94d061519336a67f22ec255533d883a13f424c933b90da221299cc4b111761dd299ad33509f94cde55a8cb91322263c008813520ba2d9299ac641266722842d3505d81064172970c591083a4b8427e489191222432998c4ab0da221e643c88dea65702dc6588cb3265632dc997c551264d4cae218854d0b2210742308861260f21a424d438588c20e1424c505d81323fb627b929497d7149494a4901920211fa008cbeb156a3fb418588c7260e03d49928cbd062e32340fb8cb7131e264494c85ab0a46149482e80c326560044996c05f003d4cae06182bd060a05dc00f5329854e02d2993c50710164c8e3028428a0bb32c427a8cb3084e107482e53079fda))) (q (ReplayFast.packedGroup 6 0x54ee1d48d3caa731fbc96992769d7754dc77d8e9f031a3aeaa9bd5371d2e067c75e55378326062c75055358c3e54ce02081848cbf197c0f45523835e395aa7dce5703323a5aa79c8cd0ecd53862cf94e129e653eca814eb99a7634e43c48d349ce7062479581a7034a3d94a918e729d1706247408e77034e069474595231ca939e673c8237045639f273cce7904623ae2a65c52f0a62532aa98c04502fd53cea9894e1a9e65382a98c59f2a062e54a97c3b11b0154b6a968ebb1cbe063c74f552daa5a062c0ca8e56aa5b39640d08e96aa07167c68b95030f9e54b45bd839716ed54b61ce83af19f553862cf94e11a120e745bc54e18b3e0e3c1c88b8299ff167c9f18b8329c233fa3e7c57d0af61f3aa95cea51dfe062c75f5529aa5206c40d28eacaa5339c40d38e56aa13187ca845527a96654aca948efb031a0694a93552ba966062474f8ea1032606ac74b95231cad54a60c4818b033e068475e95231cc1549e0c494b31d76548c72f55258082060aa76c04102fd53a6a7494ecaa470104a90c61f0305547ea8f95211d2e068c7615521832e062c756551f9d3e3c240c88eba98131a3c3468c08aa3b30343498c5aaa3700bc02a4b4996922d741d58c1e96930ec41d68b48aa332d1c6058135152d536ea6d951907620e9461755198b3e2d741d38b4aa9bf0d0c9624c138b3e0cac60994df16920ea460f54fda9aa09aaa5bc74d29cd088ea8c94fd044652daa7ed4fd1e0154667478f5b04423c42a8bc68d1edd54562a28db0aa2717cc36f86ecaa1f167ca879511873a0e5c1c88b84aa1f167ca878d43071e2e4aa87c59f07160e545d1550d8afa15ec29785310b3e0ddc18283d2aa13060c00c85dea9b3167ca6c859f2a122d34a85c3a9187d54262cf838f2a0f0e445ae5505875e0e8c5ca55038b3e34045bd83a91a2d540601894cea9ff0e846c054b7842208e411a8e7f296e3aeaa7ec211044a087c74394b71d8153ee1d283a7176553e63108182a9ef0f441e78245060953d640c8286a9e7167c1cd8399071a2e8aa78c03102d953be2bd859b0f321bf43b554ed9de2085c74754eb8d6a183431d54e98b3a167c1088219043e089475c94b51cf9539e01a8237299d53962ce86a2a98f167ca6383d2a9c70fac77d54e187423422a6fc59f07460e841c58b5d067e2ecaa6ec33f0809304e2cf8b4b182630baa6dc59f1807300c60883a9168d53666108b4b29af0e7461754d58c321674333869ca9a703d402854d18f323ad2a67c61502d5528e03994a2a98f531c1e853e38b3e4f8aa66c33f03b91a9e2ce86730c421a9aa65c32b060d5326160830498270ebc60954c78afa15ec152837aa98b132461954c38f76206aa60c16b0c76226440254bf85720472a5ec59b0b3e30a45a58135153552ee162811ca973188497554b78b3a167ca5ac045012552cea598f251df6068c75054b3a9663c240d38e9ea967067c0d68eaca95f52bc0d381a51fd152c61d383b116c552be85c81b11f2552b62af856300e152ae12981f4a95307eca53c02324cd5296024804509791e76336879ca947198410c8287275207a2379c0350de5096e12d81f48de7184410e82870de605aaa50c055293f216c3e0549d87824fe2962c7932589526e3498774a93310c426684aca92f1a4426884aea92b04d409b8b02a9271c1c3be8770a9230a4c202548ba91637ac2668e12a91b135ca46548f8996133c6f4548d89a213646f2548b8992134c6fa54898976027426154878aaa1bec282447388e623b2480c55f12014e0629f9380a90b17dc2ff8742a907151426685a6a6931d4c9a4548181c60efc097547f89a21a34a3e87710a2214542d3936d095551f6485890d10ee2024255850f0b4d4d8e34688f50e164d5a283c0c90aae141c4058605085201ac9b1547b8a8a136448154798bf611cc21451efa3de45e436091eca8ef19b4a3ac6030d0951ce318862f188d4f269e48e4ca8e3090c0fa546f8c6a0952a36c0c90a0d51aea35909d20d206647cc546ba8d606340d28fa6a8d73f440c790eaa8d3236c4525467888e193a9bfc6010c0a1db282fc4d326fd3e762298dea9f173e740d18197035e3e2a7ced05f035206447ce505fa0be3e3aa32d463226a42b40fd918aa8c7518c0fe820720ed518e844820122293fae12a8ffd1fd633caa30c2cf28bf02c4158545d8c061db2a2dc097014a12f2868d15f04024342a2cc191032e4202a2bca6b0c5e28a2a2aca6712be04d44985453955204d45ac49738c5e25ca841d10f210608048c25451a8a2514c85d820b214d514e1038209240551468419199041a4612a27d44f28a228b426b8a22a8a313642698a40a89f299c51484cf149947ce8f691f30d7a47baa26d44d06c60d5c89a544da4020d6c8a1544ba7361942a24c149029a41f2a23c2430d494ed69da872a80c7018c00f505f833a417aa22c55124d5510e30d8714a63f1c1c98f54418b1e169aa1fc58f09ae169aa1ec58f09a6169aa1dc14b02920762a1cc143028e0b82a1bc431111550d62ba84aaa867226c422486f890e1a3424f886f0ee150c639388a70ee150be335848ea85b154c240542b8b96193aa14c3ad267f1a4c2188487267e1de281fcfa901de40faa13c5f703b14c269449308a84b501ca10812ea847021400f542181c2007aa0fc083280e007a019c571090e) (q (ReplayFast.packedGroup 6 0x4a2c2e092e31e492e862cf93e319fe564c5d083a51a8539567398ec51cf2551c05080971d223a04298851f1caa041c07a80970b3a166c0528e890d46169474786b716713b167398ec51cf3025c7434e73a4f215f42bd8e731cf23b141bc8ed91e62080475381c52ae53b1693c83fd298d39e6739807524f214bc28f95172b2a539476282311cf23b4477b8ed9298e567c776959b1d364b149738ee50c1a1ac439181a70bd218e445c87f102b2008cace55a183664b8aacfc57b0cf21da2acec0a11cb93b167788f47045208041028ec51d663dacacdc1b325f5565693c95472b2a3b62aa3d2790802531aa8bd4e52a2e551cacd959d0d1a567aacece7324f20a9c2be857b2b3a345aacfce7324f20a9c2be857b1a26567614a840106f255cc798559b8b3a15f42cd859f16fa349c09a85b5159d551e93c8e732a8e3d747a78ef71d42531c1008f651d69551e2bd859b0ece1bf475cceb92a8e34ccaccc77d1a61551e3bf87831a6d545e73992791eb63bc47a394c7040208147598f6b1ecb180c14a92e29ce749e4153859d0b360044aa383fd080239cc63f8c8919061a8c64287832a2d39ce03a859d0a5e147ca728e73046239e47688ef71eca1d2c772872319c21a4c67b4f658c3e06fcacb818304aa3a6c02081a51cb939ce77882291d8a3d94acb81bf1d6639cc12a559783664b5a7b2cf2b1ede1674297859f0a3e3d943a5872319c201dc5b95547a4f2551c76c55958b3a08c43518f5aaa8f5394aa382311eb5551ea728f5b0b3a31fc644868d190952c60e492e2a74f167ca588b5f19124e9c1d487cf18ed52c62cf959516ea551c3e794b0ab2b0ec41d283ab195e1f3c64e55938b3e33fc5d093e31725563e15c8376aa8f167c5ba8b5f075a2d8293cd2790afa15ec3cf81f106ee047415e9550aa1b1a4c6e654ef80ee1a4c74752798f3e49e420094eea9c72d3461c8135153949e62bd87689edb053430192789ce3167c1e983312a190a9e1eb8e712a8e53dc738958f1eda538c15383d72aa20b2415282910afa15ec2cf83d32b231e7c1bc558f9eda39c4aa394e307ae0724ac794fb2aa1563e738954707ae53da7b6ce712a8e538c1eb852d0a3e02840528f6d29f617dc34285cb0ca611ec54a92f4ab1b15f42bd958b829e05341bd5589ab123b541018f44ab1308041068eecaac72a2c763d495166139c6738956307ae3b1c1a38f1290a3050c42855878a5a14c4ac2c173009539c6763832d054e0f5c2be857b0b3e047473882b507a60dda341c68306ed3b1e15383d71d8e39c414b4ec39cca3a940c78ebe8e9b21443a681589d5b166c74bc73d0f3139662be857b05663962738c57d0af6047415a8e5986ee08fc1bd4e579cb23a5c756819d1cad39667618e59032239c2761c18f03523b0aac1c2a507a5560615a955a9d8f3b1c15383d70afa1a0caac5523aa46550aaacc57d0af6167c1bb837b05d65562abfc5c304a207d2abbcf05040e3cda763d5631d8e55dc2be873d2a3e55f615f811caaef0d24abb557ba83618e2abbc59b0b3e55dc5ab957982662a9aabbc59f026e3da609c8a7e9e27166c3cc4ec787ae166c3cc95629ceb3b1c789818b032a065c75a8e752a6a3da2ab6c14d2ada004aabac1fb1d4952f62be857b29e50a9e2cf83d7297a0f3c15383310afa15ec2cd879929e5558eab183ef07e63c4aab1ceff07f23d3aaa3d54707e60fac79755479e3a0fdc7a754f78eca53ba153c2a729c53af67a28eff04123a92153c3d70af63af4ab1859f07ae52f41e794f7054e053c1e885f70142551c342956d8baa007aab1c3d7297a53dcab18f6caacf3d3c77b82011d69558e1eb857b29f61d9c15e955b8afa0472a7dc52f0b36147c3b2955a9edb0f5c2bd8ebda9de1da2750cf4f1dee08147b64e61a9f6028475e8ea1031e3982a5ed567297a0624ab695730afa166c2cf9563023955ceab98f57117a3b6410092fb1d4d55ce102820d1db23a9cab8c0132adf170c971556d87ba559e1eb8f312a1e559c79883e31e3952f61eb852f0a6252f479894e12a1e5364955d56b255552f6a5e83dd07d63c82a5ec3d70b3655ac1f98f5d0f320d1c1a4825506fa52f278cc20b03fa3c62ab5d50f065a5362ab4d55702b153ee75d80a129f606940c68e58aacf0cbc2cd95672ad204dc1ce8b3caad3167c54183911525559e2cd859f027204cc5ce839117c1559609c8a80a5a3074c97394d5052e025c1364f718096007a78ccf57117a3b6274ace951e323dc47638e911ede02b436f80350c2a0a84968816eaac7031cab08a8102722dbaab0c133026e2afaaafc61f030155762a5905eaa6b17f4a9a555b8e921e62aacc25107a554d60e792e2aa53070ca9a46a78af615f41bd82590d4e5432a7bc52f0a62167ca7b4f25aa523a8473081a91e49555e3df87f6aaab194caa9c5cb0d0955462bd876aaa47548c73881a11d59548e0d19522aa9f187c093554d84ca188434e54fd8c42061277dd53529f9397e77d954d1d3e069472f554d8356067c72b4efb9df63a840d08e60aa9714c428f8102aa930ef420255478a5a14c40bc80850095551609a891e82fb173c0be801eaa873a7c72f81a91e11550630f8184a9c755041f794e2aa833bfc1fa8f1caa7f010401e8266aa7b2eac20e8ba4aa1f167ca87953d2a0a53fea7f8bb2aa7b543c2cf8b871aa6) (ReplayFast.packedGroup 6 0x3a7c100820d1d963c3c3cf817d04a2096478882412a5a30fc61a868d1875090600782a70022050c74f8eff04023b2c1068f0f0f3e05f412c8f1104ae39fc154815d0b3a1f3c61a84a704811f3e00782a70022050c74f8eff04023b2c1068f0f0f3e05f412c8f1104ae39fc1288ebb03de0906051830883df0a9c2ce859b0b3e129c5d48dc9026a16945808e7506921e620bec00f054e00440a18e9f1dfe0804765820d1e1e1e7c154822303de56340ae857d0af60ddc35382ab055a09043e7801f010a05f477d80412a3d05f6a96954302fa3e1a3e7c59f187e2d341d78c148e9b180497a42a9801e0a9c00881430e9a3bfc74f8201041a3b2c1548f0e8e9b0a9c00881430e9a3a940fe820b1d360aa4758474d801e0a9c0088143040e07ec75e8ed505531e7c45e83c30f9d057600782a70022050c0ae82238b3e0f3ca8786a682bb0a9c111815d029e0aac00f955b018e090a120c59f1442251c1d789d6844709040a182a70022003c2be857b0b3e017c0ea8173008a0f4c35394e12a060de40f5822282bb09040a182a70022003c2cf82c702ba0aa40a683d304a20754034805f048622c2120c189054e15f41a28243023a0ad40618241054e0044007857d0af60ddcab5874c848315f42bd859f079e0f4cac6837b03de007c02f82408e9b15f42bd8f311e020ddc78c46a79d4e3cc41038f00861355dc755430787a205c4182415d8af615f41bd82a70022003c29785310b3e0aa41838305079d050e2be957d02ba050c0a482a70022003c2be857b0a5a14bc298859f0a3e556c08382b9058a030c18481b915b2090c15483d3079e0dec12b8f70855315f42bd83770551090e2cd859f04850c26007857d0af6076caa883070f3e22f41288376860f0a9c008800f0afa15ec2cf837b0552531c0b883ce855314bc2988303060d05760a1815d02920a9c008800f0afa15ec29785310b3e06dc0e595352ab60b1406382b905520dec18283cf060f543c7808f191e610aa6297857b0dca15f4296859b0b3e554433688bd06ee1a9c31385df0487284caa28946848315f42bd852d0a62007c00981f506ee556412b804a82874b8c30186072aa1003e153859b0b3e003c10883070286091411f824b049a0aa4121829300220c2472a82411cb20acc15f82c1079e0b4419887991d290906183800f0526050c11f824d0552090c1538011061239542cd92d704824b8c3cc86031d410c267a38ef1040a4bec7b54243801e0a4c154800f02860934125823f048a0c1c153801104860c243a68e552ace340c0528cfe9a0716742538c351cc23ab40508e5699ff3b7c1008f368e9b33fc73e4309854e00440078143047e092c73b824d04860aa412283070b3a166c72a80a501423ad47558799094e30d472b873d1cc10aa6148800e84873d1c77882011d650906297851f0e9653dc3a441438552003c10883091e4209040c481bb038a074c0e88ec11d4e3d547338143004617a43a64241854e1674732859b048237242cf8ba90552003c0088d0304863d6c1848f21060e39547ae8799069204d458042418552003c1538e650022340c1208e8704863d6c25380a51ea10c261538e6500220c1c154800f1a923d6c72e868d05220a9c73280110552003c2ce8d03061230d272ece650552003c15380110522340c61d8309847a0c247604e55854e16742bd859b0ef61d9c37e8e550efe1df46ec4e559bbe1a346e64d4984860a44681cf310afa15ec1bc9572860f003c14983068613066c0c681991eaa3a9ca9a8e66860f0c1c15382a9001e16746e7859b1bba287c510859f176614b4298851f014a02846f084d11ea2091409a804b262e2c2a183c2a700220aa4007857d0af6092c1208ed91e620de410082051b023a9c7ab835b2ae63c540e281c9057653ec3b342a9812e0c1c1538e650b3a0aa46e7859b1bba378426880a51d110c1e1538e650552167c72e42a99cca0aa41c4800f054e15f42bd83070492091c11e83791cfa3bc472a8d02860f39941c4800f054e16742be857b0b3e35245d483072a1e2e1c1bb8379048656041848a8505222d345d783130d1a3caa184c0c72a950c1e1c4852f0a620c1cac083089a9339941c4800f054e14bc2cd8531075235243e783071af60cbc09a8aea9a930ebc1c4857d0af6543c1bc82430482353c1d7859d1a921a340918e8e85530aa4732c293001d0aa6007857d0af60e240ef837905520a9c29785310022543ca6c8e65060e0c2419882b31ce609b473c80951d8539e60ef8201040a3ac496880951cad39ce2be857b0712077c1bc859b1ce608041ac8d811af635fc3bf94d09ce73afc75295890322535479e4e65854e0044007857d0af60e240ef8379055209241238cff1a060d647a3859f1caa39760918bb29cab16742cf83a91752341e3468bae9a07167c0918b9499ff3a0c10082051cee4bec74642a9871214bc2988189051e4aaca87400f8afa15ec93c8e5507120de4a7082951caa15f42bd927907120de4a708ba10656532c67f814b0a5e14c418182a9274e536c7398e8b1a063b4474d81a52b12069c72e8ee5001e17dca844d038afa15ec1c4837929b608b4a7280a11a06080473281a51e39340e2ce8ea51d660d646848d030d1a341a739ce550afa15ec93c838906f253845d0832b0a5e14c4a5f830299ff026c14a94db25d6))))) (q (q (q (ReplayFast.packedGroup 6 0x26c42c889030e0e26b275dc6811d653ad626b84cb14993ace8a891ab03fa485a758c4150b9e171c14a84010142025c0528651025a11f449e894f1d66257a0bfce7f10560aac20a85cf0b8e1dac3b486fd0ef61e540bf810f1d62101414a80a1014a194423e9455174224f44a78eb392c24f544a54eb187122e847534ead8a92150c52c4ea7929e257c4b0896312ae2514489858f09ae153c745417f883213bc08e817f0b1520ae1558e5d11ce1d6473f876b02ff0b140bf42ab8baa171c415877b0f2a1e4c34282aa9ceb173c2e38650938301a4329493f8832105c3478e75127e2704752c08b09853a862aa85049d3f0d042024e95899621ba748c5510a093a2620c85d5082e173c2718e89097939c620a84170b9e171c2ac84e508f211ec03686509caf1c1c4814ba19cfe39c43ca8e570baa173c5d08e5d1d2a167409a869d149a26945338a731d2228fa5d0ce710f2a395c3bd87cf0832105c2cc8e87019e04d45358a6714e628fc4fb870707521d4c3b98907121a0a24086812500ea26943408e9b14b213ac2c88ba1111a121c52684e109793a6e065870319713a1e49b891b0ea63a1a74ac931126e17542e78e5d0b3a1a744938925122e3a4634686811ed5395e73887950ef61f3c73f82aa92e7167472e42ab92e629cc5358707082a395452c8a67082e173c2e38a3f134a16443408ba10ac201ac6a4847f098a13843288a4d06960aac4378e5d0ea627da5d0c4150b9e171c3278a29174210749234973882a395420c85d50bb2007420b85cf0b8e031c1a088e726ca03fc9bb864f009a028c04a80a125c612f4163869d1cae0ac4426853b12e6297c5218a3114a616349ad49739cae25cc52e8a41145a3a3e82f8a5092e73a3431889729d1b493c8d486af24a13a2e38394149d13023434f84ba9d031a7c2614e71905639c273ec1c725c539c63e78e7d1d021d3c3ac8e7f0eda0af474485af014a39c2744c019003a55b4743813514d627dc5338a3f134a1a0c340922b23a60d6c8b24e87926624b4498891b124a24dc3c485470b1e135c38383a912053a063b48e7f8baa171c3424e7d8baa171c9d686850ed139e62c487689cef23343b64e758d221a344e94ba1a8ae299a454cf8b174222a483481a11f4d39ce20a84170ac211fa3e7c7930baa171c3e7435d904e223c17182df06ba0d940c7906e9ce30b0c2064e6786da162a732c243081539863ac87689cbf0d342064e5d883213bc72cc1130eb2162a72bce570992134c5124e57946e13345114e558aae51b2729c86d1149352620a841700d6158423d4d039a061e343c38a7c9a0728743bf8a209827131c9c34ba19f163f0c844818f21c1211e3bd85df0d06211c3c787831442177c53e83430dfa1d143fd8ba112c650143da945f081a0b245fdc1c925ad2e8637e87670b1204d408e80c7126d2b662b184ef082e1c4406d853890c7090c1bd48478bbe1a0c535877b0f9f1bf4342876c8f4709d488b46838f121df45394655899e3fe443186d88c9314f42d345f98c861922155c5310a3e01b4083425b8ce6096a0f7c1ef0a62147c423817f83de050c007840d0f26003c0f78143081a1dec2fc838902fe0aac12a857d0caa0ee41de868302c2052c0b987a3122e4c123d1c59f0f9e2dd45b98b6316c21c1c94980d1062e1e8c17147cf8afa166c09a89a526091a0e00781ef02fe0aac12a85f90caa050c1de83b9081a1dec0eb81d50c52013403680a30d061f3c09a859d0b3e2dcc5b58b6116ce0c5c2668f228f9f166c6788cef192e32a4353c54f275649c2341c59d0b36167c5408abf15862aec5588ae9156e151c06984cd1ca64d0232ac17f055609540f7800f0b3a167c32a8095296a075232ac5f9055607bc0a1859d0b3e195445681f1076e1a9c3418a81158a53bc55d46838b3a167c3e7813516ea2dcc5b5868316c11f3e2ce859b19e233bc64b8cdd0d071a4c18b8f2a8cab003c155859d0b36167c35186550d051a9e2cd859f0d072abc5af813519051956a748ecb1e2208c473f45f983de050c007840485c3153c38480d124e20c5c477882705c10c261d783a919150aae007814302ba0aa412181ef08090aa615482ab1daa081c74d42ab83fa55d2154ceff1d3e080476542438f3e0ee445e41ef8afa15eca79817f02860cfc12a800f0afa15ec1ff86a70d06304a0bfc143001e16740bf8ebb2a5a547c19581ef07fe090c04a82a9274e099413586730c321a72154cf011d4e062c76042438afa15ec0ae86a7012a53541359591174107be007817f297a3aea0bfc00f02fe0624a91861f0286397c1a1954f03dd088e15a837683df15ec5fd417f828607bc0bf83ff297905fe0c48041028607bc19581850c42173c2e5817f0296003c2be857b012a09a400f801305560dda0f7c143001e549ca5995492a5105f62fc87370ca9057675e815d040e0834787415d9d3e082c75841438f9e05f400782a70022050c15482232b1a05742be857b023a031c0618243003e2b6404a8041014654dca958309056a0d4c103837b06ee39c473b825903de3aca56cc7cf001e0a9c00881430552088ca968e5f056a55623e7c00f054e00440a182a902ba166c61c859d186a1f3ca6283088f9f0a9c154815d0b3630e42cf8b4d0a62147c0518135153a0906063810082fb003c153801102860aa40ae859d1dfe) (ReplayFast.packedGroup 6 0x16e438b8be50e0e4e0c5cf875327261dcc5c083890526101418583330cb21caa05dc0bb0f4a51b409a8da11ada393418b87090742380c067854f25261d4c4838909266e190444d881f0dce3b4416f8635053231a419f9471059638fc05b8f18a8db02ec3d280cf0a9e4f2409a88e720be1c1c7018d6d016e38fc18b83af0b22107427e887f110e190479187b311e203dc2288ed08f4b2c54a368b3911ce417c05b8cbd166502ee2cc832b270651b42a780cf279204d43838e0314ca29846d0810d07521d4c3b9890712121904a388e3f09d6164420e80b989fa02ec05c8bff111613ec244848b086a10cc37586e90f4951c60658703264151b65a0870716722c5457b858f0a8e134ca2bc3a92829515609a8b14a89f05dc0ed543b890a121c2c5859d16553d4626a862f1ea214547805439a8760e74a1c543b84f209fc55754398e0e230c557868127aa1b629fccaed06fa2ada9bcc62f26f1350e1ca838f1a852e4ea888b9317454fd63b5947705914fb634893e910f21b529f4c69127fd4f9679883529f973f2c39553e3850209fc12a53d591aa235c2dc88690ee64d9e2b693669ebb121c2188f5ca7a7422c76c9116a387476c893835b23854f4638487071aa54f06063806ea02740b48098201203947362e8814d0bae4f5a88fd11f228a47341ad9202a23f4f0489b8357223d4f061b18359238d4eae893872122c54e9e20b84ef0a714e1e27993eca6cb1a0436a53618b921744327943a97d315045f4535b824e17dcaa953558a4a4d829a5c08502f239d2981c0d501694b868c39085041a469296ec52326054b4606c804aa58b32e4a3a82cca58702142209584a55739cc2b0806b262e17242e892f50ca2502a947c41d0c6a492a93cc14f02960c1292bd25707ce0f74938d187232213e48245257a4a60fbc8ce904b09f24652929d05523fa13e49034f798a423de28c1d18307d60fd48c95183a3060fbc8f05175a2ea0fac1f183f5230945d6929917507de4752929c3e707ba45ca73ac441009539ce0358e751ce52e4e1c78b92a4a312049b4847aa3a3455c8e8835b24393d6e088814f056217649444bff89d6164444643b38e0e2ffa02dc3b308c1016638388711eb63c8a000c0590002016a1dac4d50c5e0ed28f9c70723df1a343bb88bb27fd474e2c885410c5e10745f4cbe90e590ce606d80690672041a6f8c34526ed250e16782c70dc20ac24a0c9411286007a032c0d900ca0402344cdfd1be23314346868104fe1ddc63c86d48cf7157405185aa8ccb031c05180fe80df01bc4c74411a69632e21b2c7070a821c9c374943905c60d9416f43c7878e2fe21b2c7070b2e13ac2a0859110ba1cac39384110c1e00ec2f287530b2e18c40b587fd112a19ec34484890cca0d94446412fa7d204ba7abc4d51ead440e3b3876d0eae39fc34285c9003d417e0898f8b819604727c3c485090e2ca47b8c08d1ed713849954f5d8e0e1d4c346935090bf1664243843108c2217c43888651eb704842564f578b22107447bc54f108a18bc47888f70c824a7427e80ef08cd3d561be827f07f5137e2ac84df0b553d462c88845083a4d4c4784f318786192a792c5210b551bc607183c90e1d12ae34684cb0da910e6378819d01ed10de243868d0eee2424485889b103e21dc46d84ab0dae1b5428b850f086e10e4318862d0cf60b7c17187270dbe4b740b54f238b2e16e443285731d693c7627185ab0a42149425e858702511bc62f2861101ee21443fe8805113a2264378863b1e3316449de40af81c202bc00f4f158c6218bc54f4b9387160e445c946f3832e1bca788c78328fd3c3e94791ee996b153c65a43b58a7e0ed2780c53f25c123762fb88dc9df70e5ca824ef7a91a522a778c4d1291d23fe38588fe9ddb03740944ee5834252a276cc1fb27c93b569ed93d09da3153c938443b882210ea75ec7811d7919262c686489d9718640934ec58ce651c20abc54f27e905060a081569d8705349614ec181ae20c275fc55d0c453af63a983911d693aee34694350ee93ad638387729d631304753c443003d3a3e41484d9114a236c36c411989da046272bc4cd086212aa468c48711a1278e20a9354937f121ca4c49ad8ea651fa49fc10f27f121be087949c82ff05fc415c7950b5e0294206417f9cfe20345d0817e901b1e4c33ec6fd0ed905fe0bf93ad0e9e39fc74d82ab07ae105420c85d50bb2177420b85cf0b8e0064406876d081a10241628293052a0284052945b0712512c0c1847d27a6513c415886f108e47cc92b91032196494c90e86810cfa066c9e0486f94ba28b45338e8f14ed20ae5238a43147e1dfc72b480d82fe16243a78e7f1d3620ac15584190baa176400e85dd082e173c2e3877b0ebe3ac420283891d4e1ed4a4e82b10d3e057c406806d014652249e9944f135a395a406c0190b9e061c753841903b63ee4314880d137e131472b893f14b226945358a6714e64ecc52685910d0221ba49fc58f127e152429e8928927f169c451889b127e24dc53e927113c524fe2d3889f0b72173c2ea869f12061dd4383893f14ed395e51d8a47148628fc49285430b1a395a4dfc5d50026105420b847b0a7626b44f58999146e26fc51f8a4103c2134413a9112935b173c2ea869f002626b44fc8a67139629ec4d58a5103c21a4c2649152935b3ad475d89a1134a)) (q (ReplayFast.packedGroup 6 0x3e267c48fd291073a6c08e858911061d948f4d4c52791229e3188c4490b3229c422479b90b20b8a237c46f26010dfe85191df23d20dfc3cd8140a9f70cfc14a8404a9ef2cc418f8c609067152c31784d5106553ce2918525060553be59b8aad251e2c62a74c4e3091d213e2cd811b109e127a6b5cd6b1b3e33ac1d09450a9cb2cdc20e8b18983f1c243838c1ea9c302942d74f8981e203d47c454db8c0a4bd2a6cc2f705ea14e2a6ac2c10445534657a83171a7d532e28f858aa98f414c5718315154d53162ff86010a15414e18b831f18313f4e82980ef1fa552fe2a0854b1bf552f624384c90d2651f43bb54b588821202a59c6e727b152a68fd8f772259523e2649440a917021c0545489865635baa3fc4851ed551c6a3883a907623412a38cda5074a34d2111c8eb044551b618b87091136207c5d882df0dce0a641655421a27a4474103907ca79323ac214850aa71f361c31a8c2897d318d42c8841d17d1106e20d84f9271d4efe0f0913c85cb1c0c17253ab8222037a990c72701e24f62962d3ab22b14aae1d4931e945701d47b540bb817628ac942c10f0b6935ce06b9295012a2202424d375109128ae05d8a2b021e020c50d8a17260935062648dca945735045158b391c06153ca0280b70f6a35b45318a67019638fc2c893bd10fe16e49dc83bb1c9a4a4c6d04a2ba642043ca0280b7197a28ac51692aa9a83350459c8d731c7e440e06594049ae71ed46b6870901a20c5c2a78a6314ce1644a0280b71c9a4ee41dd8da12526241c484864111361f5427e872b01ee106c314804d20ba11f26a0d2c50dce043ca0280c31a8221bc0419103250a4c144e5817f14f639fc4d583ad057e35ca942c14f0b9205242eb89a7139229e41648685075a35ce1ff840328a135062a3858f0f6a27744ef8d730e0e4ee41c483bb1a821d4c48184c925094ee6057870ea58b4b14990533781164a52990c10f023a032c0618a5b14ba4b66041801ea58b151c2c79405016e13fc32088f1114251042649405021e030c9428bb1125e24c4955c08326094a163da89dd13be3594045942125290c064ee89df003d02ee05d8dd9250a4aac96286e7060202ec6ec928525564b62180c3011ba54b666da92d90dce151c2c784d30b4e2284434841d197a02dc20852d98a8e163c40588071ba54b162a3858f1b6a202c4c88dd2a5574a1405d8a1b142e141c063806f8e2e01960378064a50b02ec54acdd9175e04d4583495d86661d3423e49598ac22132460c06b1103031c44048af8e0e2302405c4d3083a4a142d342e59016154c9904223892e142a05dc0bb04460b945d088ae9183134c48148af866a036c06385b525ba03fc0888897a4f226a2111c897044501962b0806b00ca4aac08048979742031c47485b5068203fc416c111018e01744d48f5b0873052416342e5866a257c4ad87aa8447257c4ad88ae817702ec1728a8f17ba088c5f287070b1e153c4af895b06564e0c1998b9f17ae1d4c21c8b59063e10ec5c09393074e241c48489030c82226c26287270e561b9c314860f016e030c27e801f0836018423e460f859e4bec65c443b877a524221cc58f12be256c14a806d080a0e2448184c5099202a454a8bd084470b9405d8a8f17ba088c5cf8b8f08722e049e4839f062e034438492931212226c40f8ed111820b8c3148b5902c20a54036938c88730b9405d833317ae2a3c5ee8223173e2e3c4ae8959088e08449e484eb062e0344384858f0b26153c94987530746241c48489030c82226c3ea881f111613245d88ed105c60b7c37386eb0dd2183c21c803b053202dc21d92c50cb6225a111cb8f11ce02dc5f2875902260c5c06887090a9e257c4ad8333260a088c5eb806117024efc1d686e725021d343cf837b05320b7c4168827101223bca2092d91da12986220925085cb02ec99b8a6116722b941728af727920e8408680d30e12151c2c7859925261d4c483890d12060a2419984c5099204945998b2b00ea2ffc21e848509790b9699b8a6116722b9406980bb27920ebc47380b70eb2044c57287090a8e163c498892f06664c141118b3300c20b945f886e725021d343cf837b05320b7c4168827101223bca20872b25b31314314847c85cb1d6457287090a8e0c2c18a8aa9052a1014532928104860dec14c82b903ba07540b0866305ca02a441684c52771299605b86e7058a13fc0ee86410c524b62530d3370176033c09a8d6d14c2368472683a1021a1664949875328d9298699b80bb026a35b45d093c9075e239c05b875902260c5c3848a6114ca298c067854f0b32111c19993051c7e00b4275859117e21b9c37586e90ed6088c698879f06f60a6416f882d104e207c42e88ef12123b4422b87770c1e1d44349931a8447044c1dc822329214cde2cc80bb27064cdc067813527923684383810d07521d4c3b9946d920e2434144812500ea51b45ff83331c7d51b624284871ed638ca99bd3830b3202ec497893116722d0457b858f0a8e1c1c08683a90ea61dcc481890709922cac1998b3317fe12147b58a95810e1e9694493048667154c54a40bb81762a3c5ee8bbd0a9e163c26985a7113e228445185b910d2226c3ea8333171e034418b8bb11da21b9c5f29293173e1d64473876b016e19e407b845b09450cce05d8a8f0a9e2f742c78bbd09a6169c451889b113e) (q (ReplayFast.packedGroup 6 0x124e0558293052a220c1eb80bb27b6124c6368d350c624e0c9d98d6f0e560eac0b1879a892702ac1eb80bb052633c469a8da528e21a040f08437080252a221bc1f122450da61d487531d6a242440f889b121a241c06983648157220c0558b3107ae02ec9ed8405167a1c1c21b88e710460ee455f80b715c62b4c340827511fe1a3c48389091216190444d88db27b212ac3698b290e420da221bc0ab11060f5c05d8b3d0e0e10141c48b310b224f6c2cc8af5021a1d4c75a89071212242c434864117fe226c46d84371f0e2c4c31784d5083a4ef439280b709171b9c208443795ea2cf4569868f03e22afc3d1827503c24d943a6849122210b4e2c882d286d321143958b130c5218c42708f0f13e62a9a169d3d909fa1c8424984910da100de37480370c5502ae44183d701764f6c0bf840505a6044c3ac88e710460ee49d980ab0ed60af4162837b03de053408488ad260a0da418b90531ace017c2c88a6486d33c9c77c86af1e5102ae20688232766239c05b840507721d640898355071205fc1eb86790eca545c121874d260a0dec14c82b901560da439083171ade33f464b868f04ea0dfe3bb8c790da50da69d980cf06d23d441bf84370fbe242443587730eee15dc9b386870d1e1a3409284c51a32349c03a9282886f033c44d87d5103e1cac9f782df0c5218c402681dd18310dfe6788d3504ea442c8b9820120fd0da67218d291ace208447f40ab81560c5c8298cfd192e017c13a80f51f9102ae8c091df225602ac85181fd03420dfa169c88307ae02ec2068405071205fc9ed82d30dce183c108843b086e32e43b580b701861d3c2c487550eae0ac4164801302924c14016836929a232a4340917d23b6104e0fe912686d34ecc0678599021a1a9427585910dd61ba43098eb5120e2424485890d107219045ff889b1116236c144836909fa104c24384890916049424984910c5601ec39087c50da21a2c95746139ade33c418b8681238510de9d9860f04221b9c3b085c52a2e1f74a2f93f50592180c342815f0cb6199c33581890c26366c4fa89f129a234fc6d28ca91eae361c036872d1b32132c3468cb5086d1cb6270933c8c274ecc06793db0b32043435284eb0dd61ba430987531d6a241c484890d10722ffc44d888b05120da42098487085e049403a8037098618ac18b8d628c2704349d98a6d14e235bc67883170c261cb48b9835b22d5184e18b80cf0b3232d435a8ed126f623bc30987db104e22d409282e3100a00dc0b54cb5a25207f48ee47dd823a0b2c08882b08d4b4ecc7218d670ea63ad418b89091136207c768884505c618a43188dfb02c2318403681da8c1f1b9c9ed860f0d4a32e43b580b70e9e16140f887dd1b4a32a46828eb50d0209d4347890b22fa236c9d147dd8dd21bac2c884eb019e166408687dd0e0e3ad448389091216243441c864117fe226c44588db05120da427e8413090e122421781250926124403a80370c561c8436c86d1044a1a1c2618d268fbb33c43d18d348c1f4f6c33c87610c1e1f746d28ca91a0a1c1c13a868f0eee242c46d86d326ca18a43178631098a361c61489f380da25723eec6e90dd616442758679019e166408687dd0e0e1d4c75a89071212242c48688390c822ffc44d888b11b60a2420984870912049401b83690c561c8407893bd09fa1244368868b263518ae7ab872b0c564c6a1b4c145028e0da23eecf7719e234d40f082750e5a03c418f8c6d01ea0ed47d4806d1c0d1cb645e910a8c1f1b9c7218ce51b3634a43a9868f03c209d40869349120e242c41c88db06d21b4c14c872127ea442a169c88307ae02ec2068405071205fc9ed82d32766183c2c8872d0eca1f744f994d11952474c5f886811b0e02dc08e8f8900c24a223eec59127664f243408cb5276629bc6b7831717e245f405b827d023a3e24a098c6c8e5b16449d987dd29a232a48c08f5717e209f46c380ef0e5a30a23eed3b327921f7465ac7531d6a241c484864111364c823eec591276635bc18b91811eae2fc413e8e0701de31b4396c06d1fa9183e7218d9b279a359a169c88307ae02ec2068405071205fc9ed843b0c1e1a941698da519523414383868f0d0209d43bb917d120e03c432093d885a71cb405b93d910fe16e40f882d3263d1cb608e81f105a6271469a8c8325121d4c3408eb51f122424026806111364aec4198d1885a71e8ca188cf101e24d2416993d88d4b390c6728d9b1a521a3c34081e104ea1a92307c38927b61d94a8b951f0c1e02dc9ec887f0b721cb46d28d050e0e4e7a396d3d90c8223c465a887f0b721cb407a83b50fba4c7e98f8d348fbb4d246788c6d1c0e09d40368fc88e5b4604393943104ea1c1c69a460f8712033c38b860f023a0b2c939810b05ea0bcc944805f1f72076c73a862900ea04943ee87df0c82226c9ec80f10e59547e3b28ce51b3634a40f08275117a446a352d1b90d4a445a3d1c1e10d021e8aa30d4610591545e2e485d70d09544622185388157153c05593eea65f032c997550f8236162a441c0cb110554263ac837b06ee090c1ff8768a7df153c06780f68b8b17149f74cbf80be32faa82d1db22fa081c84f543199e22afc64187070ea6153c3479430aa070ec41d78cfc893b12742b584a2a98b16e475a53c9957e33c49e68c969fa73f4c1d483a11add3f4e6d283af1a7d) (ReplayFast.packedGroup 6 0x1d4c622837d06ce07845698717086e0c2c18d8aa705221e648c14c43890e2ffa21bc90f0fa63d5459c43698eb2044c1bb83790f3e10dc15b928085cb04cc055836906160c7c18b8c391a9a310c0558f311af60b9406580c3196a3742172c0ab1e6235ec1728dd1275632d608680ab142628442cc8cb51bba1c1c3a98773120e2ffc6c284871b91310e0558369062e353418f8c390616310c0558143142628446cbc75902260a941bd930511a604240bb85290609310e0558c4306d136166cb801e988735ec0868c431a220c5c6a6831f1872284c50880cf023e37741e88707272603c407a890d0512049403a80771b923c9c061801f11a6017c0bb8d849e4f4eac9968f849e4305cc0ec436986d202ac2a788e720be02dc6e885911e423cc46a6870917e21b9c3fd87170f313c86055905f1ba2164408988e7016e153c08f87591bba1c1c5f886e725023c7e3cf8f0f86f6560c1bc436986d23c3a753c08502e60a4445e826686d302ac108854f1d4e35ec08680cf1bba1c1c3a98eb5120e2424486864111361f541448727024a1b9c03a8f1f1a9a02ec1b488451ba20ccc6d94f1f8e2e3c7c08e85890f321d9a78fca131422153c05b80cb01864fbc6e888d3003e01342c893bd02f239d46d94f0f81563a9c08f871707a200446888d7b03c207c43cc91469d4f02ac6b14e8189c24a0a6cec62f09aa1b5a448c75311223af26ccc4cb00ee4fa26cbc8d302ee017c0438d858886012a3f0c4cb00ee04943f093e89acf1a040084d63996a35ec1ce8da4996b0e3c1d48ddc98b304cc57a4c45960a0e3c57a4c4398860e641c78d04988735ec1d28d10985704cc59c4b2982b60612568c5cf0bb21c549d34aa98296473254dc5c70b9e193a538c1d50cc60772536c5cf082e175420c8e80815702ac532c5b511d218ac416c88106820aac416462b818e0d042da811111024b7406d92790c5527d62e485d10296052432781d693e715045f847df818e37c23cdc1c70f5918ae15589a88157220c055862b0f361f7a4f8cad111862cda3efc7950c461564215853b0e2e22d478a865729de27c4185837f09562bcc3ef8aec93e31e543118559085622d438b865729de3c542d784e3098a14742cd8365081209bc149934d0712230c3ee8ad1251e2b2a45ac33f052a0d92449c62f0955208647787a38b721dda3cdc7a32532153c31587170f2a0d9421385af08164fdc185833f06fe13141c48657104213ac2c887df0f3618c48db827d199a12ac650479b8b32308c621879b1899208638b86570a9e20847008d85188a18c42554821819e18bc8db8f671042033c2a785990e0e12ac6cb937a904318bc2a78c671c62013c13b93411a5e0ef49dd47df8c5e3fea1dac0f101ea0ed2315c62b0f471e54a70462b8c561e8a369c75309d6164436947dd8b322a9454d8aa3155a13ac2c8879a8f471c5c94c8b33162a1e541b2842b067e2aa432b928e8f3704343a986d3890e224475a462b86ca0cfc18580cf0a9e166438b92990cae1e541bf93f7085618ac383832b0f361b4c9478d891aae37d408687532526121c5ff89068f3716646158c6318b63124086875309d6164424384310eab222c44946d39b3a37f4352c635095518ae38b865718e2382c9478e4688574dfc21540b98ea60ea475a89071212190405c43658f2a1032055c88307ae02ec9ed80ab06160cfc1b28aa706fe18c457a8b3d09571c1c3a983a925510d96055836507fa100c0678883067e0c2c1eb80bb27b60a4c1bf84ab28e233c46d28c6d1a6a1a040f08631247a451c91d86138bee0a121b2c0ab06ca0dfe08988e7056a54221b2c0cf110602ac19f830b27b60f5c05d859906fe1c1c255821106ca366c61484eb0c624dec395832b085e23bc7e987db0b721dcc3bb8f570aee1a1c3468d87024a366403a84e109810d9638380cf067e0c2c3a983a91d6a241c484890d1136207c395863118c20d941958c1889571c1ca3884ab1a0a30a434786310a1912ae3838599021a1d4c75a89071212243444d82890e560494318947300ea302c630807717fe51fc62c437f8156220c9ed83d701760dfc25586131b4912ae19f871707fe31b43188c6d19e21a0413e84aa8c27184c08680cf067e0c2c636863106564ecc6b7872b11de1f6c413812505c601d40b08265252e09aa309c3a129110dfe6d280ab07ae02ec19f947106fe0ffc38b8c6d1a6a33c431882770d0212ae8db935b23790dfe38b8c6d1a6a18c413b837f232d124e2e185cb0ca10dfe69a8cf126b607c43d140ab8156124c1bf84ab15ea0a549c194c689570dfc2498b3d11062cc405583d701764f6c2cc810d0ea60ea475a8907121619045ff88db09560a4c569460f8d021b62255c48716521214495892d0d1e0b4c05b811d02223a9ca2d437f89260dfc59e44938156220c9ed83d70176166414a829309261c1c1bf831f298e53dc60593830d1e0ec46148777021a1d4c483890b01e219045ff88db05a50dfe0558293052a0dfc3ac93832a0610dc2008f2f1e5a4d3221bc1131e3e3c84084837886ff1c1c055826f11060f5c05d93db28e210dc2008ec3225a12ac6828ca918521a3c340863106fd10de38b8437095634146548c290d1e1a0431891e723ca3b2c8f144ab8e0e1d4c75a890911361cac318825503c2302a249c0ab052a033c249831f18d9)))) (q (q (ReplayFast.packedGroup 6 0xf8e52b8a59065e4eac4d480fe8707047c5398a6f1c86381c06385b511d2107421381111352358c6d28cf101fe0df419783cf23f90b9602c80ab1422284c6ee88071ba2150406385b511d237c40a18583022226a46bd8c3901fe3de49af9355061614e425585610c6a36ca169c7010dee177a144c4851119016605582e507060b4c01b84992532016458c8b0f0e0e0e74265868d0eee242c46d8ab7017309fc9b24059806e126494c862f09aa4d6402c88e7016e02e418883e328723cc456f828915c10f8e59b8b2f051310c478040b989aa18bc2a5846105122c9c55e827f0765016626a862f0a96047c05c831b07ea0fac1f187dd0a02230c21386d3090e10c4346805911aa3672369cb27159e107414891868a03539421391fd0fce461a05cc62f0a9602e4230c4d50c5e152c59b8b2f29ca164414491d30862118405b86e7142902e638384ab108a02e45784499a5322c545958b410a96121c2638431073a016494c8b15098e121c2a5886710fe4d645998591083a4ef424c84fb092302dc33c86e719710f4e26a8fa485a700dc3698e8909c6353494c859b0e2e124421382d307ea0fac1f183d30c5e135490a920b2312195c20e829113e10f4e18d83110616044c3ac958b15b6128c54f42d391ce02dc01b86d3253235340ab82d30c5e13541448b37157a1c1c340827f1f950b4e47380b702261d64ac580370da6138c2d5851d1d124a646a68157023e1c5c5888b190b221c1c1ce8bf10dce1dac98282d3018649cc0438eb1188a1a1c1e987771e2a1402248c0370da6138c6a69299023e1c5c2488aed15e62bec31784d5083a0e742139231241649041e783d107d60fbc32b832d052245e2248c0370da6138c2d585211a9a4a6408f838f0dde0c6c1fa83eb09221ebc54f91ff23121f9e14883d08f5f138c2d58521253235343d7808d09821a1c6ce88d511ae16e475e8b3729ca2b142c8868126a51ebe31783d113e248dc20e88ed246112461c7810d0b32047c26a8b111632109c27585911122121424884bd23fa02341e846ef871e00dc36992991a9a1bbc3d78b191d7a243c3e98f55156d1ebe74492991a9a055c31784ab166e24d414480b7023a161c0888f27003d1bbe1c7815709aa2c6475e84ab121e1b343e993f907f51b4e27185ab0a42147494c8d4d02ae2c545998b410b221074383839d0da62bdc089875911ce2b04213943b016e13f443f88850b7221b43bb84a10d0e19e4260876b011a025c1628ad504e64b82369d299162a3534599859109d62d0449784e30b56147474481570b32043475e8891120e12143208f27277a02dc9d6928928750e0e05582e5006e1b4c580838302791b4e5838b0b25322bf4218848709aa18bc3468d6726610e0e3f3883d0fd220d401b929915fa2c1c26a862f0a96047c38b8d4d09c62c0c20e8b0b084e482c92083830cae0d5425583a9031248c419082d1079d18b627d88850c824a744788e6a8ad319dc24744498c5e3b421b4c5c10d4100e620b8038806f04cc94c80368513164431793bd1e02190428a88f1108900de224803702264cbc2cd87591cba562c144830b063e0c5c1b483b51862128c6a243699cba30dc2518d4a851300dc089811d01861c5c22480110d021d64ac5859b1cba007c05b932f019e153c2cc811f051216447a88db90e0e2fc4373928124e60a946a283af06d2021462283d327ca30c4318827d23c645ec7e580a524d2132c7588dae87a7017c14881731f720afc0ec436987a60da2152c75902263cc415293b085131a0405b854f1b62375c31784d50e0e1cac7e588ef11e21ebc13e827510d2013461b8d0f051205cc042852b0a4e012a224c0370226166c224830b063e0c5c3ac8e5d2b1630ec6a784a39e62365a224c113023a02dc82f80cf0a9e16646da8de11ba61c1c2c8841d089213f43738885110e1904940886d0f6623c433c80f70e5611742514489865a1bba169c1130b3604247874289909e12742b49398806f04cc01b82891afa4d646bc92991e510a2601b93591af2164494c8d751afa360426a841d0e0e23da05cc8ef10e223d201bc03726b24a6405c8289021a16641698db91b6236bc1d486d285a713541da8dc71bad0a260789359253202e418f810d0a9e166438b8e8909c616ac2908489051236e46d8875307523ad42758591120e242c446864111b61214169868709750a2607a810d019e18bc26a83b51bae1d4c1d48eb51212242c486889b2576236c1448833024a1b9c03a876b25ca1302244c4e30b56148494c85850b123c9c25e930528b602549b0896e806f4d6494c80b9021a033c2a7859914321c1c3a983a909563ad4317862d120e24244868db1140627fc3208bff11360a24275848709124c840928037111528662a78dd71b72164420e91d31eae18bc26a86e70a2a3c0423080b7142b218443484108173285450c8de11ba636d420e859109d60434067854f0b321c1c05c4f29876a35d2793c4e32811371e7ae8dc69a9b138c0fb443783f642ca172c43705ca1d640558b050e2e239c82f80b727b62cc42c88d4d15c61c241888bf10f324cd26a6d05f16624f6c47380b70eb2044c153892b125a3cc4152837b167a1e7c38392810dce0b0c5f88d9706362a9a65ac70906221c9a622c5f70c9d10de1728abf05ca2bd40558b05167a3af4483810d1072) (q (ReplayFast.packedGroup 6 0x222c45143b5876a3d5a0abc4d511ea1a34243843110ea4d442b9888a804f055c49a806f0e2e009c48f891d16162bfc38380590b1e135c2d0854728ae51043cc8aeb113e228445187fb11ce21c4320889b0dce4a3405b93d90e4a2c0c314862f261225b457e402780de20d42cd9299006e36b46e2806f0c5e2b846bb88e7016e1c1c5038a090a9e033c2cc8883094636f42248d4709d623e418b83af11f6009c4c893ef089615b422788f695c31c1c0378a071412153c067859909560ea43a983171d6a220c3d28d47121236f400b8d8509d650dc6dd4935926a01bc491493580de24d2251c32d094520d603788349073136426b8dac86cf20e41b34add899a372a551c14f02920b1c16480b7296525b6036940b08fa4b0c2708ac91b322c024b5c13515f9248e05d8dc08c1f044cac54157924601bc441860f0b424a6402c81571b5a10446198aff009e0c7c6e28707095621146bb88f911ce009c05b93ee8c1f01bc172888300de04d4a4a8a9d0b1a2bfc318806f27b6135c2d388a511b6135c008827d0c1d24d62d08934924701bc58381351269208601185ef02b11eae271931c86731074598406f8f561f7c03742a78aba0ce2037c06f10420c2c18883f5026e016409987ab00de0a9c4b58b210c5e248c4928b2515ba2bbc3d28ebd002e242c6c288db1636133c5fa4821826e04cc410489382ee012a410c05911261f9c5908b250e0e0e7457d88211089224e02c889292d71d6444188e70226397405b958b09462b8456e8cbd00b1224e2a58b2515de224c5904689872a1a22425c84b1009213e1c794d68fd318bc96347ab95461fa403788e9026e25ac3d588cb109d25ae09b854b088e016461284110956315a3d5c30b062225b44b587aa961f01646284aa3954623a43f44aa380de111c38b86570c6a1fa408f8aa3079e2bdc91d87990aba2c3c2d54b27883a217a587d201014a0fbc8cb4aa3919604dc427c059018e4eac51f884e93231c1c95440ab8862133c05547e98fd21684099899100b22a824c8c13300de1fa42d0854b0c6a0c6c4c88aa30e0e0e7439588ef0b721ddc57dc6870eb2166c2d08e5d00b2239c08980c32b164c14590868f0d1a2b3458d808509c63ac2551c0591649264618d86350b42152c02c8b2509562bba037caa30fbe01bc551855d0b56138c26292990b4201644c88cc11bce37ac62084111bde379413d854106360eca578c8ef0ada5312037caa300de2bc257bc39d1a85019640380c700c92bc609b8af095e751a436b4af180b237a2551c1330fd24a642d08a9f80b22c3254bc1952a0129e606288ea94af2a5c03b8aa2943305dc73a4a1580c203949a54a03a6fe4bd24ffc7030ed527c60998b1292f34a7c422497789c616aa231c431098e118a282c6010bfe14124b7c3a50fc120f6267843100ee20f249ac0591b8123ee2a783170e124dea453c3a51a2d11266a384491b81225e09a8afe85cb0b946df48919212226c392484f865e036c07f92dd112d21366d78a05003e26a40438443294a4b4241ec3a50d224e5241ac835026a0b9241ac1351b7d00f601e801e9067152c65847e9826604dc3f3c059163d1f7611881ec8f5f008c0ac46efaade07d2183c30706051a261cc8cf88ccb131c98744fb90ea12c2208c4111bd618d462944118c6218bc62043018a8e4eda055c6d710f212c202cc059100e13ec18082e500b202ac46588e91a9635e46eb8dd325261f7c94c8909186e10446d8889b0a9649fa27dc05905ca13ec94c899089f7016417288e91196031c180855d0b56131473780ab0e2e047c27284e31be213ec08e8665079e4eec05180a5020203647ad87dd05821d946b5839d0d1251442a58ca71fd612aa27dc31b0622305a208c62f114d0c0602c82e50aba16ac180830b0cc90c06055830105ca016446588e90dde15742d584f50e2e109c06387df0cae1f9c31693d1023e0f3c3d787530ee6242444d890710d216442a084c509561c9c3738411083a13ec6da47af9afa1ebc6ba47e7823e0f3c6a98db91bc236041d087af883a18bc919462d875e54ea27dc63118610c062a084f500b20b942ae85ab098a39bc0558717023e031c46588e9079e1bbc3d7839d1be2195c08e8665084e044418580a3014a040406c8f5b06021f7437382c10eca13ec47d94510c5a32823eec38319710c061ce87170602495c9f182c10eca465ca288fea8f5f1bbc1728059119602ac08f88e9079e350c47480c70aba16ac38b8df10cae028c05281010f5e4f8c8cb91850c5e1b4c1be8fea8f5f29e453d93548ddf4a6417244fb8b221504377870717e21c9c05b88ef11e2239c2dc86411d7a13ec20e8d888ddf382c5f48c708c5b164420e862f0c591b4e61186311b1113ee2a0859109f51a9626292ec8c5b152c31645019caa1054283449984f60fea1c1d2fb05990b961728059070601be063806e88c310f4270925080df201c03743e39d7a07e47aa438380b2031c02c838306160c6c07f937712f225dc02e87a48707016447380ab100e0e0c1ce94bf023e1c5c1f183cf1be2109c23084991b0e4e3c20e8657246512661ce87071d7a12ac484889b0e4e1b9c929837d28de331a230d4bf1bf6366c3528c6087c7016447380db07c616d4197884d084e161c33280ff25ba148402e809524f24a2425e89f714522694526837d1825) (ReplayFast.packedGroup 6 0x3fd48fa4ffb87fa0b248518c830402083489591f91feb0dac7bb4fcb88020ff47e58d330e8a271c4e2880d1fab4e6c7e9c76724e64b027e5c4010ece16242da8ad3063e0a546054fc98f3a100c3b64a0d8382550236ec3270dba30b2211c0210bca116c27c8423141a18f23b8c8710b722fcc28a877084371e0c383821a9f4b3fcc2024f87a3c2464c1fe92089f0b1a4c243947d29353d9e26285ae9eb709e49f04f578092060a7a8c55d0b553cbe06b8af1818e1f2e1a487ca895f12bc44f474781c61c3a30dc7670e8a1d1c30d92c08e4b151c38387830c5e086c578872483f307e49494f2da45642cc101913c8dff1bfc2fb87449e53038c09548f7874e23da78ec1f50772004a78cc4b50d45098e13186a29e23125422a84209e1f129c35b8de889b71ab425384da9c7711ac32b4dfb8a4a0bbc7804de99b9638cc3c38e3a986330c46f48dfb0f121df46ee48d988ee2362780c00d030a011c29c4db1a96e0562593c4eb164d0bc6178952888eb1d0423a8656985b1b7c1504c0f804a36c402a480f80f61f244074b5b8bd2056228bc2d50a2d25fe0c681589057303c555882b187a04cc780497d875a4d8a415cc6f181e2aac62a897f12fa3074195882a92ff303c5558f0f18d64a64625854d0ef64fdca228c5d18ca10c42c8841d1a8a03bc67c497d981e2aac7878c6b18aa31bc94c8c4b12fa2d6c415879506fe4fdc6168c5d07424d8c639497d9e1e31ac6379299189625fc4be84dd283e3174639838926c63152787cc0f155604d4780cb5b0106043c4bf897d2609303e6078b5b12fe25f46bd4c0f9e1e31ac09b8c3d18e6303c3c18c6e981f3c647808f11068231bc3478c0f0876524460e83b9252630b2780cf0118ca243440486490906036c19a84e9189613646374f19875e0ec460e8c0f066a10ea788c7770eea1c2c3a98c1d270630b2630c5b910e21a34257812318c13c3e2ae926b1d7e31cc2d58c6f0ef630f426284e318ba1a34787482b92fe25f43d2808316b604d44158c6a9e1f315478786652532312a787c87111aa02e412a4f0192fa25fc2834eed899647ba75dcfe308b6484a747c6690ecd39d624684c29cd71ad43609262986330c473587850f1e393a735ce4b0f0e39426fdcde91bc21dfc6ec4de98f021e2c3c68e4c986330c46ed4de5899647ca6e3c4871e2136eea6180009b63555c0a04daf8a8e4ed26cdc4e12915145e96a87d929e216ec150421b8a8e18bc414821b0e49144e2f1861108ba1afc31d44658a26145c232482d9906321c4168b5e9b3319d40094d978ef6209637e882490c7044c4314d818b3e043c5994d7ba6ea5012257c8710b7212ba6bcc3bf1aef0cac20445b18ab616c26bac5630e8d35ae01a821d02d5322602081b700e13216087812c888b056c2224c7f8e160b8a63dc67503e52fe6385878712052abe1cd939e89630f5c3c08026895f12c42578515268513760458f1c82af3214644877d0e0e31f494c8c7b1ad62abc0ab8c7f09c607dc1da8c8082af152c26a877d0e0e165c7ae843102ae31dc26e80cd019e0e245fc8b5e9ad74a6463d877d0aba327c2d584e318fd2d1633b81f4905b20b409a8aae905b35ac5a284838b6a23a441641038906040c06c92889ad704dc0084b45991235ac3838335168a32042a08ebf190616346ba8c7b190a1364a2b938318ed209641285b49aeb036c2744d6b8efe3afc6414d679bae1e0c6e94d4d8e220cf493c4d4b8f1e391a5c9c06d25852bde57b8b9291bb157c46e4d478a8e52fa2b7c53f1e31045608a8eec806715bc0194c9f8996327a6a2c4cf2615350e3c1947a9a83131c99f4d3d8e1650a2687c53f265133e626392e886eb00941ba49ad8f0626b265fc521268d32c63198e8e994f05d40ed4c618eee145475d4c319bc61e0c6ef4c2596861e0c59f491d980a01dc61a406580ca24746da406589b20192611c291197d305e24284871ed62cba609c4d726cd2fd620e92a097e30e9469e4b3389de4e423d1c7a3113d2bee79a82011db92b86914913b03fe464221cc14f08711a6e8f091fb040a44b20bdc26504d205ec34d85de95bb14cc0254a0d90a622e24b6c0c32755259603b90168477078411d49358e06032c8f4876c923b136456e48f9a6da520a461cff52186063c880483385222592403c62f1d1d0d9e1b3890680cb13446d74027804e01bc2cc8807110601942a588331b7e36f42ae85ab09d637146e084c509c61c1c6dd84310d1a4de49a24065900e01bc032929900b236b2419c80700b109de13b88c2900f168403244dd8d1a4d5c5f944a389ba0492245c58f29790b9626b8d4080cb01bc1728065004e01bc419805d0946009c419806f0a96163c26985a7114221a402e8807018e23e420e848b101523e65078a0d0f4920ce2a5802700de20cc6e2883f1a8e0ebc0638df101fe23a4619830b1aee18d447bc753132120ce2a5802700de134c2c785a71146226c47b870910661f7c61f945711d2308247bc54b0b1e134c2d388a31136009c403806f11ee32f405b80ff06160cbc9e8872b0c6a37c460a48f79a9620fe197883e909b148c9b7483590ea4aec23144a39412281c3d2444f8c6249fa032c02711d201bc38b8027089e1504251870700ca36b46d98a011aea16d42c894570b0e044426284c91099128e0328db8889f201c0328db08893))) (q (ReplayFast.packedGroup 6 0x12441c24ed9894a1e6c3488cf49a7b3b6455f4ccd999a2afe8e18f87157e470c467877b19ee004493591d30b5a14946658831195a1d4c26285a109ba4fc46708cd70e5234f43da8c9a957f470c5b98cd719ee33cc3bd88cf0f0a0044935851d0b362afc9a68409195a0e240868cf70f0a004455f88cf06ca3afc56180cf0b421dec9fb829319c21f8439451e599260c5c55d43698cce0da446251d3919e1dec2d751cd96e22dcc3178b66a38749b44674445a5e611121fbc3f722e5016e29f841d098e10c402d4ffba736194a467c8cf1b2e3fea7e5c3bd2a49233e7e588cf002233c43c28ceca32310748bb4fcb919e00443c38fcaa3030eb41d18c76a2f3517ca5882ce919f2afc3bd8ffb0dfa20343b386ff119d45ae09a8abca253110c96850a59faa3e827d9d0df203e08a48864f85826a2db255fc77b157e20ec7c24abf9f6600448528abf0f0e2b14942813716e92afe8528f8506922afa852cfb3002242944d189a5225223245b7512981ce5582852cfb3214704e40084ffd826a2ac27e4c2b71f913ece1a18f859ff63e147d9877b1ffa0f5c7378352a0cf09545608cd5009e419a67cc41d19f13ff67d9877b24d616bc2d694451ffa33a466585a108ea3fac213838719ad3ff63bd85af24d63ecc23a8ffca0ff013c9a04ffd8ef616b412a8ffd0b5e51142d084270fda210c1c38ccd99b21df466a4843999a1df466447ed99d61df4673438784aa1074906838710861fb4833804f0279419e20e905381463fba7c2c32b1f0940161958010855f0abc07b4ffb9ff633dc677878319e53fee7fd878927093fee676877f19e9331e66384cd2559331e66384c919813ece1a38fb29f9704e45624fb3867e3e160088f851f0f33dc3c28cf29f0b004476cc78b0f0233d272bc13316e535c6017845b00aa500431f4d6d845200d495380791ad31f244014d659a2634c43c38d38901f1afc390845d036218fa0f6c0730462129c40781ec9abb0924a7c41e386aa0ac2014c02903c5145e05685169a9f00c4308819d02d9291e0c88611006a5302522c249030523ae21488eb25e918de2f2871d0c6d217e31e940100ad088e06582228f4f13e401480ad0dbe1e9a1f2cd571c56291c52283e510be38921f2cd4f1aae38ac5238a4507c9355e6ab8bcd07ae34a47144d57948e29144644d4f82722c92659c55f0e220cec6594d298f16009a68cc4311a312b96572856e9a331a4c99c44af895e1922687c77f0a8e1334687949910e221dc44f890b0b4e15b475a4d0f8a8e1c1c2ba856b120508ee139823a99f7018400f4b8fa9061a4c44f88710b724d0c72b4ae590fe21c433248bb91762fca1d8c64d0761277e3ca85ae93bb1e1c1cd848a8e331c646a789dd1ada2b944ef9285171d2b9609c8ae4985f1bf43b687670dfe4e243a249df93ba30bc6b649dd8e32353c4ef86fd1ae227745728e6f018e1deca02806f171d277e2d089df0b12043c3b38b8f0ef61e446948d7093bf16d457289dd8e32353c4ee89df026623245c74c1b8ce2123a42fc55b20ba16aa38cccfb15ca34645c78719026a35b238ccd19171e33ec57285a1078a4a646b88d570a9e1e54a2293f70b5e35746b488b51aca13142c88059083a13ac60d8635009e217c38c8d0e9a5301646ae4d1993ba277c4644cfd8b1e13247c24cfb93ba277c67d8d7b171d33ee6ae8c2f1ada39bc1e2877b00b235c2617c13515ca04dc2418d4e8763157c24043a587620e941d38b5c87632d2c1d88c2e99071df43bf8c6897a7074c3294b85970a419c0ce88c2970b05440d488c296ef4014930845b24992b4e3c087070eed2a468a4845b1f6527ce22d90bc8a1b0e6c34987810e0e143206ad22d227a08ac87d40c181aa03043e549c58e061e54748876d0ece1804467c7570d09192e1c48b6f119e2d843258b63138a00441958795081127161c88b74919f233c1cb8b74919f0e24008879516ea10241d188cf16c5263e20e849c8dbb16444f9468985aa1b721c9c0c7131d0e2e344838b170a0e345bb438b87160e4c5bc4891882220ac71386331bd91a261c78688874334045bd83a119f522064408bd30d222f92440c6930d1e2f423cdc68f0d26337a394cc8302af0a8c0ab8c868dc7194c32887110dc51a5634a8a91242a1aa490b4695a432488435f92268aaf025c09444e989d24f9c76c910c89d3420485781ff20dd0c562aa861a8193032469986fd1f0d032669a95990e0e0324569854f062a3e1c373840107121c9c47785b91d6a1d3c3a987691a0a218c081c2bd11cd03260648d7316fd032606481031a610a6606385610d29040e318862f18164f0468c40c989d233f438480d3062a3e1c37383fd0712271c4e280c91a52150439488ef104e0b7c14c80c711021e6c16340c98aae032408144e99a6a036c18a871708020ff414a84e91a62195c3be91f6862b3e1c37383fd052a34c4605831f062a18c45698cfd077e0edc06d92cf16fe34d468284e91a8e1c1c3be889125553e1e14a8fcb25c63e1a7e5c40128ba3e1e7e58f869feb3fd4391871f24453fd6917872124493f560d2819920c53e1e7fa83fd080209bc1c48f870eda477c83f8fd523b13fd67fd83fd059210046418ff520fe414c200876d1fab271c4e28fd4a0ff18a438e87451a653fd68528201041a44b47fa91faa0a74274100820d224a) (q (ReplayFast.packedGroup 6 0x501443782790a1e1c2c245853501ae0e5405789a31312265c48a87530b1e135c2a48902872b02ac2e785d50832269434f8ea50729122e38580ab00b64a5499b80750b32039c394848b1dda26646bd448b80b6268c4cb848b13011666055805b072a16647768cdc8a1f02ac64b8983130a35ec27b9337072909e61c491810e1e260c4c280ae84ef09dc1c483910736085449f8c7684ef269c0418215108609dc13c842f0ea616642c784d70a1e04e4558450f81561c2c5fc8d430a8e15245b28ab71586245c48a86fb14f110be09c8ab2872b08541ca842f19150e563a985990b1e0e546e38aba872b135c3a9805b0a92143ca208c93113e0e1e346877084f3085437880e3252a4cdc03a8395070e09e213bc21507ae035c94a92b5266e01d404483cd05a223ec47b82770e0e328c65289dd18ed23ee06b859f1a9a0a7c56c937491ef335c1c38ce0908702ac15347ab89a22aea3cdc3ad09151ca64cd899d1af62aea287c05b2526243440485490a1e523c2ccc99713322322287c99b133a2322217c215015632a44c68989195e328c6528d7b156610bc1c4893f230110be385805b091610bc63b44919362007a217c86f21450e5609c8ab8870f016c264838710e221dc44f890b2882144424587730ea631da1c3c4870992163c02d93ff095a1a4c2878515282a31da153c9a3134a232213bc05b0ea63ad448688090a8e09dc64889971332038c3da9295266e004403a8ccf1a1e04e46608849157109de02d94410992134c13b8c931336267466187b51092004413cc139157509de041933701c603744c28983003d0856041810f0b3e1d6472e88e7261a183c00f84f3016204241bd40ab8156085413b89a7054609e424884dd0b420e543ca8011070e0a9c1cb8cf6870f016c188884511de16e41c38729085e2abc2678ce2870f4c3449f8389070e0ece4d789b111910e56151849109ba39bc93585af0a4a14ec1d9839502ae022494a43b3a4de0a9a1cac4c5085e00444188395076626bc4d8905c885f016c55f8d571086338a1d9c62f00b623dc8f283171eba2ae21cac05b19563294657897d19450e1e2a5805b108a18bc477899110e216e43a9838519490a9e02d8cf719e633849b18cd684f31c2c3848cf684ef0854055827700220a8c64d849100b6137464c8c9304f22ac464e831d099e18bc2a5868d07660f9c42c42798546326c248805b0aba327464f8c9084ef02ac3ca8ebf0546327464d8707288a32542488ab100b61c641da8c90842b0a8c05585a100b608545b08c9b00b2324210ac2a3092202ac02d827904ee33cc1538ac31d7e15740088cf70b56335c10a84e326c63382153c491088e0a8c2d0813300221e54a2285af084e33a445a8cd70cae3fac1c34277854612442d0805b004e1e5475f93f7288a16bc26282770e12152c31782a715762af45938ab8854f18bc069859900b60a9c6678cd1086223ea153c05b00b109e6151849100b62dcc5b8870904f200443ca8ebf288a0e54540427985462dcc3848b710922016c188884511de09e454082a716e90e565b683b516d10a9e068805b0e120c4442288ef0b7221c42a5839710b20e145578f230d0e2dac5af842f0f5509e62dc887116e20a8c5b984910aba2dd42d5838509c62daa10ac395073a3272055c215054e168402d80ab00221ed45ba805919b102ae15385a10f361ca44e28b7501c64a5403a849100b6137467a8ce304f218bc76c80aa938b016c4d5c3d700dd1e6e37882a70f36004402d806f16e90a9e1518cf6842b0a9c10a43858862133c346943529250a9e46582a7135627141c28010938b232c4d582a7054612c456149ab854e04cc008879b8f2a192e1de8d7684ef016c13b450d8b2233e2153c6f111963cc45b1875305462dcc54084910a9a111c2d0805b239a192c4c8830b063a00443ca83bd081109de679805919a9085610a85a10e5209dc94c82a3158633cc75f82a71ea21a3c00882970cae3fac27182790d4646d213bc27700223afc3da8385150109de2d0872907360f5c38b805b25321244013854b0f360a9c7a882551fd61314271831b04ee143466f479b95822a0455f84dd099e2aea10ac79b0546085472b84910b421ca41cd83d7042a016c0138b710d1e21623cdc0110f2a2714195840d25321e542d782a309221684394805b09c60a54053879b0d4610ac32b8b76842b08544d3c9a71356232210ac0e3252a16843948215098a4c94347805b092216bc267879500220e6c42c84dd19c12166383831d10b22b4a10ac0750b421ca4347805b09220b6415181f1199600443ca83bf0b5e3c6491f9167074e08541138cad237e4424317928b24c1332e248805b07362afc656875309ba34646704abf87363d6a47dc4eb11f5233e315801090f31c2c4ee48438862131c13c86911b3a21e45f947ed81120f321e3c0d7078d124694c8cc125320a8c66585a100b601645b38993132a2322127c24f049a32121c2c5a100b62ae41e280591585016e467805b157e1dec2d6884280b7233c3bd805b0b5e0e142718ce2870b2afc3c0877d070a004202dc05b119e1dec7b3405b957e34f4008805b0efa0e163bd88cf24d61494291851d0b5e51147378447157e1c5c2cd87ed116a10ac71d8feb20cd016e467877b288a10c455f854b19d633d4666862f1a8a121c20e859100b6) (ReplayFast.packedGroup 6 0x286c73886510d3a18c43468a0500e2013c8004363928e009c1abc77d143507ce11d8a1d027e340c1b187ed06ae07ca1b1c4c914110d5e2c78a0883e7287451087070ea6340c2a3890307460e9c0f942e18aa6278a097c12f0fbe247a0f9c9d70de226ea097ca1b0476287443f823b143a20bc4eb831701a21c241aa801d0bb20ac43b9854f027e16542ea880b1536281421882e103e60224350812f26f63d4c78b83571e7104be2ea85d90bba173c2e3812e85c304fc11d8a1d0a9e1dcc41789d7062e202c5028431153603442ca85d50bb217742e785c709f626ec04482910d4209940b082e1025f1dec097884685c30c5c06887090a9e4dec1708ee106c63d4a350c38914421d4c3be899089f728744eb8709027e17542e780190422061c35086910b2a2a6c502915b220e3d8c21884cf0452222c27d482f8ee608ec50e8355027e17542e7882f088e2a6c43f86f1137607cc350869122b60784008487f928e28843be8026907b043441e482f847628742a78a05101704fc11d8e711426134450e868314421d4c3469493121a2024a208a088ee708ec50e813f082a105c314862f140a39c40368a1308fe154c5078a090b1a1dca3f6c027128d155629e880a84771f3c2aa823b144115563f682a3047604fc3a987cf1426247c2a488ef128e15544eb870b0746284c09f85d50bb217742e785c71412163c43f8a1a8eeb1dd438745558b3e038c41785550abe283c50286f113761a4c3828a0891df1fb411d87cf123e0a8c09a8a1290ff211ca0c47ed854608ec09f82ab0fd9205620a948712a51fb620a8a13290e283c2c68a0914361dce24389ad144108ee151887f102a1fb411d813f125a23bc5398487021a165420a85d50bb217742e785c70ea6395452c8bff120e1dcc4138a6691df1fb451f487f8fda08ec79782a3125920d6186828107f520563f682a312ad1fb609f87ed026e257c20a948712a620542688649113e16e44b1882787221caa40ac78712c51fb63f6823b027e1054a438f2f126e24a41c888150c92227c2dc872b1261205609f84d112611fb63c3859f04760f5c1aa893715b21f4606b92b50eeb1fb494a423b827217642ee85c7047617542e7926d0ee7211c53347278dfa0d1c3a24705883a150c572866501de20d211dc13304760a8c382423b8ee60e443a9813f054608ec487949b252604e44e386f113b508ee20a9487027e0a8c7568773072216543e9881502721c9c27589a50fa228a4218877513b6038c3789295138e01d4349823a8fa3157c41789db061e3d54533477581a24c9c9494773854604e4539472b8ea61a343ba4727882a521c52c47058272255a09fc13f14a9106e2cd8113166504fe09f89270836282c488897d123225a409f89270836282c4be884313da1c9c4ec87530b6e2424385830f01a21c143e888ef0b2e10542a78bb10e561b9c7488a4909d6222c087811d016e03dc228929914491c9e4be870510fe23bc4b4813f124e106c505841501c61dcc529831d0e0e153c39386e71d222924087811d016e4a6451b856f14491dce38888f68e0b25f44b4841b141616e44c08951108627b43a983911d7a4a4c3b98a5313b21c142ad882690871d644214981827e249c20d8133141525f609f8927083625f450545558aaa1c449d3497d827229324b4c41b141629543c28a50922304cc4a8413f8836282c09f895112222934737877b00de24661518a528e8f044c1e7413f922229342ae859b01ae4e9c48c89d90e8e4a54176813e92332444526855d01ae166c1688f2f15a1244620d8a0b250a04dc4a848438b3e045c599441b88361d646c0884291f7166c72e44fd867e4b8a20dc41b149a1e5493585af0a4a210c226c0992529106e3e78a5311f6276438489ed0b26151c5d0895114aa1d4c1d1877f0ee6241c484890d0c82226c3ea880912222924275858d0c921314a0280b7018e13fc27e8927062e0344768888b0c52113420d8a2492232e84881895091f71ed442148f78b36156c9d348878b9e006414982950305210e5d08950905f1c44413c59f01c64e9a3d9c66d29551ea669a838d1b491dc66e786911a2d17261c78da88b3331c43c48c6c883f406c3919016877f091c975435d8bca116c01442e38f26166216fc595090e223c9be42af8a7e0abc2b74165898e10c42758591083a4c1c3d4415f8efe1e2469c401b82ca057c19f801a85370b04a2e92e282bf0efc1dd815f07820a6c14a808302fe23240a489f500da09e214dc01b02c9057e1a187930dfa203420686ff0e8a171414a91791f82057a0b2c3bf078226d44d988c8827f15744178f5080673e440ca906280370eec1e083890ee223242e4891112d227444db85970e161d4c4de8d73220624644e192f501a20c4c2a1801b07fe0d0c4e6813f2526264401989090322207c63f40338292053c0199092827f1df44e44033829242cc1ad9448803716442a184eb062603440a68149027e006c1688aa3128621fc44380b7104e1ecc16f82e301ee0a6c0b2804f06ba063c019841f21311dc6087811d02fe0b0c1ff87299cfe1db22ccc3430819143e287905101ea3e0a287c0f101de3f32245c0831fd90e56318839487671e4c204439589a236ba13cc1d5274a077213bc1170eb20eec096840906ee0de47e49416815f0ecc4d38277002202ac02d82150f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c2ae93a70bb21c542d5810f01ae167c2ae93a7025604a4176809d26d50b8643a8909070909de09782e104ee02e4037813f0766210c4f487b513aa1c24288886f13711446266843113fa2e3c349856d0ad50ece05c83b30776503441885250a221c5c2e785c729f61942288c415082e11e404e847e876701bc13b80b9027e27f438387b510de27544dc879b13d50b86097806f10862794288806f025e210c05c813f01ae4ad494a838900ea0b844f48d0f13f90b8605c871705c10aae349839b0eed09de05c87171a0602e43bf806f13fa1dec13b423b8272251a097c2ab027e04bc4af85d501721a0c03789450b9e258c34e868d04750aae09780b907661c5c1558798876701bc4a2813f025e257c05c87170766258c3cc868d27063974489801d0032250418b837f1e5504be03788fb1289045e099891a817302e4151812e817302e42a48a13022e2e844ab45498172045c03789f712ae04cc257c8e91259045e09782a300de02e42cf8e5d13ed02e609780b9101612bc08b81391e5e24da08bc815022e04fc24385a10baa17642ee85cf0b8e29ec51088471d820eeca4e812d126e274c03a8549292e4db4a1f481580de27f2288c139123512be09780b91016205409f806f10f213242c78487082a21fca3e85110eee0e24a4389ef095e01d4642487f8d1a27e243cc5a10baa17642ee85cf0b8e211c4fc4815908602e2288c4c90b1e144428a85a726da2fca405c06f108627aa05cc12f0172205409a81371015205609780b9102a04dc50d8135055624c242ec3b9292120562ea85cf027e132405c85a1082a17642ee85c7108e205409a8137123e288472a8c61141e20be44f8648904f318446a4815974202e62d0806f027e17542ec85dd0b9e171c4a2895f108e02e434e89630d1a1e4c11dcf6f1cb902e600e8019017225044a7813f12c617642ee85c70b4217542e7895f108e132411d43b38baa173c34e40b992be04fc4a783b3128e17642ee85c70b4217542e788470992258c34688150c92229446d80b912790ece0378945066e0edc1d9480b94120aac49247a38abe11fa2ccc6331ff108ee385894712be20541cb868d0f461922097c06f13f604bc11d83c70b3225823c6c13714391666097878d0b3229aa11dc23b0f1a29aa3f6c2d915a11e3603788fb13f508ee09f806f13f604bc4e78a43047625842ccc1370556287211dcec1143a29f416c887913c104be03789fb11f629ac499813512c201bc42189fa80df17642ee85c7047604bc53b85d50b9e1e344238a6b00de16644b08a7d0ea604fc3da886f13c2273c52183a319f91e3611d812f00de166422689608ee71a34913456b8ad64d42394c059147d04be0978599974201ba27dd1392232081c83d43e5a266444c103907482cb0f94935412f80de04bc0b2844d8f2a188c1f2c5af0a4a11320b2c95f047601bc09787950b5a2a6c45a87950b5a252c3178ebf1226006449c8071009e400c3be8962825f04fc097895712be1e242a389630ea61a34a49890d1012523c4a7412f86aa00742ec806f0f6a0ac4087823b0b9e171c00c812f0ca206140b294051b02233415f872907fe1d842018c85012a55b405788a9223e25ec340897486af320c2cc416582fe01ba097c06f067e05fa037c23b025e01bc0b28357027e39c41f240f7a69e03da1f2c4fb0f1628fc2658a731d7a1a3448588db01720f9227dce7114cd0f9673889a486af05942a3812f0f1a01bc11d813f05c20f941ab948f09a229021abc5470f1a510425642e180d60e4c7394165847604bc0b2813f00de0b8452f8a7714d617542ec85dd0b9e171c42384d106ad059694c806f825e08ec0b2806e895b04e449243e5913e16e475e877286af192444f85b9104e29f20f9c13912610596097816506ae0f9411d81f3027d0f961ab823b153604fc2ea85c70d0a02ac13f84ad07ca28d4340862f254602948d944ad84fe1e2c75e868d1216236c2568a2309964d92256c4cf12cd0d5e6c0874f047604fc2ca8415145a29dc53d84310a961e041c88ebd0e0e2424485890d113621dc5208487098e350425689cb00ea1bc494a8719019a32d442e86e709d63a4452e41658b4204bc11d816512be29dc53d878100b229020b2c12f047604fc0b281f3946229f43c28827121621dc47a8a4282cb04bc09f878b02ca252c4b184cf1eba253a0b2cd29025d01be09f81f300de28c45148547146a3af44868809291e288a037c16509f604fc0f98545291e227c43889bf00ea04bc11d806f06ae4dc409c893280df1514a47889f0b723af443889bf00ea01bc9b88773827224da037c545291e227c43889bf00ea04e409b89132aba105472a937100de254a27dc13f02ca07cc097823b09f51a8689e919303fe48aa27dc4cd082a290c27d889f0c9204e451d8e55124913ee2dc8ebd1aad0d8e065850a82cb28fc11d813f03e604bc263848714d610c4037895702ca4a5403a84ad10ee242c1b1416594d6152c2ca8525019a038c0b289da86c73af4539416593c61c240b28a5886af04dc4b041f3847604bc0f98d0314d507ce3c6878114e504be11d8a1d14420d5c09f823b143a07cc5098a2106c61c1c3a9859b025e13ec73980d70aba28145048ad10862131c24386f126a21a4c4dd44fb827e08ec50e81f31426288409789710baa173c2e38019123e) (ReplayFast.packedGroup 6 0x2c75b8189037a06fc72d8ee3004618345ad84730fee1acc3df8edd013e39ec01794d2825704ac05e813100163adc18585830b02100476b8379024639ec9458ee3034e0a5408f85290a5654c41d282d1060630441d4927a825702f4343813100163adc185857f0a4e14ac28e8ef502561dbc76b8247027e06fc945841b1cf6130c72d8107034a03d452b413f8a3a3bd40958247061614a4771874b034e1c8c14a882a825704ac343800b1d6e15fc29381bf2516130c31c412b8a523bd4185851d1dc61d2c39186b11ca102f6293857f0d0e09e40958131017a16ec09580bd0262002c75b95250c3e3b8c0d3813e8c7304c40058eb7061614a428e8ef50c72549430f8ee30e96069c3918c728c7304c42ddce5b034a04fe62f8c110d2231c205ec00b1d6e06240de81bf1cb63b8c01185e90c1a2d6c3fc8899027e02f477a413f80163adc0de8e5b025604c4769830b0b0616042bf852b0a3a041c1f580f50b76100409f8a928b77345c6e786911bc10f6622e8edc854303d4190412b8d0e15fc2938279025604c4769800b1d6e0a8477181a70c1a0f642dd868d0c7206f41f58c048c73069c239c5e909da11ca2ddc1311da60fac68643d985423b8c30681a70bd2002c75b84ed0d261a3c1ec81bd08e7396c0118b5b0ff2226431c863b0e42111c22d8ef3262a3b6a1ecc1a718b50a86098800b1d6e187c0df95251cb60694604951c848f04c4769800b1d6e0fb412382a10c3e06fca928e5b034a30143498c3485431dec18585290a3a3b8c3a587232a1a3452123c687054104ae343800b1d6e0c2c2bf85270a5214740958ed708023bd412384c325163b8c3a585e9034e1c8c30686b10c7220ac45c81bd0fe21ebc72d424782563b5c2008ef500163adc18585830a5214ac28e82470252006c94586930d1e3b8c3a587231c71091e0958ed70262220428e840124d63bd40648783170104ae34381310b061604295838906f204ac12383a705422df43468b80854315fc29382798986027c25d424796f21a3c5cf413185263b4c0058eb7048a3b5c1ec85830a56091c0988e7b0a4e15fc12484c31dde048c5d48d07176505a672d80231d92067c185815103ba09e4774882104121fdc0b487bf005a014213cc00b1d6e187c01184ed0e9a17dc76d85f502b21fd43fb88370f7e0ca4000871728cd05a60cf830b02a2054c3fa87f1106e2064190828305a2084413c40b9888e116c2138eda80af116c625400b89da23dc47787f70f7e015c76d802b00160b54766814f017200f472d803102d102e676988ef00ae3b6c0158e7b0542028476483eb040e087405c42a191de015c76d802b1cf600d43fb87bf1cb605a60c694d2801723bc02b8edb00561fdc3df87ef0fb24b540c6800b1cb600c40b382a11cf6087476480a502d10a8672d8edb013205a602a84551db9002e0508ec90016087443f400b82d2059c2dd800b006a0a8473d8ecd029e00f202bc7f911321fdc3df818d09da242c76e88fb1dc611cc4768e5b088e008c01880f500ad242e276846f1dc6536c21386111de6111c390863c91f713b43a68ee90c221afc31d8639088e1c8498a8ef291df063427688ef09da23de2fa85ef1db61d3477448ef92fe05540158edb0e9a21e4769487f812a39ea01ec4ef09e600f243ec8791d5e081474c4879841a080477448778a3a532a26dc49509b5212e30a94e70d2f212c34b485983ca014228bc5170f6d215625394e710061f2403d484390623712419c5c10b861a7a418cd571c550dbe1b78e66877706f41dd44db8fda115442a887d09b520563cc87370ed5202e40591b50d7a46e2405c6ab0d6246ca1c0c45b1fed078e191838105a2078a403c5371bf50e861c583a08c5b1354316459f8efa167a0a0c02b02811e9e2f887a68fdb17b478847d580c2366a387c6cb1cd515562c7855485b307fc16c40298be200a2033c0e500cd1a0e536806e8ccb3a24037465f81a251b2316c54117e916de26593ec8b3f132c7ae456b8f12201a2a4c5912741144602f883280cf019c50c44af873a18b2216c0cb29a9106e30f81c31f9654a219ac33508090f1e0798056828317d42168140877701046ae43b38e9a50b464642ed84c252e216cc21700e6197a13bc27705b22fdc0d681ab1f4d0b6613b8f9f21ba06bc875427784ee0b640ca81971fa10b6613b8fbb033a45ea13bc193033606647e1413f8b3e162c295812a825f17bca53411781de413207bc35718dd02e60c5828310364adc96492670b6635aa04ec3bb01165032037c0f700de027405c87171742284c681802680df01bc3ac841b00de02740998137095d03de47d806f813a2e84037877b013a009c05c406f80de04bc07b809d13ee27947378116825f01bc07b89e5026e027207bcba1013b02e404e806f05b2246c13b89e5063a04bc6c0874f0a9e04fc20a841713fa1e041768525019a038c4ea93ad13f20e5c2db80b70d1a264448488590c521f5407b89e885db01bc16c827713ca02e44fe8781025e043c09f870f02520e2403a89f91bca27aa13bc12f00de09dc16c844d13ed0b66421812e813b04bc2cf80b90e2e035c04e82d90aba1fb216cc12f013a3b0406b82770b3e02e438b813f142629cc383878105b20f1c56889c70ac20aac3498a29121621dc3328a3e813b04bc13b806f13ee173c05c871701ae)) (q (ReplayFast.packedGroup 6 0x21e627493e7041a4f4a42fc1cd25ad210645e8d990ed120860e5840c8feb0d0c9ce47d99eee31ec3b447cd998e337466784d3198507b633081ec8dcb1b94a388b7f074e2f823d8c59518851ebe10e90d68ef32d7409a8aac8ddb002c7ac82311d091b96a388b9c8dbf023ca12466389aa263a31ec8770c4518e631c80ef01e23eaa31ccf7f01ea41021b3c75303c20e9c1b393928c17199c95c45f3890e15222e6c5cd0f610e961d28c0286af0d5c6378c6b0f0631ca131cb4904c63002156c2ad0dc917c62b09310894712ec25e868700ea128c3bc40638696018c07f43ab98f21b421d0c27f04f630321c5c38b074217c41cf83ab172917c65f88b868b77160454c85ba8b7f44ac896871d224916ee18c830d15cd16062c08a9d15322aaa2c0c581182a0c5c61e4581861e2a6460e41e580a20794a8045178bd206a493344f18bfa0724329447381ea2b22211c55f08f50a1e0ff821705b24ea4143441ba71616aa1f4ced527b614f42a18b3a87b713a402d43039f420c0c87a43d9845208c487c43c78c06509a1ddcfbd033a462a181c1a920c50a864b9806e851b138c99e427999ce336c3468cea84c730441d78b46848f1d94167416d844a0a1a0b4cea3033e3c6a0a3c1970441040625a826281e7111c014409f85d60974a9840578c42097c0c3403d836e5492005c00b1d3205a41628ef305723b3436f82bf1d9e03cc764814909da015c0c4816d0e9a3b6c2f8809f007a54d40db8e7b1dc63adc11087210ffa2274376409f848e002c74c8169057e3b3c1628ef31cb6051c77181010e42027c06380f5162d051e0058e9902d20b1477984ed02da1d3476d85f1081e015c15c8ecd0dbe051c0798ec9029206e40958eb71dde185409887fd112a196ca3a424780ae002c74c8169058a3bcc276816d0e9a3b6c2f8840f05723b3436f8147057e052427884ef0a52147438b87490bf21bb40dc812b0cb6238c75b8eef0c2a16fa0b6c00b1d3205a4082c2c50b021daa02bc00b1d3205a415f8ecf058a3b4c0798ec925f6015c774820b01e63b240058e992a6a09540d68ee2820313b4293851d259611fa079c00b1d3203cc3d680a11cb6002c74c80f3058a3a4c0108189036607140e48eb71d9e3b8c018861102023b6c22d83c70f6e4b540b682d505763b32080c03100163a641628e93004213b496f844705760f1c28b8ecc81e702840058e9909da3bcc0798057031206cc0e281c91d6e3b3c77185e50e424b2c77186111cb600c40058e991db6116c31e88b725aa05b416a82b91d99015e0058e991de6396c29385290a3a4afc15f92e31db63b3c2fe8ee30e9211fc39081b100ad03ce0058e9901e63b3c0e2810125ae3b8a080ce9300163a640798ecf038a4afc76d84f9014214ac28e81010a4e1474050862908fe396c76d845b09da03bc58840f38142396c749802100163a64276852b0a3a0c2c0798105048e06240d981c91d6e3b8c01886110bca1c842118edb25be111c42f42478142396c079800b1d3213b495f8edb09f22a940cc81b11d6e565c77142218c2235aa0f1c5e90322184431d41698b06047209fc28d02720002098c21f152d04ae30c813e80571fc45ad400b801600ac05cc51d014a16aa04fc4ed0171002e098816903c6396c011812b013e17cc015800b1d9e05643fb87bf1d2e3b8c04b8e7b005e02941ec805483c7028401541698056078c0b48ee283c704c4095800b1d2e3b3a0b4c1a90142396a0aac2eb29d9054e0c78db08263027c37385810ecd04ae04f86e70056002c767858108061d9a04fcef300163b3c2c188cc80573b240158ee303463b4c103800b1d9e095419f83ef002100ae769820700b63bd40058ecf0e7a00ac75b818b04aa0cfc055879880573b4c103800b1d9e070412a81a11cb654a41758ed707b64012005c00b1d6e3b4c04f8ec907d2081c0cf812b00561fd43f8883710320a0c10881311cf6088476b801104aa106c72d80f502d104fe27884ef0bee32da098c61f1da63b241f4866325d60b440e1832101ea396a015c09f1d92067c769820702a6055401585ef1dd104ae04f8ec9033e3b4c10383e91dc617a40aa87f1103204ac77486c1051904ae04f8ec9033e3b4c1038ee30bd205543f8881907d2002c75b828d05061ad41088eef017b1884696402b89da00ac3a68eda813f002c75b814b09e213bc04f8eef0c420eec72d8023034a04ac1eb80bd0cce177c2f085f70bfe05647718ef30fea1c8441b80f5065102f609583d700163adc04f8eef0776396c0d2802302623b4c43c81530fea20dc09f81bf017a557a09fc00b1d6e027c77783bb1cb6008c0d2812b1da621e40a987f525de210441b83d709e213cc771813f1db6091c77987212a26078c766424789da536a09fc00b1d6e027c77783bb1cb6008c0d28ed310f2054c3fb87cd1dd2116c3f68edd013239ec0178c0e82573b4c1f5800b1d6e027c77783bb1cb618840a5830b09e213bc29385290a3a04ac33385df0bee17fc3008ee31de61d2476d847f0e42116c6db412b9da621e400840bd85a20a8204fc00b1d6e04fc05e928b077e3b8c30581a7013e3b74359809b08e502f609f812b017a1a1c0988ed300163adc2bf85271cf6130c13c8ee30c3e549472d81a5048d09e6293857f0d0e130c73d813f025602f40988ed3034e091e1f5891c827f) (q (ReplayFast.packedGroup 6 0x37645088a131bba05bc8c983a1245a1a3435a86af1b924894915808d1d024e6c7e98db31b7e1bec98a847592ea37421d0c2590dfa1db400888c50c0610da125c33d1ac648241e782d1137e2c1459c8b3d074205be108824d047e092c122922d227a40c487d868b0d1a00d4039816f00f50e868c9918305020cec553433d937e2eb44ab8955173a2f745f0839124120f3c168833d23260a044b38b56867b0844126823f04960914916913d206243ec345868d006a01cc0b7807c86370c6c5468bad173a2f745f08bdf07223af418e890f0fa63d545b7431b804e159a064c0c90546032406d831b067a16b49358551084e484c9fb88b50d46195c916922508ca224402c841d1c12346c3478e0c863716b49358551084e484c4ef831b23c20d944e580f5014e3f8a1b3cbcd17b610745e0433d85260d944e09192863749ac2d6833f08ea271a064c0db0636032414982e281930c6c372920907aa0cdc20680c90fb244f44be833d245a1a3c6d081e119d90cf641988c510190c6e18d833d0526464c205840d077a0d9c725833f18d609f4677436780b238946c88e21163e356c353833f0c62314219eca8d173a2f745f08bdf067a192c5c6433d8d4e0c5c31891e1067e2d5a18dc31b13a201647128d911a3e1c1c086836719a50c6e5ce8b7f0fb24efc5b740db9cde299418d856301b6358c904929b079d036e18d85631e963d3c5d68b9d17c20e4490483cf01b60cf494386f90c3a0e8493e431b937e0c6c6b180272412393c6ed8e231c96368c5348a6b021a33bc283868104fe390491591930e560a44126824b1c6a31ac9ad8e81244a18cc702431b937e2eb45ce8bdd17c22f7c1c88ebd121e1f4c5b7827f1eaa464c18d829116ad27463ec913d1313368c4c48d32939f18cc41549cda426272e5448a8b083a2a1a4e4c027026616b4a22926b084e156c9098b171646107459a49c58b5a511493584270ab6484c6db8dc3083a37524e1c9b9242517264e289c30b9237824e3c659244927165d78be507222e7a4e1c39d075235f24e0c33f0b5a49ac1e285af08ea489432c889100b220ac0d781a3032e3f8c8598c8921f526fe1e886e5241126f66bf8027172926ee0138a84937354f45d3472b8ea61ec4483872a936f4a4c64d92ab16c126d6940876b1b3213a24d9c68d1a4d056ea93815a935b36d420e8dc0934f269c347868d1a19269e6e586931a250eb61d383ad1a7d26761ff840122e525ee037808b0d0522ee31a8e028c9f1c848c5446b88d6193a267c39b07222de21c2c4cf0c5e1a3436b88d510e216e41c242ab85561a4c45d48278f06209a403c4bb1d611d0e29287428b770f5c2dd44db804a136a3adc52b100d144e0ce85128a2f008c28b42ad8eb60ab23f6c0250fd905ee4bd817a862b1bec18a482789a2209a4cdc4150531259e1a38c2e90c71d64431403781ce00da3d4c9670f5126660398d6c932f17a4523498f8b8a1db24c6c04d1709250601c84809097129c11b884a91f34f8c4a0827b19e5231e47c8487118d247e20b8419123d26260f08cee92ff4774890823120490c1607281770609231e26388c6926725fc4994985879e2bdc904416f9ad205ba3a4c71106621d223a1c53717fa07043a141638e3234c40b18c68930312f4037497f861e0c6460c497d9b4a34d40f08cf092f7052c0a6826492f301bca114975883a484a4b9c6e70aa925c631f9401000125a629285370e85259e1cd83911a09257e12881d4820f036402e810692a72e5c20e8b9882b714e40ad8f56906b07e441a4951831a31b21e4c3c91e5125069f18c6e927310745df49378c0211f2408d01f10224432499cae3061a2a9a2ccc4cf0b3124c696a88509253062c85544618ac201ac23048e189ae134c6fe481390262382232c465125238b43478d2488cb4fcc72340ed88ca03b442249298d261a34695479b8e161e6a1bbc5850b0e0dda493c5850ecd128e08687530752128a492c6b323150cf619e87111ae90e8603589c084e709cc1d0491d8bfa181c3a44573923a15ca48fc4c300dd24763c38d668ae7352c6eb45718ae215cc5e28a3b147223222b8cdbd0ae238644928bc5147628e46bd8139163915ce2b88e19026a299458e45719c3624745e2891f1b7a1e544948b1d019e387c2cb93f7078a16b4707926b1c3a379c34684cf086214ec383877d05c2222c2b98570923b247449889271c3524c64948b1d063a0c5c6de8d590f2a35e2493ce1f0efa1c1c49349299d7e36f449292851789249e26e92991c1e379ca1982e08be301ac2f84925923e04dc70c491f854638742588e1e923b0a8c70e4445899e0c7c4bc859886df097497542fd8ad20dba17dc2fb05fa11122b8c57126a11cae1d4872a8b331534027859892374bdc7c848959fc642cc0d49224910318d43848dae87cb0f9444a82011101225644a90aa923301ac2b093170a022982488c33f25f522de01788b7117e1f0c3df8079026a014a485c1970443087497f822091f7080488848f780621844a0148ef9f7a08047d448eda09207ec82148e3a272089480c437b8eb20dea45cc0251ae122763d0828a912b0f940fe9086910344cc0fd9188886f50844408437232522069e181fd212112ee20b8419097601ba43fce791ced21e673c876d119a1032274c4e910f221fc0fe820b20f121fe845820520d5) (ReplayFast.packedGroup 6 0x3aec06240d58c064bec42f81b928ee23148f0840d230603541338472818b00942f380b5aa365004a7540ada3263f8c7a58f4f2166008c0d080ad243a04bc91286cd08ba17a447b90fb0296038423e84150e9a18041d98535087e110401c9289018a29e495880b50dc2177a070c12f244a3f8c8598023015a487422e9193034217a436688f721f6323490980e1023240c43d98436825f02b48c985f7025e05041428436828317dc90e8685118a19ac91693730d760a1a097c0ad21663f8c7a58f4f2602484c08c84370f3e22f408987590b164cf42b441198bea48740f191930342008c2d089950282264c3e684d7283a101c09b8b66815b3f8c8c990b30342008c04c9031015a48942f480e10c023234223951b118a092c3e040e1a16617a47f1802f2326068401192131d76546c60787b70f8210dc96a8899028e53ac87d81eb245902b685991930bee11bc34288c5242619b491685f5227a10dca9c8ee4802b00540508015232602b40709535244a06b48f082c10ed903868c9922b014648743639535244a046403692bf01c2314a08cc497242612547ce40ada32600547a58f4f216602b40c4819f0346062c8f0922521f60104a9482f105de23641978070815b48ac8c990b30412005402b80a304aa487403686c71992134c66a40159fc604640978bfb244a05b40c4819d03621eb495f92e321f6478491792130b823fcc15982bf081e00941df913d2392416c818814500e602b41ae802f002905b65fd81491fc648ac0b680a508fa10549658553296a4c220b6c0a5012e4874818802f02d904be08c8fe300ae464c0978189035e4b5c912412f825e1a8418dce6110810b668f0840d230603d4583416d892e078c909802529421fb2097d1931fc648ac09792250d8205b490e82d908fa4b2c2a983e1050f33542648cde82db48ac91285e323261b0418d8447013240c4379828721f644f40f5922d29d61e840b6431ba32648ac91286c1092e3aec66442d9892e078c9098495198104fe01881e7026104be42f840d2306004208ccfe32456015c8598119232604fc0118209034204bc3fb87bf088e17bc16c921d0d8e000409c840685b3008c10481a1025e1fdc3df844705b104fe7f18119027d0b66a8d831a83a303d4000413f80ae42cc8c981a12456082409787f70f7e1fc440c813f0fde4b4c0e8913d05b20c6e04c903083a3464c10481a1025e1fc440c87f70f7e17bc0118057013240c401780510272101c14186af042222b4916413fa32648ac90e86c703c604fa08cd0b31fc648ac7a58f4f0232080c89e81d1031e0c6a0e8d22b21660464101913d1fc607442238203227a3b1491680231e963d3c04b9031005e01543db92d529ce0c6e87d823d021107460e88ec5245a053491584c50d5a078c25d831b242610a421385c303ea312428893088637078c916922b0d5a12546f5411982320746052921c823342cc7f18f4f098a0c6c90981d1031222540c781a5260217ec238846921f64784928861f0eb6046439a865083a317bc7f18023025e1fdc3fc87bf11320ce42e085fb0c0a4894917845d0d7e144c31d880f00aa43ec30691e1005a48b40e88a4486733f8c214844700aa00bc04b9030863742cc2f78fe300461b6c3f642d78c0639f2125c89929d648b20f1c45d08aa4894980921282d71cd4780412985ae4c62070c4952425033619e8a868077185c01d816a80af033402b40dd9b7e374420e8db2819b3d2c7a7934c81931a3438240578192043c02b926b0b5e149404c812880af03240878057019a01bc041824b03c648743ba80e101ba022449f90310636093491684a71496007a18dc08900de2aa498942819de237cc26a8e1084970f2407041e3819a032403780e101120294554905c819b03240419337011614d406e81e3097a03345318a6720b9078e20c8585003e545c3b440cd8192022c087812d071240c499b80e301ae033404184a500ae047c7a48f4d09c2078c108839f04960ce418d83a10a9a0eb48f080a523260a04219842b068e30a2219c347183110ae38592931212207c4458c7f086610d46b58d6900fd0eb618589330522460a1d0cd551b0e20d41878c47068e478218dc92d12564c24213831b24250ce6064808309c20e7c99b80e303c6035c19c8291232609fc057424b94e6092a1cfcdbf1422284c6d99309084e11d2127c24f0985078e1e692090f520e7c1d68d1083a306240e981d1038a06ec9128fe3216643ec2f494a72836078a02bc86f00ae038607086a3245a0e8434789b2874338dc3488d3480af21bc04187b5021e022c642868307421384125805714c64172125ca6f1c4a4c24213824b24250e86437808b0d064cdc06e8535010612f4260848d0d3e174400f40e19c663934351922d0d2634c202bc01b0d1e48b425a90310252038402b90fb0452087489e944723250e7e6d28d6f073e34d21b3c0bb1c950cf654f8b16867316ec1a991e086372c7c19c8b128497390c20e8e0682df2c3c41540db86561032064c0db019205bc15180db019205bc12589c9004e2712125c31b130a49aca2285ad049614ec215921306ce0e84283831d067a4782283cbcb12722f621d0c95317350cf61c8875313220cb432c431ba88a16b421589c2849751142d6842b139905be18d89bf067a358c90483cf05a2092c6b192090266)))) (q (q (ReplayFast.packedGroup 6 0x35433880a10d221a4c35b861c8d271a446f484a70c3b0294050861c8ce317dc74095548cdf43e49108191216105562fe81418282557a07bc0f70cba0884205840d04a2055232ec61f2895086610c8810850b0a148c5917303623ef2110c22121023ef40d4918a82d3097c205415b82b605a477e4651917240a20a0c61f2a4201240a045078472141a266c5a50bdd051610f865d099a0512210c0250bda0874a8d87b90f7e214c40e84210d020a0a29bc53715b904c610f92ff026115463e187b6807f00fc472421384263eca1ddc3bb032e06547ee4435806610d484045078ede34e223bcd170f063442178ce291b821e1c710428f982230343c18c0a82bf30ec61c8783187d050602386e281ab050406a8bfb002a057c0e28295273a30c20afc2f1028303540528693051e035414981410c4215420a0c28f0d26035400a829308ee025c44380a1052a057c02d876d0ed21bec37c831b0282161497a84690ba2123425f847d1dee117470144778a0e194494581bf08ed057e00a80d502be050407b830386060ff40d341418296187c0a045518ed219bc34f44778c321a8c34f88330ce24cac978428f81aa028400a805b0aa21a4c06a8097014a0a5414785071d8a10fc23485d108ee1b0c2d290af226e063c1148c0a851f03543498295014a005402d8551051e0c6c21f84690b4a058c634833703191a5e89091db0406425230ec61d1fb5154606a82930d250a3e349801501aa1da43ab8551014a141c328861928960a3c34f455181aa029406a8e610ed21d5c0098693002a025c0508293052a016c0af8469087e17442a885a5031e31a2349c67d0d2506360c690a521cd06360c6818f1faa42520c6cf91031a3f32349cc3100291a4687c90b1031e3f82328c651242e1af490a46518d861b2490f45078a0e486435592168a0f1adc3619226876332fc1d84235846a141c8ec818d2159189e806818f20291876855818f21e5185e858820322710c0e1819221205608e490046158c2a483422e8fd88c2b114c22a8fdc8bf70cc43a2448d891a487a2f7d215215606a47ed45e3814208aa2e8cf911fbe080c7d64551a0de418c114900c8a0f141c11a446988d2485a0d3c1a7215a3e440d89094834f15440d281a71fb915468ec81a91f99145e9109135046240aa289d12f214e080c90145078336064484a44bd830212d62e092e286070c0c0d48fe11eea08e47eb4303a162403411c90a6845708ac181446d88da06449108237205510fe21f90f6891b42b41019134845708ac0c8819d1f2111de8168475a01a080c80c44738bd206a4abd851688e31c44175874a845f3eb47f082311ee908ae8568fdd031e43d2113c22b045e43e41139138845744bc902822b21dd08d687a9063034e439a117c235045e435a236d0b1046e40321ecc3d921f2435c118901487b311b41ec822b205d11b689c8237203111a68998203215510fe831820321ad10d60c78fbc8867211c1d6442b83fe4482207c40f0316065c856440fa0c6068c87a44079cf252ea1f0c4d32415084e1f09019042640521f0c2170f5d0f6e18283d48793116ca8d43ad943629ec3c38a6687433df4618439f8b5a195a1aec1cd081a30c219ec6fd1861057e69b815f1a610ce614e870d0e96148431342f1a5c6181c3b640d581aa0bbe73c94bb0ed90b6632e884a850f06bc0ca90f4850b0a147ee81ab23b10a160d781ad1f9905ae30f874102d508664718219042e40ba125c209243d08861108f91035e42b2110c1a303423f72019c0330342062c7d041e3843e533a0cfd2b702b1031622d80c482db111c22a9301241d051630a86972a0105069cd92c10ed1035600a831b07b502b6145881b0f76534a02bc0f52049005602b801501aa028405640d5815a464c06a92fb2a6a06240db81cb244a43ec0518095243a40c48c180e18d9a088206ad193015a42cc051921d012a40c406a844700da03843ff92250d9a068c0a2843704a903860368095206248748599193245a4a0c35d84a701c248940d18c5a81c312ec03090b323263d2c7a7846d08ee05040cf818b23c243ec1788a0d0296234c29c40d5815a025481880a3243a42cc8c98c8d242603843ff92250d9a068c2298145227a10dc10b80d4828b1e7c0f58211132e43ea070c0952062487485991931e963d3c91686bb028a48940d180e1269a22f20a2c4bb2166464c0a08189033e062c8f090fb02960104a94801f00e24a2417480fb260505062fb921d232648b435d809520620a14070d193227a10dca5140d5a78a1fc4a7a40ad9fc602b406a92fb17f6180c0d981c5244a231487d91e1245a029490e86b3012e1f7c148903101ea08dc56a40d5815a3f8c859802301aa48740709225112a11742f48097206200bc097d56900a9038606a921d1fc642cc01180ad1e963d3c2fb88c50102545c142922d097619ac958913d0222046c82d80ef012e007c81884bf005a129c11880731dee01ec22387c50f76014a06ac0a5015b3f8c05680d5243a03844ae80d5243a3f8c070922508ba464c36692fb0fbe062424b9213004a179c47b90fb036a464c90e92250d9a0b647f140e1a5f60624301919310be06e487d88c5245a1aec098821f25aa205c8c1828a81ab4bec3ef81890c06464c7f180992062035491288c5245a038424b811986664b2a070cfe32426) (q (ReplayFast.packedGroup 6 0x3c94260408983ee109a032c02f03d9005600a80338066025c05e4033813600cc03280bd01120114a90809f01aa4bec0ad4089813e30c406a806525f6027c01980bd05da05a40af82210bee022404c927d086a189c1fb8a9482d3035403292fb006602f404f80452a82056e110815e813f00cc05e8065081a027c205406580ca0e8207bc61507590196032809b812a02f2032c03300ca02f4022809b0676061c93980d48137019405e809b14e232cc0ee840d01aa182c06a86ff017a00cc0a58099086a12ec1fb8dd91b6a0c542b9874d05e226b41f0409b806606e49ce4065806602f407b80951862019401980bd04c202340378253008a052c06a81c1036a026c04c930900b61d341f2847d081d019601980bd01ee4e74044808d02e20974130864d013210d48ba87191bb237845d78065075e47fa07bc25d081502f606a8033017a03dc05280a1046a056c0b492fb052e08bc0bd835706063ae20bdc0d5006602f407b815b052e08bc05280a1046a05a43cf92fb02f64a1ca408337034e0a3c28b86ab076105ee939818082d3052c30f85f72a42557c32992e700920a5c2118337062a1d320adc0f7014a08d405080d5017a4bec019814b04920914149815f02b617bc26682271c9a37642458bdd073a48047eb81a9214d056e06a80f7052600cc1248c31031a029411a80a1017a052c30f85f70ca619c42ef855f0c264a6c2af800d0a0e108c276874c81ef035407b879f017a4bec019868306ba086423b828f1d72056c11094ed066e10320adc61f0bee5484aaf8653008e0cdc388855f02b504ae23c807081ef016c06a80bd25f600cc0958169013606f4618835701ee08841348041077a05ea0dec033017a016c095816901aa4bec0de815f044249cc02083f9295a06142388268837b00cc05e805b02561fd20bdd273030905a6019825f037a00cc31080d50cce1a7412f81eb017a016c09592fb031a05a40af82210082028ca7e94ad046a1c44a42817a8257035497d814b0c3e17dc329865d0abe0634095891f0bbe4b04336866b04260aa428381790cdd141e30f8f010e5e3a3a095c5f70c3e199c095869c837b102c618412b8b3a18840a58ecb0fe606f43ad812a8763069c19c422f8c42199c124869e837b13842af82350c3504ae09387f302561cd43a092fc82eb188434c40bd806605d40df80a5017a0a4406a879f052a11dc28b86ab037625fc39181bd029649cc6188517045e08d40c480d50dfe32fc1d88507085239d4353840f0ca11aae11386b124311a9e3539210817b05d41488033017a0352353d027046244c2348cfad03f63e422e6cdb90efe36da219c9ad1ba505d606a803302ea1a0c1ae879f043211dc72f8eb886bb052c3338621106617342ef41758066052c06a817300b610cc48f8f7d18620d740ba866d0cd619a415482130cdf0eec00f417581aa00cc0ba84331efa30c448f817102960a743a187fb0eea22f41e782688c3b1e8c273435d83720d72219c03302ea052c06a866704be102c618818d0c3a171c219461d806605d406a86670296097c2058c31031a17e41a385068bc7148429994848a0f0a743a2440f9dee380c71084c71c650eee088858a806700cc207834707764e74207446d8f06287a207c03318623df4618829500650eb690a8fdb08b6482a019c3ad077600cc3fa815e8673514c6344033877600cc30e840e85035234140403381aa00cc33383390776035497d85e302bd0eee06a87ff00650eb606a80331d960d5c1d692fb081d0eb6618866706730a4c939869e850f043c3a34235882e10644c04033846a00cc14380d480670eec11a809b01aa00cc336814d18620eb419c834708d90fe645e866d07f111b60af829b081d08d601980d50f3a247c1dd866d029a1a4414a82931eda08d41a18338846b0d5c75c82350cde11b41fe90f5202a43bc35885068d2300cc06a879d123e0eec336814d18620ce4a3b85e3068e057a19cc6ff06710fe634285ff0ff50ce619c874487ef0fe41fb46139e8e3cdc7878e82877703543098032850f3994019409b87761b0a019c6ab01361a9c14380330d22052404c84bb12cd0d7639392fa850f00cc143809b01aa0d7461846c3a31e1ac48c5435d90424bea143c35d013630c436782870d850eee35c86cb24410a1e1dd82868d9f30c486f83bb0d874e341ab435d8066026c1ae8690850f0a1c7d046b78326065c8ec46ab813603540198f7d25f51a4606a92fb0065187697d80d487b34ff459d409b812e035401983d91eca035423b829125f500ce06a80330136187472f86a7012a07640ea83c70c4f1ce406a8e8f0d0918760198c3101363df221ac4350d6e1b3c8c74435a3121ae490c409b80660a54148809b08ed089e36486b72441063637a898e806706340198627081a0d0c1ab42139d463bf40fd800a831b00cc3138293051e026e04b83d88067026c01980a3012a10d41098267031a16948c786cf1a61026e313829301360284348861d031b1adc2d28d3081370f64113809b07fa0632349cc250f121dfc5a0461b853a186a313c15f0c4e1a4c353c21304ce11da349c095006510d68c4892921e5103e20790df28b2462a019c4350066437a313c0970c4d11de6b284770f1e1e1469a462782be1a4c31380a11ee9057e0af86a70f1e1e1463646a798d21e1c63846938bc6) (ReplayFast.packedGroup 6 0x2da404e8cce851302ac02d8b7119aa0274144425580360954153805b0156192429e943f09a2330427a8461199d0a9e055853d09ea016c664846119aa0a26a478cde84ab016c05586491572135c56042358436044c05580af16c216d47fe421b84361c64055853d0b1a016c385823519560e8ca0a84c919a908d6055853d0b1a016c11a85a7113e16e49498caa846b006c055858d09d6164c02d84c5199232ac66f9293087a241c11a80af16e108d63a9870b01a6043414484a28437086c645801b191e02ac29e805b046a2d844378c7526922434404943f192108d66458753015614f42c684eb0b26016c1a78309021a08d42d39457113e14643ed888f18c204942428a2b192508d64c184c50a19086e10d801b194202ac0578b63026a2304559421b8e16006c055853d0b1a016c1d1941509ae134466780ab09ea33042308ab9026a02bc5b44157811608d200dc01b0156163402d82a71052227c2dc80af02ae0b8c5b9821b270632b49a48135190e2b0c1de8334843702bc5b980ab00b626dc09a8cad11d22b0a0abc0ab0b1a016c1378295052609543058cb10d1e19e464387930eda25cc63e401b8156163402d82a71052229446d87170e0e167c18580af00365244202826f079a1a3c0ab401b8156163402d82a71052228c44d87070b3e0c2c10d86e90dd61b9c38b889f0b7213641eb853d0712350c9cf94150b7a1d3c3a8801b0d161dac1de885d07f619e4645881b0ad6113c14144bba78e02aa1a7cffd01550a9e15380b700b602ac65e8cd4854f0a9c67980ab0a7a163402d8cd509a610742aa85a70dce228c95d940516e212bc5608563069e4be2257c13501550a9e1eb80ab0b42016c05d8cd4811f501c0478c84815702ac15344a1895e12ea153c2a70a96268c4d288c90dfa2dbcab0801106861282153c05b19de0a9c5b7805919a5152e4d189a500b6031c2a58cd301fe1d742ba8cef00b22dba2a5c05b06820d240088cef250a26ac5b744a18f261d9c3a2876d0eae4e6c3424315882a1e4c9bf8314869719e4250429981864b6213cc2790156339213cc74b04f22db49b880751342267c02d8849011633142b886ab118e336a13cc299192a04dc13c8010853345ac09b88ce84f3152c5b686ab0ae226844cf8ceb026a0ebc3858abd0532336c26482790a8e1e5c674427999d6016c13c85bc85331aac2b8805b05321184185834f06963314674825509a622022a5c5711342267c02d886f0f6a122c6408c9519d6022c3cd8cda8533267c4d082990eba33a214cc2990fbe095214cc0c7133e268414c8cc50c6a152c2b8805b01fe19ec67284d32882228c44d927f0c5632523a5cabd1342267c4648f848e5f09bc39787348037006c0abc15710591d1e10581ff226a44ec39091208e871a840fe820b22c91d06796874121aa081483e4741840208348b245ef8bde46a48d986ad236917be2f786bf0d6646e22f7c5ef23551cd674686bb0d8e496a397c6b50d9a4952362c6b90d8a496a281c98d1186140c7cb472b840a401a393c6391f120814287470583e213a237cc5fd254919463288b3e89972bd45778cbd15d90e1e26583870d1a2354368408d811a25e237acb3516461ec459646438c86329a361c6c31b451bce08983788dbf43a48f6819d1f9d1b6e35f918a8da70b3c05882c88d9f3a1c48946c3a7be3692355c58f0b1a15c2353c0bb17911a963be80588d07368434186988d3f13ac16f46999b462e7402c8d908d07368c3be8da481a3357c7158e271bda3854068870b0c6641fa338c4851ee1186e0c4861a8cdf473c1ad914687b31a4c1ec465396761f9c546416f82de2d5a328c0bb1641189e5a281eb0985186e31a86d28c2b158432b4613829e3f02232c4f908c9182e41484d90c662bca0dec3c1037917be35491ac8a0f141c3c187891b5516de420843689ef16dc26b84f68b6f2c842688b1a8b3f13643178dae85e3168417887831b89103e7fa91e0870f132c1c3415b8efa056a0aac1b902a905ae0e0816a87a714fc1e943cd8f121fa211ac23526250c6626383cc81cf0c6407342818502103a1ddc4f3077503160d780c481cb039444943858efa0e122ccc7930fe915d60518095046a122a28bc19d11ed14366a48918811f0244037808e8a0f36a43bf8da689ef132459540338ef600ca181c27b060511c60998bc687f7262c4c392ae81bf04dc1fd40d781ae043c06387d101be0cbc96e80ff24f211c2267c8370f79133609c8135176512ee27b8774895f25b496c42538722094a071d29501c6321223bc0271bbd11c6378897b135110d64918dde87f704e454143f984ea09f460243f78a7a54521e6c41d0b220f321f1c41d15f90f8629f850c87432c241d08b3e879b10c446843b181de118a1d6c2fb04cd0e863c5878516850d766dc877d1b6d069e57b81a686774aec2cc4337aa9a09a2186c39d099d0c0e18683fa855f2c245858aff15fa2c042cf8aea81cf039c45583131aa10a3e61e8027169909864dd8b0884bb413c0778fc684a70ea41d38b7a848b170ca15422f934e1dc2113c04f055d08665a6950b1841084e6e18027174d069e0d394ff1aa5069e25781a6837b501c36f41a79df62e1a0c6c57526ce1a94250417b84ea16da071c0e3079905a60998be282b70e441f140d59156160205ec13317cd027e5f585aa8137))) (q (ReplayFast.packedGroup 6 0x33c02c877b24d616bc9fb88b50a3a38c432b8c67269a013c13e8d9f107a34bc14980a31f85104622693590b422994383877d00b22a2c4ef88b509c62d542228bce870f118c2269299078a4d642d083871bfe15c470086a517710e1e231844d25320f142cd80110c46277c3ca851d098a138c9a683871bee37b47068d8b177e1a043a9810d09210e1e2cd87950c4614749a6853b116a118c226929914ca0e1c5868def1882360c5da841109431df418f84aa870f277c2718463089a4a642d083871bf21a945db43878022118c340859b0f2a188c28e934d25320f1445a865713be131422685a114ca0e1c6c68c4d17822c640868631019e12443a787670ed217fc45e92e328ca0a4c4b78d1c8923164434f43878efa01645cb86590ea60e1a231c44d25320f149ac859b0b422994248859508c62ef46fe8e0b162a38246f58059019e13ac2a187070b22121c3bd926b0a3a4d346c483a90ea604342bc8bff0eaa1f9448393dc88c712442ca844d26b20f142cd8a650942394459f8e2717c639142a68591090e107427586230f2a22d428e8c6f269a013c6d384630ea6043496d44a18b361e54311851d269a4a641e288b50cae277c2629359002202944208365053616dc27494650cf218d4208871d2702318a248c01908c2293c24888c917a112461e2849108c2384c9ac8e2d083a38e45328b2b2532109c2d080590ef616bc45a865718b6013c31a905289234a642d08df51c1237ac26e93f7177a1dec02c446189c6277a22bcf15162e18cc555444f980e18c468d40bf803202fa217c1fd258901be8d9806f22f9041e00c855d0b56041c0519316883314cc48e4417923a4b8a20ac5070d8508e6100823887e747641f990ac87f70fec866820122b10fee106820520ed0fce0d28fdc87e3186c6c586331b4d0f361e686330c6238121e6c8bb1c95092e1e690ad0496462a1e6c3cd040e08348d943cda19a082c84443af83fa3e321ccd17d073246ca1cec39d03261adc0cb820b23e90e761ce9105035a43b21cec20b03fe435a1cdc20522210e660cd90e2871f09f42f7436397aa0164720434f8e0a004219ac36b08090c2612988a717650c0e25b8268847306947da42338032507a116c22d20da08cc11c906103d64282171ce230d02392a153c4cf06510a860df814085133aa4755858a84f31a9c5f1425583c23ae204fc097014a027a127c8770b5508ee274801083f343148648765219507ce3ac860e82ff4344912409186fa07e4181401980321054381836280df1c848dd401d86560ac200cc2a100de10642ea801d082e171c00c8091002205fcab68685067e4b8ca2d84e881230a84048825500de08ec230824f1cde09e414486ab012209540f98961128e25144b1894f1296351c3a98391115d093e0f986650f3108ee150809104aa07cc33286cf04f20a2411d409184aa07cc0378419003a105c2e3801905421374045897b098621bc04880112ada23143cc80c0812301bc20c84170122093a14cc741058a1db2144c1f3004e1e3213cc1f314d61ca44ab42558ef601bc2ea85d90bba173c2e3825527ee211a12ac25514ce1dec9fb806e84ab07cc2ea85d90bba173c2e385a1108e29dc3bf8a7a83e7106420b806f28b639fc0f9423584f20fbc1fa91da83e701bc2ce841909de007400c81f31cb255b20f9c01100de171c27492e3156a1f7c284834704aa08d43e7866503e60a245098a09140a283c35586631ca620a2144c27f04f346341f5917c84ab1f3c33281f30d0228242568a3e83e71f3c3328a1b03e6299a11ac7cf0cca10542ea85d90bba173c2e388470066286c5208a2d14ba0fc41f6919084371514a1e412588a63fa206bd1d5212e080489140c18e861a8488e8205237902be1f980328157048c4cc409d813a2de4684839d1a01027604e83992a5d02765d1839b1729016e1c7838d17050046055809d002233dc532805a8157027406387cb0692030421c80d90022124204ec0ab00222b1409a80af16e9016e00889af1362016c464802716e90046008888304f1006e2a38e8a8023035c04e8125003600440558139122e245414c40d791ce035a04ec125013a006c00895650155049647480d78036049406b81250036004411a839104360274055853d0b1a168402d893d12762dcc3839415098a16d43d2850d0b0e50243e6423580360044055842f013a2d8c00d80d6843702740928f2f15e2030449e893b0bd50496055801b002204e404e8917122a1284540409d8036004409b80aa8037006c04e8125043602ac09a862b156d086e10d89590139086e09280ab0a7a1634275859300b6086c11a870704aa245c48a828915661d4c08692ab28ae241c262888d090a1e94a0487ab15810a269c1809c84ab12bc09242358976049210dc09d0e22157ca6f4125813a1ed4092890d1012016c055853d16e250fc5b44125813a1ed400d8b67127624f402d938316e22d8c9a48b5f142a1e9204ec21b04aa0274450864110d2227c2dc82350e1602ac29e858d00b602bc47380b709fe1b9c9408679024a2da45b884d711fe304c74a849f16be19c45b541258b721f6c38580ab0a7a13ac2c9805b01a60ebc22b88650eee15dc343812500ea12a47408ccf1826337a12ac01b015602bc5b3813514ca2ada04ec05b0156095409a8649043614f4144943f09a2) (q (ReplayFast.packedGroup 6 0x298c17084a909462f7406d810d019e0b4c206830b067e0cac16182bf18d20f544da82270cf249cc9ad8e0305c625747b884ca85a7105400880a507fa0a4c14a94091a6231a471981e1063e259203bc415097a00440818da1091e392c531836705c21da43b3927305a619ac25484a317ba005c06d84df014a0ff41498295281234c49ad8e3303c201dc20f44df94c610541b38103097a00cc0088da10952128c00b80db17ba04343b487670bfe231433c8e21126a38fc2c884eb1c9a1d4c24782e1081a0cfc160832b18d24d6c1ea94632a7e0f340548e810997131416f8e3281b7023404b80db07a9040e531836705c2044c3fd810306f512f620a8e2107ae02ec725848f94c610541b3833b896e20342cc8343067649cc7fd43679c4210541eb877b0f260d9a170c8411cc21fec93985c50cda17fc17044838abe1d2220ac011082a120c6ec8bdd11d230aa241ca6309511056531841509522f7220acdd91b420df45318133167200cc4d584131c950d462c592b1091d0a7e942809114ca2eba048c091250a2f92048c3d70ef610543cc9285018e0f5c473829f0b922e7c38c8351002202445ac4415a50a0f5c3bd895b0a022f5c46588e90b6a1c642e48b9f0f22042c3a9929317c6241c188854113222f243ef87b10cb2137c5e8441389562bc21bcc11311ce1d641bc93fb0f3e0af494043f1974a0df45cb43a980160ea40fe81fb1d450ea677e82011d390e0e008940511ce0cbc1e78383280a069a1c1d451117a420a189c76502360c4c19f83828627171400ec1130222007213bd1db0e42487a137c205221d098e131826f2365098e0fe820b22b1032e06580ed857e1452065c0ed0292145424180cb058a030c97185c10b86180c2fe880d25021db43b5877b0f2a1d3c2c283e90026098c1c48401094612a41ea808d05c602a426282771056307c0b786ab12061de213bc31304ed0b8e051953f00864f3c34e427784ee097c17191b322fa06c47e2431380220f5c13e839d0e32194412f953306260b8c209828480df01bc1d4820515c2193c8b943a9a236442c390911486b708147d44263a922052428a82c525c6180c23384052502170c009876b0b0a1db43ca85fd01da120c95f8011097a20cc25180a50142502423e8281000a0d6c19c82630d2a4504102923886b71b7c0cc81b1220103b620a8515058a4b8c301876b1b32145416292e30c061dac2c2876d0f2a1dec40685fd082a0ae406580c7016e0cac3da83d701da10041de883305c60e3c00883a9222e45bc8c6806f13120d6c57c43a984fa09d4a8c42e387ae0b8c1c7c651071e02ec9e58e4a871f2f2409a8e2085c7004434082e318a20d8e5a8813515410b8e008838f04fa028c142820522321aa488a426f840a4452076c3e925c617f4301832b0f6a4afc00883d7080a53cc5f7826f014211fc076857106c6238435585a7114a236c1718681223e1b641f88c2685c702ec72240ed880a004428c80ed0d3205bc32983cd05c6513418f91c081db13ac00883d70a7a0ea409a82790d022ed45e58bcd09b2516c07643a980220f5c32884cb0d0251345928a890752472a29ec8910cb232f434094548a33447c052945b0d06132c77b81350cb2493a28ac11d25f64b8c283c607257910561db832b0fae3e94482425584aa105227fc033245513d690b90ab04124622277c67305c1006600c92d8837b00640de44dd803222c2245c0190915132600c870c80c7006403144bb80324cb225bc01912cd12be00c8cba85a7006416944ad803233ea255c0190c4912a600c88c8894700643d244a18032504a248c0191b09119e00c93b888c300649aa444d80324c12222c01911a510ee00c85f887a7006498443c5803250921dac0190c890ec600c905c870f006498b438580324b0219dc0190c8d0a7600c829c8633006494442e18032177a00fc019003d0346231838706320f140688e2b0c5e11345e68a65164a033c9ac85710a7e13ac2cd862313be1e5445a851d098a138c62b934d1c2e013c6ca9341107a1c246918d61065610ea068c38726b20c642b8853f09d6118c2269299078a166c53280110c46277c3ca88b50a3a1314271934d01da2c8c70a8bcb18aa364c06780d1107a192c69040ed8c5e03b46278b1b178612846c740ed8efa1c1c317859708620e14170827d11364aec44580ed15410c661c3846300221a0426a833b082223c443088d7063218bc1e9851507621df442286d9061609bc1b243b1870e118c00886810676104443083190c5e0f4c2188a650762118459743b1870e118c00886810676104443083190c5e0f4c218862d009e0ec43bd93f7116a317a1d8c0110d021044430862f07a614541da431988c60e1c008868106761044430841d078a29942338b430632111420e853f09aa004434083b10be50c663bd93f71c7a0c6421886b107a5119e0088681082221cc430841d0a7e13541e28a6511ea12443bd93f7165a22d462e8633009e119a248c41d088b4d6494c8427078a277c3ca88b509c6195c62e86332495104643486628677118c1c380110d020f149ac84111c920cec5329359078a2cd42a6801113be22d42718c651c5e18cc027827d0ca90cee5329359078a2cd43bd93f71c5e22d447a8c65067621d2208c463070e113494c83c526b2166c2d08a65002218bc2088b3717b6) (ReplayFast.packedGroup 6 0x3c08e81110b0e10e43b28409048617fc00888c50dce19e414a80a1014a025c53280d10196005425f81270fc6323414081f90402455c8a791530c721ac406d41f983f2403c8618f97218e426c85e87230d6206c445c41278b96049c2a9855f0e9a124c23e412780722504928829b024d003e00787650812090c008876302360b14946854b0cd64ac431e88770a4e0aac005820101420294a2d847b05023aa2095d4ad014604aa0b1c1630eca08b2132d4650d9a1acc27d8265231d09e6958868484cb0804846422d81ae0344532801107520aa40b1822d02364ac413c86850f261d842fb858b28ca14f413284e1067e08e2132c0d7045a09e40b1801105520ea408d87610b1614f41ff951704ca128a17bc16f0672135c1b14265aa2e005c04380a9100e01041328590807f01842b2803e85c70bdc38a42798c26035c202816300220ea4154822d02364ac40688a6524e6171434287930ec217dc2c594650a7a3e2c26e82c90faa110c2b294d90e2a00fca668238845b0b3c0b18183862604720b1c23b01af1e4c149840106f21004171840308021dec1498585052a034405080a5012e0d641e682790ec2184c532801102c6035c2c8935b295e546400786d3059e1bb4403811b06a1058e3bd840308020a4c2c2829501a20284052809706b20f3413c8a650dca0e9400883d724e616449ad8183045a0fcc0b18b808307060c2b643f3845a18cc4ae844e84f3299400883d70996144c234847502464a0413c43cd86b2025c05284030802034414a8a650b0a0a4c3bd801107ae1d943af84cb0a2611a423a81230de609e62ca827909ae1b921acc0970add08e611c8658845b3dcc0d481b1212e08b480542398746115c09a9473079a31aa0c1d4af07e651ac11c818320ee433c8619011005a0d640f6459596a22a2418f8bca8b2742dc100914086f30de40f84591906623122c4cfff1fba08147da4585852a032a2c0d0c3041a493a2bbcd990b15137e295852709e6137a2a0c5210a4a012a289c5410a2511d68098475041a15da234c4690b02081410690748b03454410090c48af33e341028f9a8aef1cac8094575a43e3f7c0d891da8adf1004642456da24a476410092fb2139153e8b092270402434a2a2c1f10a89153633589270a9717fc342454587f61c8c3a0448d81b600443408b2487f70fec246440f881e3fd48ec871d23bd150e10390708a831504102820121751506838820d228914fe7bb834e8a7b15a4a17823a893315bc99d8662882f0c2c24c43ed87da00ca14ec5db0539006e3bf801a862b0afc20b429b862a521a070c19701c1066e012829a8253066c0944431829a10c229dc05d063202fc08e4519991a0ccc3a644ef8632162a0c6c56d031910860ca842089330df424c40e791de3e3a06ac0d50b76039c2c044eb801613ac0fe82051e1913ae77e81ff1e8113a60c88fa281cf039c58444df8096007a268c45308ba3ec41008f9489971a5c265906d041a449a265c201040a427a263c4c71d3a3abc1058ea2898f131c103820d1e19131e7a082091df912f643e800b1e82080c751429d853a0ab202ccd3b1706016441844b3896646aa24dc4bd098e126c7c744c78412082c7c844bd9f8a3e6c1038fde89670834843449b841a3ef2247d0e120d2081c87a44778cc201cc3ee44639e0e3c242c544318c3213ba20fc4b3183510566808ac7027234121f7c4d51b650f862d2807685cb01dc1728dc0874701dc09a80da8707225c6df4367974e1a045d7435f951604e45ea434b81be2e72035c06b0ac6138421e85f108f61cf44cd433b8f061344630882e85c71d64379426f85c609bc8cc81fd228909be105826e85c7480c89781ff23090b4e2f7872f0d821cd2155c0331e950a6e2f3845b0a2d036e0b480db160e0a6c1558a8e853724bc25440db925e036c3c9833a81b7036c2d083d70d2619420b1c5a1026a1942048ca6502d2058c0488a17250a2ebc2098476812302440b4c5a101d102460b482ab012105a6737816905350aae09b8076853739bc00a4169904a058c03b843511d24a1409b8b9f06fa00420b1ca651b2e30c2074c0db00ee03b4074877b107605945f18baf0f022f92074c77b01d237847378133168103a63bd8e6f107649ac94c944527ee14ec0b18ddf160e37046da8dcb1ba61c1c07441638f0204cc1d040ed80ee0a8c0764107895e201a081c87708fd03b603b80db020629d46ef8163167e1f7c7a88107018e23e407680a50705058e0b48a750951040e0818163013e00442548149029a545c2744227a4e631120b1c027053e2a3c5f28baf02c64d645eb41638e0e0c742a78bc925322ef44ad84a302c63c9c5e880e9898e10742c884eb07c2126c433886b11120d7c074856e82c710742c884850b0a161c08e80b70ade1b7444286e710da0d2c3b54103804e4a6473794450b5e4fdc0b28103084e13145478bbd175e2f245e88be5063a1074218870723d6484c15583dd07de2e0491a91a7052208fc00886590cae0a6c8684103a88a2f5c52d83b10b5d036e23180779c9a10540088a6306ce0b8424781031b4201dc204840b067e0cac0658c690e320e8c14980a11a62058c0f090d920e23ebc32e81a9228501de20a80110206368403b8589023a030c05b85b516721d5c2c28e2106ce24d471f859109d639343a9848f1c96))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5c0dc809909ce436c80e84a5006201443db92d50f86059c0f1807f01a60b6c1d1c6d111b6146a00dca6507120f5c00d43a181ae29941c4801107ae0e0c8c68fdf01ea06ac06d82750742006e0008b1315961ef442e883716322bb41948b0d0b1e135c00d43a18476125c9078025226e116c22a921f1d664b5c0dc809909ce43dc81684a5006201cc1c6c0510aa201ea1b7d12701ea3eda1add20f03fa4532080ca6501a204041eb877b0f260e3a080c00f01ae08ec00881012a6a028c1b7410181ae003c11d837f080a00440688a650f26032c08086810712088c3bd835b0ca612345448b231106128c2b886ab002e0cec58d84af0faa02a458684c50e4a006c373928115dd040600883d704161b0435781ff0d8e44d489c9133037254d437c810108de435c7d6844720321084898435b81ae00441c680f506b63ef21c6c0d700220e0c102910a870700448ed842b133901be11d92e325ae181c037437f81ae003c11d837f0a0e13f21bfc0d7001e55f411d437983fa3eda1b8cfc501ea45f21b7c36504c6082c10286bf22250d961b286c70db50d9690a86c123110cd68c6921f205a038487b4277a31a487c35a922680df01bc19a8747085e09da19acae1041607f48b142bd89fa170c473801281671afc366918c803b0cd415e80d7066a1b841b28011001e0574263811d01660dc400e81092a920ac21b2c0d7001e08ea19ac00f066a0ad465c433581ae08ec19a80d7047614fc00985d32a925182181c5390b164e1c25c830286c7135c1f7435f8062116c012819b00aa09d449887b686bb00c40f38d4e86970d2c5ca435986be2eaa1abd50716950d463268798868345dc8bd845b1f750ce62b3802716ae3da4147425395922bac1d38b0a82cb036c03b83a302722eba064c383174d02f661882530ef602f473783a0817b094c05e8dc3017a1e1441840bd9862094c06487850ef6059405e40c99862094c3bd8de3288a16b46ea835d27ee03246e642538ef61c5c3be878b1862094c31785ad1b71094e00882530dce1df438b88430d0230c43c5877b253251142d7835d1bae13149c042538e2e30c43bd87670eda1d5c3ac88bd0d0a4e6c30194e128c9016604e8309071a094c02c42418aba3d4405180a5064211841204321aa2e088a189d13f1f5e116c8a14305a0aa471490387a723f9088e0a4814d047507e611181f885eb0d240638af1087212aa179c73310990b9e0db953285c713d4259820b040e4312170c3ab0eed09b617382e904d90b463ac8d98855717442bc820d04023eda14dc3df0065054e0118152852b4a043b581a7079e1d5c0098512848722f41e781a70b25088e11190fd031e3fa2111c1a909d107e685c9065033a3e4a0c1c6170a9d060648d81a903223e820bfc40f02ea08142df915d0e3e457a0bac1750d3647e438e91f482eb05d4932872124bd05d6391871f24b9055e33986670475041637e8613096d018e2c1811d020a4bec16b81b30292149c29584a3012e012a014c02909da4b2a014c1490a4e147401480990146137c9cb847e8053149c28e847b2a6a11e2007c029014a025c007840305260ff403180d12a2e0b841e282951222055a0b1c47d0e9a0ecc22083d282af00442a68591097e49cca8b8a6506560d0c251818126b6005c2a08941050208e4281835702fd03c67cc82011f69018e0508029801e244400880290236018c078840b04860aa41d4843725621a142fb801128ca028c06883e50d920f82078c0f1001d018e007806301e303c41bf88bc81e3003c1ff80291222058ca8b846680c70344007833f0052046c488801108160054121803f05520ea421b92b124e61a142fb85ff0c02519403188a9035e06a40ba836f05d6060483590852012423c8468211004a116c03986b10c1a18dc45b807680c716641ab403f81ce081c01f40298052239c45e402980c617fc014800f122200443b28095014604744ef83e52a2e15344628111097e12b41404063801e2444a028163282100b6088844c8053003c1a08343122200a400888e7030616dc06883d88053003c008833f25f600660168029003203bc01fc3af1f1d00b6016803f01de23b201fc8ef03f63eb2016d03d01de3e42014c207040240fa00cd03b03fa40e2007c011001e184c2e292730536090c155836502ae180c11192cb25f623141c281890ece1dec3c98019280a239c08e82cb0b0615f4088831905c60ac417a82f300c600b401f8ea705a23ee40ed8491088e11ac01481f901e20c1428740f181e2143a182c63903fa411c07a8f8081e318e407780f103fa3eea0fcc4f70ca500a600883d7000a07e4182802100aa1edc3dc87bd25aa214c41b8313005247c40778320862749148d081e321fd0c1682681fd208908b675383da80330a6c0ab800f0c26180c15c88630186231497d822d0032128c75383d4845b003c30981570c06046c11680c305724bec182801e845b14a4297827882af0aac14d82430022003c30982a9075210343b0822d021e162c1d88157285d0aae14d8243001e00449398613080215343fd8767070a180c2fb86010dfe0a4c14a80a1014a025c53280d10b2211f425f848b050208e40bf8255229d0a6e20280d7081107e682b921b24321194905400f8eca003c2064127824e4ac478281fd1dbd049e00581fd1e05003e2ff86850b96) (ReplayFast.packedGroup 6 0x1aa436091be824b02140bc826682434624492918e800f3ffc00386ad200104364f98f96817701f405d8fe6800b01f400280bba462116c91b407d80fa3f9422e923280fb1154092405386a6144426e404782462eba00ed2b30aed006e029801b01ae003c008801d07fe3c742e186750cee4b8c090401d808e028c04a8a6501a2014c06b800f044600441eb877b080a08cc08682e30686007409e90232012083480f401d8ef60f5c00880d7001e006c02380d114ca028c111823300a610140869451003a06341a1832b05c60c2c04a8123017601f409ec18505ed02ee53280d107ae1dec5c58bc717962d4438485a3071e13641ca8bb51ed62f0a03ec77b07ae004406b800f0036011c0688a650146088c1198053080a04341a1832b01760b8c03e849525c251e409e824a80fb004400780d7080a0434a28801d22de438c16e807c817707aca9482d3071d01f606b8405065603441eb877b171a2e4426b80ba801301f4004807e830b09f41c7413d85ee0e3c13e86bf05a6422c0f5819121c5014e02380d7001e088c02f84a2808f006c06b8053027a011c0c2833f0279011e09e801b01ae014c00e853f2522011c0ee83ff10ad011e00d80d700a64a4429f801d10ae004400d800f01ae014c0fa85d30b96170c29f8199027a131c0ae83ff076e0754a21818714e2011c23580a8833304f406b8053003a0d340ee8737059106164af8404827b006c00780d700a60074111813d037a14fc948940e827b006c029801d027a0ffc0c682d1030906361bb92b2830b04f41ff80d71d3e014c09e879301a20614008800f01ae00740ae84c72a1e063437382cc831b004400780d7003600741ff88570026124c12582390ef60bdc0b781f110560c2c0ae82230776007c50a8c1f1d361aac1804185801e014c06b801109361e4c06883d70ef606340c2838e831b006c029813d07fe007442b8012830b09f40ab8493049606a484586a9211904f606b800f00a6006c2028f1d0cea19dc00880d70243131c0ae801d2a1e0b1a029c053021b0afc15e801a80a7006c02980d7080a3c742e1801125c6076c086825701521314007822309be0ee41e083bd0c5219cc33b86750ba62994068838902a2077c1eb877b0f2627fc2518245071e005c2a095870faa11043b582b10b160b140858121031a15c40c28199027a082c28741999f121b4454486531636209c592418d87d21a047c486530d56169c44f88a10b7221a424f818d182e3ad437a41218ef60f5c1c7801102420614340820f10261b620c2c3e90ae206642c685a7030a227c5448b1b18c22c920ccce250d1a38420c2c58d0b4e04d44518bcb0cbe2e2a09ec0d10ef60f5c532838f1512194c246833b163504863bd83d7071e035c008917f237243948b8825d0dae1a0416a8a8915be194c413848c821b006c00781f10203239c162928080a74e5c00d80d7080a09445a281f125220db443b801b01ae101412881f1076e22cc78e85cb030e014c024862706da3e2c06892cb08fe139a029c0d70151006e06b800f0036020c111803b821e113200dc37f01a2035c007823b044600441eb8a650202006ca9a809501463acc01d805300da0184971806f003e17044b6882b030a034e1ce839880a708eca9a80528077035c00880a31d66025411d953514ca0f5c01d805399120a0419a84a504c6034c1cc805281a707f4366901d1216436a029d1172046438c0398229006a184403d8d69254d00eea9a806d00c2157c97192bf083204aa00dc10101ae003c532837f080a00441eb801b088e014c1c1918d226e3f7c07a81ab01b6000413a87b70f7a1f0c3f5813d01a613dc7598099205a01cc017807b00761a8c3b98ad68077035c1bf8405077a003c029838302023f7c07a83d70036111c8c681ab00021ef43f5813b002204f453282230476036c13a80d309ee3acc04c902d024220dc3db92d51e7e3d0c3bd80cb0332151c57484a3110605cc35590f70b4e00ec22440538022035c007822304760dfc00d84470202299420283d70ef6014c0fe8eeb224e3b9c7db836f0356036c00082750f6e1ef496a87eb106e04f409d80d309ee3acc04c901d005e048408683bd019606642a38ae90946220c0b992cb21b60d6c1af81e300760e8a0ccc3d7065104363bd8acd159e163c243849f10ce318456b40d38e5a138456684d71d65014e06b800f044608ec1bf801b088e0404532840507ae0dc48be8fc5033200043de87eb027a014c27b87d50945014e223801101ae08ec0cc800114ca036c88b8f0b07ae3acc04c84e1204601cc0178053021a034a0ccc18903624b5c8d9410d80e61edc3de92d30f861fac23b807900f604f408683610d1a2c942c782de81a700bc1c4877b23721b5446a86a310e2097c871819900021edc96a87c302ce214401d807b05b60b845f98b2480a7084411886a32371006e08080d7001e29941bf84050712034411d80110ef6125c1d0801b06e2445c7e291a501b600940698b0d1626135c759809909ce408c2528073005e014c3db87c300f608c40f086d515da208c58c8adb0e164f52069c23b092e4694012911708b611548d98eb325ae06e404c84e70312438c81184a5006201cc114838c8037035c11d849714ca00443bd835b03fa3bac8938ee71f6e0dbc0d5802501b609d400d845b08aa112c22c91591d66)) (q (ReplayFast.packedGroup 6 0x8c4326873d05da476c11a90f7032630cc26b8c38846307840e8822f80361e62043c1e1242e025c04580b3243e483c04381d0845b20e46df40878036088c140808707a61e6439e8235107203720f0d217012e022c059921f231a1aec9139299264a1be412d823a8117025c0e892170446078494c801b0ef601dc114843500d70b94045806b02c908a609b8139053e036a0f0d20f012e074400d92170446078403b82810116059414f81371b8226b428088e083c307443bd85a101d907462d784fe8397489c0c49217243e1a5422e860d0bd2145c31d90f7117e06ec3df81d123b503be07a80ef23b60afc82c417b8146485a0bbc1cb0469058e026921f03120584308819b10a2076c9078805092e226422382c10c7617949144151888e116c214920e824b1804342410b868e0cb41a284dd00a6028c79040cf8036103202cc13317a1012601486848073420c0fe85428053002c08d81130222043c002800f0022199c33685d7014a028c04c801f0052033c00c80391ef2110c02484e701b6099c2d082a3017a0f44157805904fe420a067c66d000a029400585d70222007c04c8113021e003c33380cf04d204941e740cf8cda199c008800f0016043c0898005014a028c04c85d70222007c014811b0032019c2be85830b96170c03a80cf07a2420a067c38b088a1b8c04e83a506120f74110407584e60fe468982711875019e753839301ca036c1c583cb210609fc13a8ac88053175c0058111003e001404c80a3014a046c089810f0afa160c00780110cce19b42e992fb0a323a9c441802900ce01240da81771cea01d41c583cb09ce156c2d491750b4203a405e822f247d019e44186671d4e003c008866d0b96170c2a080750a6a14cc22184e70b420a8c93580e908d63ee43bd876507a20164159806680eb199c753800f002219b42e98e7501ca139c158838b07961684151926b01d209143b28067860a019c0fe827f04ea0c4c6854067a096466c8ca8465233900a675384e50072019c11c82b107160f2c014804b28160d448cf801503fa451a014c1b503720b2c8ba87a30eca26f433780148017003c00581432561002e00285d70762026405180a5023a003c00886670cda14a429384f309be0ea473a801f25f600a415c82bf09ce03940b9837b045a45d42d0838b01d208bc7ac4005801e19ac00886670cd2002c2cd841b077616bc3bd8765024e01d497d85c311d650149928f510b42174c2eb85ab023a239c291855902160c64122851100be0f4402c80ed0912001415880cd060a0fc401380cf1a3637dc3f08dec824f046c1274075801616bc3b282cd001601d4334866b0b360eec99285a10022199c33685d30bae16ac25192990b5e239c12280e9048e0ac41748265022f025c050854080eb19a4335800b0b360eec00780110cce19b42e983e500ea044c2d781170562091c1968297012e09b208bc00b0b5e1d9416640758cd619b4334828915f633fc958400b8bae002c25480748017002c199874d0cd219ac00781430776175c00f803900c2108c249895c80eb002c9e083330e9a19a4335800f02860eec33393730022175c33c801f00da00e4288895d11e611ec28e8e592a1e08e408b8127015201d40b28567004e0d2c1be8b7b019205ec5d441278cce19b43348bfb02c6074c1234117801e002c036895d06a20052005c00f0cd6199c33485d7191a050c1dd81070016054497d8117006648749058f350eca4ac4a87825d243612ec08790571be213e47cb80ef2ac5045e00592fb02a2175c33386690cd6003c008866d02860eec0838c8d0452049c08784bb110637c47cb8239022e455c8a490450eca03bc13c9154822f175c3348667001e002c97d80110b8619b40a1866b0776041c093810f02260c64288823902a212ec7cb82291be2220c64685d30b9607f41188765022e13c4ad081c5012e150416582b10e92159c013834b06fa07845bd4117a09a46848d7811704f313e476389ca846308c48d842398ef612dc61841278cda049c95842298cd619b4334811b2a1e049e03181268017175c33386690cd6003c008866d02860eec08382390452046c005950e845319a400782290ef60cf43b342298472175c33386690cd6170c00780110cda050c1dd810707ca174c2e582290eca0b3c5e982bd04f2002e144820100150af616782cd07ca043c08982b106620cbc1968bed0142140c19c42398bae199c334866b0b86003c008866d02860eec08383e50ba6172c019921d1e6a1d949588e592a1e0b3408782cf05622f4c198832f065a08e490a4107820e0a0212ec4ed0a163a84789950e846714b41dd803882c7028405280970cd612fca8b800f052e08c414081630392074c0df84df012e050c251934d0776543c03389428463003c00882970ece025c052903722ae3d847af925904524d34a878231057637c48e884148453432c90e820122ad083e2d2846881f702fc07d912883c700943f6949f29a502b61fa80ac83bf543c16741dd81420044a9a823b063626d41688737037a0044a9a80a102ba131c11d81090146025494c9275048a187c30c801304d6026c17e41bd803620520d8c96b1749066615a88568323044c0f8418d8e7a1db20c3c0f501420aaa0c2c9b901ba04d41f1949482f3202c36586c4827b04f4930925f0d5e46da09ec70f237a) (q (ReplayFast.packedGroup 6 0x43dc89b861108ba079c9534001a31a0004913802b007a062402390f7006a42bc11d804d1fbe07640ea8023027e111c04586b924561cf412281f4809b00f40009227231a021c02c4035807a0624035902d0002489c02390f729ce200c3e487bf0ffa0c9401a918d044a01b489b807324ee01ec253921701120382023c03d008e06d4067803d008e06d4026802b00d640b48c68001244e089411a8d12808f011c7ef803d031200ac035902d231a000491390af0476008c03f921f018a17a490780b5088e4ebc214407f809a022c01e404d80d640b40238fdf007a00ac8c68001244e08947a08f450d7209dc91581b9038208ec8ed801b046a03d45649377168a4a44a874047807a00040e1827700b100f6015806b205a46340009227044a011c90f8277181a068c0cb81af215e43dc7ef84b50079011e8c6804721ee01347ef80b3031601fa059c04d1fbe00ac035902d231a00049138225181a021e35d817a809b01ac816802b231a00049138225032a303435c922b003601d4008404780563d047a2814102aa170c0fa823a80570004913918d044601ac816804d215e08ec01586bb0d72485c91580a300363f7c0d08047010e43dc128920307ce048c1e28b4c810f011c02690af0002489c8c6802b0d76485c0518fdf0046068435c922b04ee04fc043844701ea195c39e91da808f01348578001005609dc913918d0d76485c237920f0bea028c7ef8023034201ac816802f008e36c487b4047a15e008c0e091db01ea55a4028402b809a00ac023808ba15e01647ef802300d640b40178189231a00049138225015a476c0e090f70262021c034c13901d1011e026802b00b208ec8c6822300d640b40ec8f2104a2480c00f811529ba011a02cc001244e088c035902d00d2028c25d80db242e074408a84a70036059404d80591b9500ae02690af0002489c8c6806b205a022c90f81a30056485c2538c5b1d021304624852118a6134c2d58076805742bc2f4918d03460004913860d00d640b479f8f43098a028c7ef802f004603149078c53093a219c05a844708be114499192290056014407588650e3626d4239402b834600ac3dc408b809a42bc035902d231a00049138225011607747ef802f004602cc237920f015a17d48ed80ed0cae111c09740ed8e7a20ec27f40b3a44e01ac8169217094e316c740816d1891022e026823b215e4634035902d0316068487b8fdf04a254a405192030de2074400d8046809b01ac8c68001009a43dc133806d0312065c96b921e80db01ac8168035231a000491394e710061efc03686bb04ee4b5c044d217039a073c8ed8fdf08de483c01294d280db01ac8168001244e539c96a8817231a0894145806d02ee022442f823481133f7c035902d231a00049138225016501b697185c30c0e4a04009404d8002489c8c6806b205a4e5c90f8277009a06240d781ad1fbe476c051921703a2129c00d806d19123a046e5827b002101b6020806b205a3d047a2829f01fa03e40918b2905d6480a026c001272e09dc90f806b205a4634913804d00da3f7c0628497241d01b605181b7242e312495f8453241d0136000939704ee487c913918d00d640b4740804d257e316c90784a7018a485c0518fde809b111c0008277243e01ac816918d244e089403681b502e23f7c8ed8719009a0c4418b8dbb051501364b8863f061e2272000c00121ee01349cb921f009a000487b8621231a01ac816808901460b9c01e921703a21bc412f86cd0036480c023c3e7008d0226026800121ee07ac035902d226e01cc8c6821704463f7c01781af0112097c90183c507ce048c03c87c70f861fac40b828b0d9648ac00d8b4d036a476c07a813a81134634026800121ee07ac89b8fdf00d602a435181af00d640b40178073042e1294270807b092e1f1490787bb004a0f22026c00121ee07ac11d400180024634026819503163f7c03fd535215d0136000804d03ba3f7a026c0010c3201ac8168035009a02a4237920f004a01fc02880f523b6217c11d8157115a1a7414684ff00363a5a03fc00100d60134054846f241e1864816918d043a00d43db87c3011208ec0ab88ad04b2480c091807f094a1a72044c06b205a00d48c6821d0f6e4b540b387bd106e1ee4429804d02c2217c96b91db046a03d416a80890652471c82c871705763ee40799228811317f40ca806b205a087401a82c5057248a48e382d502ce1ff44008803259a20dc3df8c2d0646000c38b94672a350006035902d231a087401a921f028e200c3e48089226e01cc03d84a5032e18444cc823b25aa205c3df87fd064a022c0518fdf01c20a0c0f481330cb6000434e85c102a103860518fdf231a487c0cb816106be483c30492bf25ea10b40ed40b3a43e066c9078163257d022e8c6806b011640b2044d18d00d640b490f80891fbe028c045d21703a20384366877b045203b2044c04d00d602a420f86731e823d1472c801280d702640354087832a00c410f81e480d7021c0359299011101ae0e8801b0f32025c0e8801b242e01ac04580b3243e1cf411a83630459022e03b82291b6a134c6e0406b810e025c0e8801b242e4634111808b243e1b3403b822900d5022e0e8801b231a088ca3c873d0c9a3f7c8ed8235133603d40d58a9c810f025c0e8801b242e463404586bb0166489c90f81e1010e) (ReplayFast.packedGroup 6 0x23c07487850546002c03d89e71b16009c2548b9680f701a40478241006e03a43c282a300f601fc066831d02b6004203fc07b00d2023c12080e9006e00440ad831d015501ee034808f054628bc03d84a9177d01ee034808f0546090403d4069806e04e403f80370b4202d403492851292104c5df406980fe02ca005c03711d2002c06d878503e612a401b8a87026e023c15180cc8017003c47380c3016e417c0f981130eb200dc008821500d21e1413f81390266023c5dc8bb50546007c5df8707063a1b743739281044e3c7c00582a50d0a2e24301839701360dec15a8c230cb215b204dc00f11ce030c0f9808d003e0a8c08988e902861d6405c8e5927d653a404d851100a6096432c91e28173003c2bf80b908c63be4085865880d301a401b407b80f62c5a03fc137006d01ee0998037801e00dc047807f1b6e01ec5d285cd004d01fe0078a0100fe12a45d2407f806e047c17a807e806f0a8c0078db5001e36b403d8ba504822bf46db80bd006d01ee0079405140201ea05ac08f026e02d40579285129214ec4748b971d7a243c3e980c700221f7c07f8391082e2d3a05ac08f026e04e4059ca870157248425440a7826e2f02047c00f1b66029c0478bba814f289c254408f93e2381c17a84b11c09022e8c48fbd08aa461a044c3e528ca117401f80f6810f004c11d407f801e06c46d9407b8106137203cc00f01420294a708e790636132c1558741041e04741f680f5018e2c1202cc0d925e500ce8cb8fbf08b6465200dc0af001e006c3bd8c310066209402c87830952059202cc00f161612a42664033801e11b450b401b801e006c50884a8803700440078bad003630c42af807714221dec03d8d630cfa1bf4019929b24e61d9c0af92fb079e19a41c2827d11ba004c052908280670d1c082401b8022003c61880330ef601ec00d829b0cfa1bf449a84272a2e49cc2a68767096e0e143f1815f0c06178c2fd896901121dd4050800f079e0a5c30192730fc607e41df8249098601e414082428037003c03d8c3100661dec412867d0dfa24d4213951724e61d9c25b83850fc6057c30185fb12d201fc02c801b010e0226007877505a20f3c0d38038810f003c3ba83cf034e48cc85a81a901423f9203fc00f00ee36fc06e8db3160a0d8c13e8633009e49048d180a71fdd01ee007877b1cda30c202cc00f05e1006e0078573083a10cc3c18db8801f034402c801b001e398203cc4c30c3901ce140846880db10ec32184c905390166007805880d744840ff917280cb01941bc8fc480cb08141058fa880b3006c43c805901ae39e4032811d0022035c3b682c505320294107406581ae210202cc05900360c6a02cc05900d6019406b880d1cf21db400885b5023a2cec1628187099501ae06b887e80b3016411d406580d6019402cc01b00b101ae00d806b0e2e01dc032840d00260cfc0ab849302f204f2032c29300c901ae03282930475019603b801100ca07bc1a780d703e21d043be876d1cf224d438086f729b61da44be8e431c4a1d5c340914d083a381c03588cd099501ae4be907914de12f42a282a1076a254486d406583e2032c032801b1ef90196065833f0e2e01dc00880d703920054032869b00d61af412a912680d747d4102912480cb032c00880d703920cfc032840702fd0196065801101ae00540e4833f0e461c840328175040a45a2032c0d7080d01667be80ca809b013410281fd22f90136885820b224d011e90a914f0402430a01ec03d229a0804860403d841a081483940358432213c1ab402ba90e3a443cc402187120dcc1c540098e720632001d4592316062c8564001800201ac81680a1014a3f7c90b802f006a00245fd921f000606240ce8575052e43dc159823d0e76092489b911f03da489a001c00101423f7c0048bfb243e00ac0018021004a416490782bf058a0ae430491db2452471cad080ef0e421a2487b402b8002029490b80a11fbe00245fd921f08ba00d4035902d005e01543db92d500564afc14b847d042231244288695049243da015c06b205a00040508fdf005e029490b800917f6487c22e80550f6e4b540e281b323b643dc1ae861102520b549539203238e44dc1b58ec2801300ac000800923b602847ef90af004601ac816802f034a534c3dc87f10f6e4b545ad8159243e16cc0df90f729ce4a9c9138ec5226d00ae01e80010012476c0508fdf215e008c052921700d640b401781a529a61edc3e18211005644dc039807b00f2129c0919227049a480a015c0010012476c0508fdf215e008c035902d005e0694a6987b725aa3b1411e922729ce43da004c001215e029490b806b205a00ac0238211009a016487b8065226e3b1411f92272406129ca73812310061f240044065800202847ef802b009a016487b821100d640b401780a5242e01cc0329203049a2154913406580e6008c01780ab024616cc03c819f0f890166000806b205a02847ef80a5242e052c11e873b049244dc90192270246129c032911f04da0034260808f16a50136000802b006a029490b80a11fbe01ac8168f411e8a063c0d490f7243e08f439d82490c3e44dc913806506aa447c13682f902d63c0430a8352808f42bc015803d806a0a5c00040358002035ca7084fe805700040508fdf004601ac816802f014a485c0c4829103a6072c0dd88ad243e)))) (q (q (ReplayFast.packedGroup 6 0x1be4456867300da4a5a056c0030372002c000808b031205a403b80ad241648440a290f0823f44c422a91328043008405440ad83121154012921905c6217c0dc91d721e600c410f80ac821f142411740fd9cc63ccc22d8f3a81ef0b443b540ed80fe396206dc0a50006076406d81da81d707fc360913481b7000c05280db057e0b0465c40db878e0122049c093231e1b0491040c59f7a03148c540d9a26a116c89840d39f423f847ed82d91ee9030e0618b1e81a304dcabc40cb845e1cdc4da404f809e1b1c356918e809f013c8c440c9a262136c80c404f8d5e4862011c45b215100361718209000f115485440038046000c000877b002200ec0278241000e01dc11480ed082604c2003c0030002008c008803b009e0904340800d16a225342308007045d003600680030002004434080230076013c3bd8027026e034407080d908c2001a006c0030002004434080230076013c120877b147a2f1c6288461004e388c003c00d000d013e3bd81490d02013c54480e3004e2c7c3c88b22809f1dec05a80c325321e4400588910cae04147ee8133009e2d42061c47101a502d62d080b48047000c000801100760284111853b004616840a0868101c602d609c80c8804700040ee802301d1016606d86810185003639e887a800f000c00080230ac6001c93e863300160164052848108fa003495f81808047028c0508364800f158c001927d05e6008c003805986920a12011cf3d1e76088411580a500b253f434a4003800600162fb8048800703dc00280030152131497d86790ef60884008803b2a2e00a43b081250d0a02d400580cb0a0a043c3c88023008a01d413f8fbd018b116c8c340758016038407580c50822047c355933280474bec110801100521a142f0812500763f748c590ad2056519403a80fd004655fc12c848f1b620212087c00b1056009c5a8865916aa107490640cb8ef6000c07b800501524bec110803b0022545c3b08029024a02d400586790b52032c2808563025220ac0b782290d5609fc2b540cb81ee001400180a90b521dec97d822100760044a8b87610052049405a800b0eca05040a8873f0196161c20f811d010a13742a0810f007e519422d86b5230d043e3cf825122ea052a065c51f0a3a4bec0ef40b5a5321384a17823308fe1e8c2b08150800b000c0528005027a04b2002c0a5021d000e05080a3027e4bec3bd8011007649cc09e9517000a1d8434285f70292000c090827f025202d40658791026a03aa090c03b01463bfc072800b253201840a8801f025610f49c3400380760044051800304fa3bf477f80e50242462c86f800b03d618c402095332a4a4a64055801f06321c44222825f295a0c0a0a4c169028104fea8b853a81ef025404c813f0016323407b92730fc504fe04c8095027e11f4087c5f7021d04fe04c813d8c02043e002868481fb40ac900812307ce032a072d1892316114c8c3409f9202193496b40738226064494b80130b864b8c111831902e60444046826b0a6e03fc222807281271abc354918a810b3f84908845b244100b6089810f04460c64042802d006d02161118319047604440dc8085088a124401080e50a6601ce03992bc810b044c0878036805b0cb4a2740218292008404680850059011604881408043025401d80110126011404f80fd023604f4ac781f1004104f6948802184de0ae415f82ff004103f69d688e703e209bc07e883f027a0b043b5413d84de45d4393813e825b11f407b800a813f00ec04f40e3951204dc06140bb899e014204fc101016501ce15d94c88077020c01d814d029e043c1bd8321021e3e2c0a681490022155c05080a5012e027c2928535025a038c928824d2a2e1304039409b8b620e7a003c011257e029405092fb012e11f400580f7000e02ec22a9247206608148a586ef2ae23b1411f930d249248cc356809a8177004495f80a1014a11f400580f7012e4bec9279035040a453c3779571047e4c3405d812307ba04f2003c011257e0284052847d001603dc04b92fb0b123dec37795711d8a08fc003930d1fd2026e09183dd0135057e11d853d0ec2162a044c10b011251420adc0a10475003e007818480eb003c03a402b801e00aa0acc00f1e3d0086007802080cf003c0334157801e0d420aac00f0695054600783388297003ca714053801e014a0a3c00f06b1050e00782948283003c0b2413f801e094a064c00f019102f600780bc81ab003c06a413d801e0d9a09dc00f05c904c60078434825f003c184409d801e0272094c00f051d047e00783f681c7003c0714115801e0982085c00f034d00d60078034820b003c10940ff801e0a1a07ec00f071503e6007830681e7003c7894027801e009a077c00f292903b60078a1681d7003c61c40e7801e0a5a070c00f186503760078ba681b3003c6e140d7801e3702069c00f1b7d03460078a06819f003c58140cd801e3742065c00f169903160078c368187003c57f40b9801e2c1205ac00f153902ce00783d08157003c2b340a7801e2eb204dc00f175d023e00783528113003c1e7403f81ce00fc348407f801e050a03dc08908fa002a034c0d3073a0e6c8c34037801e069c1e7826e8017002c01b806900fe01ea034c037001601fc0348bc080ff002c51984a880d304cc034407b814e023a034c2411631002e007803700d2) (q (ReplayFast.packedGroup 6 0x8a004c0a1014a00142348009002a0032011c001008e11f40058a910402043200ac0410016125c0128000801b453c9278205242900265fd8468800b0024262800d2a2e00143368ec505a207d4009823d047e239c42b80b1003e041c08b85aa800b00140068009001600542fb860101420004011803d08aa42fc100914a807b03c4000402389a2000200ac0490019001600282910029001600686030d0a19ac939800909e20b5c0318497001600ec0768005016601f200ad2fb001b00240058023007a125c00a92d70142003201ec00b02b60004155845508ba0fec980803c802b07240e3800d800200342c4801508aa08148a5402380460b443b5800f80c61eb4148800e8047002400580a1012e3b1400082d10ed64c8c011802185a21da439b8657048a0082004c4c501420024014803e80134a6400d84c501420104027803b066601349b48009045d013e18d874080131bf42118009257a1104309844c809b0ccc23e94db140608bc241814280832fec08c847c807f1a140408936806b0e24002810b11fa00d201cc56308c254441c34031800a02cc01c4017802e00fa013d2e1041600c200bc0410106005c263823b00fe26d418d86fd02121b9c381877b004e23a402e883f0111009e0418151011602ac0138147009a002c50a808f01aa0144a82404d97d2155418f86528083020c00b82412532002c15181490cae092c31789ce802f00fc263823b00fe26d40848c2305860adc00b403f8446128a00bc2c7065a00ec4738088801f01fc0844007801e02bc00882230202128c00b800701820df4000805f0005003e045801104463a6c25192cb002e00fca9a805f00c2010428a814b057e003c034403f802e3a6c965808b00220004032803f058a0afc3b6804d0ef603d405c804f019d005e11184a3002e040407b9571058a12ec039811c809f0afc16280b7022a32f404f800a807f1454016811c80634b8410390c0804b2a441028024805f11f40058581004a083408640258702490a011c02308ba114c7ca820d1fe1008e00a820d217e433c7cc84db202100567ff8455248d003622e84531fe208147d84005800a04bc04e400782aa037c62c4005861a016c04e4001800e00040068bfb004500060068007000a00040118249037e039a000c007000a3b1401f87ff00ce001c0028ec5007e1ffc155800d000200bc012843f006211543f6885b0f82131402a8189002900be85482032261001601f8007012e0294002801503120a440df879f000200bc0698fe10d5a3f6a017c005000e029400a829103ea196c3cf8001037e062404b814d001a00bc027920b204e43c4356884a809f00940008097014a074c0df8079009e43cc8148031046e01aa027c5ed08aa125435684db00160dd402b82290a1a0162017c007012e02940069211243240bc017801503120a440e9879f23ba078c0004005800a013a035d0f323ae533c07a8858802b000c04d8014809f013c0038183014a00041018007001a0aac89980970191013e00680071f2242a48588005009e019e0528468809f000426d8097201900fe0068023000d00160068007000a008e052812c80430a440fa400d8a32003421392cb25ea181401d8143253200541178e690005003600380a503ee043c00a4007800e146400380490bee003428e852701fa11fc005400d800e012430185f7001a0054001812d0ec2545c1d880990042002c270940b285e08cc3d180f31cb20074277950f172600641b480668043001c02485f70c06003400a8003018a007401f80d928ca07ec011401d809217dc30195170f3e3c84251400d800e01242fb812d0c0600a493985a10b364a64a7484e3001603a434e80fd018a021472c86b5117a5192003c021003a003424b812d000e16bc00a4021809e000c94c8021156a08ba010c01d009e01ac94c802100ee0b8c114813a80d70074000804f00064a640ab8364809f4a6400a400d8016126c171800d08ba4c04125401d809e000411183b1003a014604586810281007611183b100021684272800b003a01b406d80e900a2024c24b81eb00d501b60368000803b088c1d88001003a01b641d85a101d202f4340919304fe041200ec46f000601b400e800701960a8c4738245010d022e06180b501c50076001846f023601b400384c702ba08ec065801d09c614f472c406d89ca055a035c0eb0189014611d80010496024c35e86c103d6036c8c9404f848200541c98002801b126c000800d0115001e00180070446013c00181b910be001c03680990312000433f868100d6461c80f90df22e6009401780f500a21edc3dc87bd25aa214c41b94e7084a463c37c87170e6e0c9c93882d5057245b2035c5fd10be000435780ad00d6477437c8431252e1cdc39882ac815b000c003806d01ea0004357827f03fe000c0dc800700da062405691312272435c01286f90062014438b82a6815b0004357827f000606e4003806d031204040099297048a43e490887170062009405d832880db00041118fbd093607fc42f85fd1f5a013c357806d1fc1013e1d887df0291001e0058001011608240038f911fb23f6c42f84950d8e3f341fa80d6800f0004005808b0412013c00382e2809f002c000808b03fe047c001822310be17f4056806d009d02b62fe885f0016000404581ff023e000c11180ad00db) (ReplayFast.packedGroup 5 0x474088800105a21dac3b480050446028c25084ad0a2a000c0be800b08520b8c01384530495002600082d10ed6001416280168003001401486852a2e17dc300800d117a1e7c1688113001e0004005872d0ad208cc08140018046003c0029517001a22f43cf82d111ce0084054800100521a142ff87fb0ef602dc08986010bee1784004803b0cf20074012862f0c66007c1f583dd068200cc12881d910561e4400a80fb003100962628fc32112408423186d929d2107c46f91b51012054c8708251232e0f7409180dd0436029a00ec005001200a434285f70c02003c0119517001a22f43cf82d111ce008405485ff0ff61dec01d867904fe09f400f8717003a04a200fc4c5004a166c15194e9077620ac790801e804b111c05b803b0032395405f8f2100e9008e01d80910291008612b808d0162215a007d517007614ec0a495170a76025405180290d0a17fc00688bd0ff61dec473811305a21e7c30085f7001200ec33c8005004a0084007800b004601c4021802b09aa00bc7848f0701164fac15184c1020a09640cc9174805f09fc13e80e08057430c10391a8804714ec05188e705a200140c484bb0162215c12883c303ae014c38b80228043028c8c58003242a1aec25d80212441009600682d10f3e22f401486850c02545c33c800f001618bc31980238a76025405188e7016e00ec00c82a30b56049c41585210ad212ec26080218162096442b4019811602ac24c94870041003ea8b8022801b00a434286010bee545c004803b000a5194007800d014614ec1f281490d9a0064005802380c2128a00cc3e528ca114c07288fb2109003e00284370036168415180bd01d10036014800924e6001434286010bee01ec006800f0ec21314a3283a9055217fca8b803b0cf208bc022802b002a13840058633003212142c3811d016e008c17980388047022c2a48021828e03bc59881330199006600283a9055213bca878f2126ba006453f80d102950056a1784e704661e8a007c099000a0ea415492990b52138c0af83370d3a0eb407f400d8ec2002400280010076003408d81590061003600080050076239c0184009805251d2002c00905a200140508001001a0c6c3b580a5001e005439b86fb29b600ba00ac097001202840a6801503e208f426f82912566004c168800d0ed6003c052831b000200140798493077613bc017811712824c8a00ac0a500120b44006876b001e001418d80a10002239c946802f00424a640de400d8142029400488bd05a21e7c11f8857047a19b43ce8ec5029a044c26f88e70162007c40393eb0a6214b40254009800a0294050800900520204024813d0c06))) (q (ReplayFast.packedGroup 2 0x88c01d8037088a13ac07c80350a461c4c13785ab12ee02cc17d809927ad001e11d803b018e001a007c001000a002411d810100764a6400d80c1001a00dc11782c50e2239a42af8314801b000400280090476088c08e85150632017c0164009800a0004004811d001a01cc00b400d8012239c00985cb0b86) (q (ReplayFast.packedGroup 1 0x2411d800f0016003400385a1054603a400992d7057e000c03789cf04c5004e0028001001208ec080800f001a0b143b582b9000e1d5c2bd82bf0312) (ReplayFast.packedGroup 0 0x440008005001208ec1778001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38599 : (runProg 6 (evenMask 217) (s38599,get4 s38599 0) p38599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [39] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h90 h120 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z6875,(R u1 Z3 1)⟩,⟨Z1100,Z4554,(R Z7771 u94 94),Z1100⟩,⟨Z1660,Z5328,Z1660,Z1660⟩,⟨(R u113 Z2554 113),(R Z5806 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z326,Z3708,(R Z7425 u94 94),Z326⟩,⟨Z1219,(R Z4922 u86 86),Z1219,Z1219⟩,⟨Z1888,(R Z5425 u86 86),Z1888,Z1888⟩,⟨Z2750,Z6132,Z2750,Z2750⟩⟩,⟨⟨(R Z613 u80 80),Z3875,Z7552,(R Z613 u80 80)⟩,⟨Z1408,Z5014,Z1408,Z1408⟩,⟨Z2179,Z5532,Z2179,Z2179⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6464,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z984,(R Z4314 u86 86),Z7650,Z984⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5231 u120 120),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 Z2323 109),(R Z5716 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3271,Z6752,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,Z7113,(R u1 Z37 1)⟩,⟨Z1156,(R Z4588 u127 127),(R Z7788 u94 94),Z1156⟩,⟨Z1754,Z5363,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z5828 u102 102) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3759,Z7450,(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1278 u26 26),(R Z4944 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z1968 u6 6),(R Z5455 u86 86),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R Z2836 u120 120),Z6312,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z729 16),Z4086,(R Z7588 u94 94),(R u16 Z729 16)⟩,⟨(R Z1434 u26 26),(R (R Z5032 u102 102) u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2228 107),(R Z5563 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,Z6540,Z3067,Z3067⟩⟩,⟨⟨Z1001,(R Z4348 u86 86),Z7667,Z1001⟩,⟨Z1584,Z5265,Z1584,Z1584⟩,⟨Z2435,(R Z5743 u120 120),Z2435,Z2435⟩,⟨Z3322,(R Z6797 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,Z7217,(R u65 Z117 65)⟩,⟨Z1177,(R (R Z4636 u102 102) u120 120),Z7818,Z1177⟩,⟨(R u107 Z1819 107),(R Z5382 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,Z5854,Z2654,Z2654⟩⟩,⟨⟨(R u90 Z488 90),Z3800,Z7470,(R u90 Z488 90)⟩,⟨(R u90 Z1348 90),(R (R Z4962 u86 86) u120 120),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2047,(R (R Z5473 u86 86) u102 102),Z2047,Z2047⟩,⟨Z2853,Z6372,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4206,Z7606,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1451 90),(R (R Z5053 u120 120) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2245 43),(R Z5659 u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3098,(R Z6586 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z1024,Z4396,Z7692,Z1024⟩,⟨Z1606,(R Z5284 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z5764 u102 102) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3653,Z7401,(R u72 Z174 72)⟩,⟨Z1193,(R Z4693 u120 120),Z7847,Z1193⟩,⟨Z1858,Z5403,Z1858,Z1858⟩,⟨(R u49 Z2694 49),Z5992,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3832,Z7507,(R u107 Z556 107)⟩,⟨Z1384,Z4996,Z1384,Z1384⟩,⟨(R u72 Z2082 72),(R Z5491 u86 86),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u113 Z2928 113),Z6429,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,Z4244,Z7627,Z936⟩,⟨Z1475,(R Z5210 u86 86),Z1475,Z1475⟩,⟨(R u107 Z2277 107),(R (R Z5686 u102 102) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3186 126),Z6672,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1044,Z4504,(R Z7740 u94 94),Z1044⟩,⟨Z1630,(R Z5306 u127 127),Z1630,Z1630⟩,⟨Z2522,(R (R Z5785 u120 120) u127 127),Z2522,Z2522⟩,⟨Z3464,(R Z6853 u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z7070,(R u1 Z8 1)⟩,⟨Z1108,(R Z4560 u102 102),(R Z7775 u94 94),Z1108⟩,⟨(R (R Z1674 u80 80) u94 94),Z5333,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),(R Z5811 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3716,Z7429,(R u72 Z334 72)⟩,⟨(R Z1225 u8 8),(R Z4929 u102 102),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u45 Z1898 45),(R (R Z5430 u86 86) u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2789,Z6148,Z2789,Z2789⟩⟩,⟨⟨(R Z617 u80 80),Z3883,Z7565,(R Z617 u80 80)⟩,⟨Z1412,Z5018,Z1412,Z1412⟩,⟨(R Z2204 u110 110),(R Z5541 u127 127),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),Z6476,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z989,(R Z4326 u86 86),(R Z7654 u94 94),Z989⟩,⟨Z1572,Z5249,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z5721 u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3281,Z6760,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7139 u94 94),(R u1 Z44 1)⟩,⟨Z1160,Z4604,(R Z7792 u94 94),Z1160⟩,⟨(R (R Z1780 u66 66) u102 102),Z5368,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2628,(R (R (R Z5834 u102 102) u120 120) u127 127),Z2628,Z2628⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3763,(R Z7454 u94 94),(R (R u72 Z404 72) u80 80)⟩,⟨(R u90 Z1284 90),(R Z4948 u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2015,(R Z5459 u86 86),Z2015,Z2015⟩,⟨Z2841,Z6326,Z2841,Z2841⟩⟩,⟨⟨(R Z772 u80 80),Z4100,Z7594,(R Z772 u80 80)⟩,⟨(R Z1439 u26 26),Z5037,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2233 107),Z5572,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3076,Z6558,Z3076,Z3076⟩⟩,⟨⟨Z1005,(R (R Z4355 u86 86) u120 120),Z7673,Z1005⟩,⟨Z1588,Z5270,Z1588,Z1588⟩,⟨Z2478,(R (R Z5749 u120 120) u127 127),Z2478,Z2478⟩,⟨Z3327,Z6806,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3609,(R Z7229 u94 94),(R u65 Z130 65)⟩,⟨Z1181,Z4652,Z7824,Z1181⟩,⟨Z1840,(R Z5386 u120 120),Z1840,Z1840⟩,⟨Z2669,(R Z5861 u127 127),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z498 78),Z3813,Z7477,(R u78 Z498 78)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4969,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2051,(R (R Z5477 u86 86) u120 120),Z2051,Z2051⟩,⟨Z2857,Z6402,Z2857,Z2857⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4218,Z7612,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1455 90),Z5196,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2249 43),Z5665,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3102,(R Z6597 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z1028,(R Z4406 u120 120),(R Z7704 u94 94),Z1028⟩,⟨Z1615,(R (R Z5288 u102 102) u120 120),Z1615,Z1615⟩,⟨(R u113 Z2510 113),Z5769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3388,Z6827,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3672,Z7406,(R u72 Z184 72)⟩,⟨Z1198,Z4698,Z1198,Z1198⟩,⟨Z1866,(R Z5408 u120 120),Z1866,Z1866⟩,⟨(R u113 Z2712 113),Z6005,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z567,Z3848,Z7525,Z567⟩,⟨Z1388,(R Z5001 u127 127),Z1388,Z1388⟩,⟨Z2102,(R Z5496 u86 86),Z2102,Z2102⟩,⟨Z2949,Z6434,Z2949,Z2949⟩⟩,⟨⟨Z958,Z4258,Z7632,Z958⟩,⟨Z1492,(R (R Z5214 u86 86) u102 102),Z1492,Z1492⟩,⟨(R u45 Z2298 45),(R Z5694 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z6688,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1065,Z4520,Z7752,Z1065⟩,⟨Z1636,(R Z5313 u86 86),Z1636,Z1636⟩,⟨(R u49 Z2526 49),(R Z5791 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3471,Z6858,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,Z7077,(R u1 Z14 1)⟩,⟨Z1148,Z4570,(R Z7779 u94 94),Z1148⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5339 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5818 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z346,Z3722,Z7433,Z346⟩,⟨(R u72 Z1233 72),Z4934,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1944,(R (R Z5446 u86 86) u102 102),Z1944,Z1944⟩,⟨Z2797,Z6168,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3919,Z7571,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1420,Z5023,Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z5546,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),Z6484,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z993,(R Z4332 u86 86),(R Z7658 u94 94),Z993⟩,⟨Z1576,Z5255,Z1576,Z1576⟩,⟨(R u45 Z2334 45),(R Z5727 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3302 126),(R Z6784 u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R Z7144 u94 94),(R u1 Z91 1)⟩,⟨Z1164,Z4612,Z7797,Z1164⟩,⟨(R u43 Z1789 43),Z5373,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,(R Z5842 u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z440 65),Z3771,(R Z7458 u94 94),(R u65 Z440 65)⟩,⟨Z1306,(R Z4954 u86 86),Z1306,Z1306⟩,⟨Z2021,(R Z5464 u86 86),Z2021,Z2021⟩,⟨Z2845,Z6336,Z2845,Z2845⟩⟩,⟨⟨Z776,(R Z4108 u120 120),(R Z7598 u94 94),Z776⟩,⟨(R u90 Z1443 90),Z5042,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2237 107),(R Z5577 u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3083,(R Z6572 u94 94),Z3083,Z3083⟩⟩,⟨⟨Z1009,(R (R Z4368 u86 86) u127 127),Z7677,Z1009⟩,⟨Z1592,Z5274,Z1592,Z1592⟩,⟨(R Z2486 u80 80),Z5755,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3337,Z6811,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3620,(R Z7248 u94 94),(R Z162 u8 8)⟩,⟨Z1185,(R Z4660 u120 120),Z7834,Z1185⟩,⟨Z1847,(R Z5392 u102 102),Z1847,Z1847⟩,⟨(R Z2676 u120 120),(R (R Z5870 u120 120) u127 127),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3823,Z7482,(R u43 Z522 43)⟩,⟨Z1360,Z4973,Z1360,Z1360⟩,⟨Z2057,(R (R Z5482 u86 86) u102 102),Z2057,Z2057⟩,⟨Z2861,Z6412,Z2861,Z2861⟩⟩,⟨⟨Z883,Z4228,Z7619,Z883⟩,⟨Z1459,(R Z5200 u102 102),Z1459,Z1459⟩,⟨(R u107 Z2269 107),Z5669,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3119 45),Z6608,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1032,(R Z4418 u127 127),Z7722,Z1032⟩,⟨(R Z1622 u127 127),(R Z5294 u120 120),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2514 113),Z5774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,Z6843,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3680,Z7415,(R Z191 u66 66)⟩,⟨Z1202,(R Z4707 u127 127),Z1202,Z1202⟩,⟨Z1877,(R (R Z5414 u120 120) u127 127),Z1877,Z1877⟩,⟨(R u113 Z2719 113),Z6012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3859,(R Z7532 u94 94),(R u16 Z577 16)⟩,⟨Z1395,Z5005,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5502 u86 86) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6440,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z967,Z4276,Z7640,Z967⟩,⟨Z1509,(R (R Z5218 u86 86) u120 120),Z1509,Z1509⟩,⟨(R u45 Z2306 45),(R Z5702 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3232,Z6712,Z3232,Z3232⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z4533,Z7757,(R (R Z1089 u69 69) u86 86)⟩,⟨Z1640,(R Z5318 u86 86),Z1640,Z1640⟩,⟨(R u49 Z2530 49),Z5796,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z6865,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7098 u94 94),(R u65 Z27 65)⟩,⟨Z1152,(R Z4575 u120 120),(R Z7784 u94 94),Z1152⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5358,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5823 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3739,Z7446,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1254,Z4940,Z1254,Z1254⟩,⟨Z1964,(R (R Z5450 u86 86) u120 120),Z1964,Z1964⟩,⟨Z2813,Z6298,Z2813,Z2813⟩⟩,⟨⟨(R u109 Z663 109),Z4066,Z7575,(R u109 Z663 109)⟩,⟨Z1430,(R Z5028 u127 127),Z1430,Z1430⟩,⟨(R u43 Z2224 43),Z5554,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3053,Z6532,Z3053,Z3053⟩⟩,⟨⟨Z997,(R (R Z4340 u86 86) u102 102),Z7663,Z997⟩,⟨Z1580,(R Z5260 u102 102),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5733,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6788,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,Z7189,(R u1 Z102 1)⟩,⟨Z1168,(R Z4626 u102 102),Z7804,Z1168⟩,⟨(R u43 Z1802 43),Z5377,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2650,(R Z5847 u120 120),Z2650,Z2650⟩⟩,⟨⟨Z463,Z3794,Z7463,Z463⟩,⟨(R u90 Z1341 90),(R (R Z4958 u86 86) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2035,(R Z5468 u86 86),Z2035,Z2035⟩,⟨Z2849,Z6352,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z796 16),Z4192,(R Z7602 u94 94),(R u16 Z796 16)⟩,⟨Z1447,(R Z5047 u120 120),Z1447,Z1447⟩,⟨(R u107 Z2241 107),(R (R Z5583 u120 120) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3093,(R Z6581 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z1019,Z4380,Z7682,Z1019⟩,⟨Z1600,Z5279,Z1600,Z1600⟩,⟨(R u49 Z2495 49),(R Z5760 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z6815,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3639,(R Z7261 u94 94),(R Z166 u8 8)⟩,⟨Z1189,Z4676,Z7841,Z1189⟩,⟨Z1852,Z5398,Z1852,Z1852⟩,⟨(R Z2680 u120 120),Z5976,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3828,Z7493,(R u107 Z547 107)⟩,⟨Z1368,Z4992,Z1368,Z1368⟩,⟨Z2066,(R (R (R Z5487 u86 86) u102 102) u127 127),Z2066,Z2066⟩,⟨Z2866,Z6420,Z2866,Z2866⟩⟩,⟨⟨(R Z907 u26 26),(R Z4237 u120 120),Z7623,(R Z907 u26 26)⟩,⟨Z1468,(R Z5204 u120 120),Z1468,Z1468⟩,⟨(R u107 Z2273 107),(R Z5681 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6618,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z1038,Z4488,(R Z7736 u94 94),Z1038⟩,⟨Z1626,Z5300,Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R Z5779 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R Z6849 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3686,Z7419,(R Z321 u8 8)⟩,⟨Z1210,(R (R Z4718 u120 120) u127 127),Z1210,Z1210⟩,⟨Z1884,(R Z5421 u86 86),Z1884,Z1884⟩,⟨Z2734,Z6116,Z2734,Z2734⟩⟩,⟨⟨Z599,Z3863,(R Z7536 u94 94),Z599⟩,⟨Z1401,Z5009,Z1401,Z1401⟩,⟨Z2175,Z5521,Z2175,Z2175⟩,⟨(R u126 Z2983 126),Z6454,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z979,Z4296,Z7646,Z979⟩,⟨(R Z1516 u94 94),Z5224,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),Z5711,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z6742,Z3237,Z3237⟩⟩,⟨⟨(R Z1094 u69 69),(R Z4540 u120 120),Z7764,(R Z1094 u69 69)⟩,⟨(R u16 Z1645 16),(R Z5322 u86 86),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2550 113),(R Z5801 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z6871,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z6877,(R u1 Z5 1)⟩,⟨Z1102,Z4555,(R Z7772 u94 94),Z1102⟩,⟨Z1669,Z5329,Z1669,Z1669⟩,⟨(R u113 Z2555 113),(R Z5807 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3710,Z7426,(R u72 Z331 72)⟩,⟨(R Z1222 u8 8),Z4926,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1889,(R Z5426 u86 86),Z1889,Z1889⟩,⟨(R Z2756 u62 62),(R Z6136 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z614 u80 80),Z3880,Z7556,(R Z614 u80 80)⟩,⟨Z1409,Z5015,Z1409,Z1409⟩,⟨Z2201,Z5535,Z2201,Z2201⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6470,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z985,(R Z4322 u86 86),Z7651,Z985⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z5234 u127 127),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2324 109),(R Z5717 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3272,(R Z6755 u94 94),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,Z7114,(R u1 Z38 1)⟩,⟨Z1157,(R Z4592 u102 102),(R Z7789 u94 94),Z1157⟩,⟨Z1755,Z5364,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z5829 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3760,Z7451,(R u72 (R u70 Z392 70) 72)⟩,⟨(R Z1279 u26 26),Z4945,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z1969 u6 6),(R (R Z5456 u86 86) u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z6314 u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4090 u102 102),Z7589,(R u16 Z732 16)⟩,⟨(R Z1435 u26 26),(R Z5033 u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2229 107),(R (R Z5565 u102 102) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3070,Z6548,Z3070,Z3070⟩⟩,⟨⟨Z1002,(R Z4350 u86 86),Z7668,Z1002⟩,⟨Z1585,(R Z5267 u127 127),Z1585,Z1585⟩,⟨(R u16 Z2450 16),Z5744,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3324,Z6798,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3603,(R Z7218 u94 94),(R u65 Z118 65)⟩,⟨Z1178,(R Z4640 u102 102),Z7819,Z1178⟩,⟨(R u107 Z1828 107),Z5383,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2663,(R Z5856 u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3803,Z7474,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),(R Z4963 u86 86),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2048,(R Z5474 u86 86),Z2048,Z2048⟩,⟨Z2854,Z6384,Z2854,Z2854⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4208,Z7607,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 Z1452 90),(R Z5055 u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2246 43),(R Z5662 u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3099,(R Z6587 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1025,Z4398,Z7693,Z1025⟩,⟨Z1609,(R Z5285 u102 102),Z1609,Z1609⟩,⟨(R u113 Z2507 113),(R Z5765 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z6824,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3654,(R Z7402 u94 94),Z175⟩,⟨Z1194,(R Z4694 u120 120),Z7850,Z1194⟩,⟨Z1859,(R Z5404 u120 120),Z1859,Z1859⟩,⟨(R u49 Z2700 49),(R Z5994 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3842,Z7508,(R u107 Z557 107)⟩,⟨Z1385,Z4997,Z1385,Z1385⟩,⟨(R u72 Z2084 72),(R (R Z5493 u86 86) u127 127),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u113 Z2934 113),Z6430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,(R Z4252 u127 127),Z7628,Z941⟩,⟨Z1477,(R Z5211 u86 86),Z1477,Z1477⟩,⟨(R u107 Z2278 107),Z5688,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3189 126),Z6677,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1057,(R Z4512 u127 127),Z7743,Z1057⟩,⟨(R u16 Z1631 16),(R Z5307 u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2523 49),(R Z5787 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R Z6855 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7072,(R u1 Z9 1)⟩,⟨Z1110,Z4564,(R Z7776 u94 94),Z1110⟩,⟨(R (R Z1675 u80 80) u94 94),Z5335,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2575,(R (R Z5813 u120 120) u127 127),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z335 72),Z3718,Z7430,(R u72 Z335 72)⟩,⟨(R Z1226 u8 8),Z4931,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 Z1899 45),(R Z5443 u86 86),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2792,Z6152,Z2792,Z2792⟩⟩,⟨⟨Z618,Z3884,Z7568,Z618⟩,⟨Z1413,(R Z5020 u127 127),Z1413,Z1413⟩,⟨(R Z2206 u110 110),Z5542,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3018 43),Z6477,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z990,(R Z4327 u86 86),(R Z7655 u94 94),Z990⟩,⟨Z1573,(R Z5250 u102 102),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u110 110),Z5722,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3282,Z6779,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7140 u94 94),(R u1 Z45 1)⟩,⟨Z1161,(R Z4606 u120 120),(R Z7793 u94 94),Z1161⟩,⟨(R Z1781 u66 66),(R Z5369 u120 120),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2633,(R (R Z5836 u102 102) u127 127),Z2633,Z2633⟩⟩,⟨⟨Z406,Z3765,(R Z7455 u94 94),Z406⟩,⟨(R u90 Z1286 90),Z4949,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2017,(R (R Z5460 u86 86) u120 120),Z2017,Z2017⟩,⟨Z2842,Z6328,Z2842,Z2842⟩⟩,⟨⟨(R Z773 u80 80),Z4102,Z7595,(R Z773 u80 80)⟩,⟨(R u90 Z1440 90),(R Z5038 u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2234 107),(R Z5573 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3077,Z6560,Z3077,Z3077⟩⟩,⟨⟨Z1006,(R (R Z4356 u86 86) u120 120),Z7674,Z1006⟩,⟨Z1589,Z5271,Z1589,Z1589⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5751 u127 127),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3328,Z6808,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7230,Z139⟩,⟨Z1182,Z4654,Z7826,Z1182⟩,⟨Z1841,Z5387,Z1841,Z1841⟩,⟨Z2670,(R Z5863 u120 120),Z2670,Z2670⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3817,Z7478,(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4970,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2052,(R Z5478 u86 86),Z2052,Z2052⟩,⟨Z2858,Z6404,Z2858,Z2858⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4220,Z7613,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1456,Z5197,Z1456,Z1456⟩,⟨(R u43 Z2250 43),Z5666,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3103,(R Z6598 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z1029,(R Z4408 u120 120),Z7707,Z1029⟩,⟨Z1619,(R Z5289 u102 102),Z1619,Z1619⟩,⟨(R u113 Z2511 113),(R Z5770 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3412,Z6833,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3674,Z7411,(R u72 Z185 72)⟩,⟨Z1199,Z4700,Z1199,Z1199⟩,⟨Z1869,Z5409,Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z6006,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3849,Z7526,(R u16 Z570 16)⟩,⟨Z1391,Z5002,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5498 u86 86) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2960,Z6435,Z2960,Z2960⟩⟩,⟨⟨Z959,Z4266,Z7633,Z959⟩,⟨Z1503,(R Z5215 u86 86),Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R Z5697 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z6692,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1067,(R Z4524 u102 102),Z7753,Z1067⟩,⟨(R u16 Z1637 16),(R Z5315 u86 86),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2527 49),(R (R Z5792 u102 102) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3472,Z6860,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,Z7078,(R u1 Z16 1)⟩,⟨Z1149,Z4572,(R Z7781 u94 94),Z1149⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5352,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z5819 u102 102) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u69 69),Z3733,Z7443,(R Z352 u69 69)⟩,⟨(R u72 Z1235 72),(R Z4936 u127 127),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1949,(R Z5447 u86 86),Z1949,Z1949⟩,⟨Z2807,Z6182,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4056,Z7572,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1421,Z5024,Z1421,Z1421⟩,⟨(R u43 Z2214 43),(R Z5547 u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),Z6492,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z994,(R Z4334 u86 86),(R Z7659 u94 94),Z994⟩,⟨Z1577,(R Z5257 u127 127),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5729 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3303 126),Z6785,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,Z7153,(R u1 Z92 1)⟩,⟨Z1165,(R Z4618 u127 127),Z7798,Z1165⟩,⟨(R u43 Z1792 43),(R Z5374 u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2647,(R Z5843 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R Z7460 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1335 90),(R Z4955 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2025,(R (R Z5465 u86 86) u102 102),Z2025,Z2025⟩,⟨Z2846,Z6340,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z783 16),Z4112,(R Z7599 u94 94),(R u16 Z783 16)⟩,⟨Z1444,(R Z5043 u120 120),Z1444,Z1444⟩,⟨(R u107 Z2238 107),Z5578,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3085,(R Z6574 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z1016,Z4374,Z7678,Z1016⟩,⟨Z1593,(R Z5276 u127 127),Z1593,Z1593⟩,⟨(R u49 Z2490 49),Z5756,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,Z6812,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3633,Z7253,(R Z163 u8 8)⟩,⟨Z1186,Z4664,Z7836,Z1186⟩,⟨Z1849,(R (R Z5393 u102 102) u120 120),Z1849,Z1849⟩,⟨(R Z2677 u120 120),Z5930,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3825,Z7483,(R u43 Z531 43)⟩,⟨Z1361,Z4974,Z1361,Z1361⟩,⟨Z2060,(R (R Z5483 u86 86) u102 102),Z2060,Z2060⟩,⟨Z2862,(R Z6414 u94 94),Z2862,Z2862⟩⟩,⟨⟨(R Z904 u26 26),Z4232,Z7620,(R Z904 u26 26)⟩,⟨Z1464,Z5201,Z1464,Z1464⟩,⟨(R u107 Z2270 107),(R Z5671 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),Z6609,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1033,(R Z4420 u127 127),Z7729,Z1033⟩,⟨(R Z1623 u127 127),(R Z5297 u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2515 113),(R Z5775 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,Z6844,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3682,Z7416,(R u1 Z206 1)⟩,⟨Z1203,(R Z4708 u127 127),Z1203,Z1203⟩,⟨Z1879,(R Z5416 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2720 113),Z6020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z3860,(R Z7533 u94 94),Z579⟩,⟨Z1397,Z5006,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5503 u86 86) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6442,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z968,Z4280,(R Z7643 u94 94),Z968⟩,⟨(R Z1513 u94 94),(R Z5219 u86 86),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),(R (R Z5704 u120 120) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3234,Z6735,Z3234,Z3234⟩⟩,⟨⟨(R Z1090 u86 86),Z4534,Z7758,(R Z1090 u86 86)⟩,⟨(R u16 Z1641 16),(R (R Z5319 u86 86) u102 102),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2531 49),Z5797,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z6866,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,Z7102,(R u65 Z31 65)⟩,⟨Z1153,(R Z4576 u120 120),(R Z7785 u94 94),Z1153⟩,⟨Z1731,(R Z5359 u120 120),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z5824 u102 102) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3741,Z7447,(R u72 Z385 72)⟩,⟨Z1267,Z4941,Z1267,Z1267⟩,⟨(R Z1965 u6 6),(R Z5451 u86 86),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2829,Z6300,Z2829,Z2829⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4080,Z7576,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1431,(R Z5029 u102 102),Z1431,Z1431⟩,⟨(R u43 Z2225 43),Z5556,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3054,(R Z6534 u94 94),Z3054,Z3054⟩⟩,⟨⟨Z998,(R Z4342 u86 86),Z7664,Z998⟩,⟨Z1581,Z5262,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5738,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3317,Z6789,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,Z7190,(R u1 Z104 1)⟩,⟨Z1172,(R Z4628 u102 102),Z7811,Z1172⟩,⟨Z1807,(R Z5378 u120 120),Z1807,Z1807⟩,⟨Z2651,(R (R Z5849 u120 120) u127 127),Z2651,Z2651⟩⟩,⟨⟨Z474,Z3795,Z7464,Z474⟩,⟨(R u90 Z1342 90),(R Z4959 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2043,(R (R Z5469 u86 86) u120 120),Z2043,Z2043⟩,⟨Z2850,Z6356,Z2850,Z2850⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4194 u86 86),(R Z7603 u94 94),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1448,Z5048,Z1448,Z1448⟩,⟨Z2242,(R Z5585 u127 127),Z2242,Z2242⟩,⟨Z3095,(R Z6582 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z1020,Z4384,Z7683,Z1020⟩,⟨Z1601,Z5280,Z1601,Z1601⟩,⟨(R u49 Z2496 49),(R Z5761 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,Z6819,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3641,(R Z7264 u94 94),(R Z167 u8 8)⟩,⟨Z1190,(R Z4678 u120 120),Z7843,Z1190⟩,⟨Z1853,(R Z5399 u120 120),Z1853,Z1853⟩,⟨Z2681,Z5978,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z548 107),Z3829,Z7497,(R u107 Z548 107)⟩,⟨Z1369,Z4993,Z1369,Z1369⟩,⟨(R Z2072 u8 8),(R Z5488 u86 86),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2893,Z6422,Z2893,Z2893⟩⟩,⟨⟨(R Z908 u26 26),(R Z4238 u120 120),Z7624,(R Z908 u26 26)⟩,⟨Z1471,Z5205,Z1471,Z1471⟩,⟨(R u107 Z2274 107),(R Z5682 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3150 109),Z6620,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1040,Z4496,(R Z7737 u94 94),Z1040⟩,⟨Z1627,(R Z5302 u127 127),Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z5780,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,(R Z6850 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3690,Z7420,(R Z323 u8 8)⟩,⟨Z1212,(R (R Z4720 u120 120) u127 127),Z1212,Z1212⟩,⟨Z1885,(R Z5422 u86 86),Z1885,Z1885⟩,⟨Z2737,Z6118,Z2737,Z2737⟩⟩,⟨⟨Z605,Z3864,(R Z7538 u94 94),Z605⟩,⟨Z1403,(R Z5011 u127 127),Z1403,Z1403⟩,⟨Z2176,Z5522,Z2176,Z2176⟩,⟨(R u126 Z2984 126),Z6456,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z980,(R Z4300 u120 120),Z7647,Z980⟩,⟨(R Z1517 u94 94),Z5225,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),Z5712,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3264,Z6743,Z3264,Z3264⟩⟩,⟨⟨Z1096,Z4544,Z7765,Z1096⟩,⟨Z1647,(R (R Z5323 u86 86) u120 120),Z1647,Z1647⟩,⟨(R u113 Z2551 113),Z5802,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z6872,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,Z6882,(R u1 Z6 1)⟩,⟨Z1104,Z4556,(R Z7773 u94 94),Z1104⟩,⟨(R (R Z1672 u80 80) u94 94),Z5330,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),Z5808,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3712,Z7427,(R u72 Z332 72)⟩,⟨Z1223,Z4927,Z1223,Z1223⟩,⟨Z1890,(R (R Z5427 u86 86) u120 120),Z1890,Z1890⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),Z6138,(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z615,Z3881,Z7557,Z615⟩,⟨Z1410,Z5016,Z1410,Z1410⟩,⟨(R Z2202 u110 110),Z5537,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,Z6472,Z2999,Z2999⟩⟩,⟨⟨Z986,(R Z4324 u86 86),(R Z7652 u94 94),Z986⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5247,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3273,Z6756,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R Z7128 u94 94),(R u1 Z39 1)⟩,⟨Z1158,Z4596,(R Z7790 u94 94),Z1158⟩,⟨Z1756,(R Z5365 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R (R Z5831 u102 102) u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3761,Z7452,(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1281 90),Z4946,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1996,(R Z5457 u86 86),Z1996,Z1996⟩,⟨(R (R Z2838 u120 120) u127 127),(R Z6316 u94 94),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z750,(R Z4092 u102 102),Z7592,Z750⟩,⟨(R Z1436 u26 26),(R (R Z5035 u102 102) u127 127),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2230 107),Z5566,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3073,Z6552,Z3073,Z3073⟩⟩,⟨⟨Z1003,(R Z4352 u86 86),Z7669,Z1003⟩,⟨Z1586,Z5268,Z1586,Z1586⟩,⟨(R u16 Z2455 16),(R Z5746 u127 127),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,Z7221,(R u65 Z126 65)⟩,⟨Z1179,(R (R Z4646 u102 102) u127 127),Z7820,Z1179⟩,⟨Z1833,Z5384,Z1833,Z1833⟩,⟨Z2664,(R Z5857 u120 120),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),Z3810,Z7475,(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),(R (R Z4965 u86 86) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2049,(R Z5475 u86 86),Z2049,Z2049⟩,⟨Z2855,Z6392,Z2855,Z2855⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4212,Z7608,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u90 Z1453 90),(R Z5193 u86 86),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2247 43),Z5663,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3100,(R Z6588 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z1026,Z4402,(R Z7697 u94 94),Z1026⟩,⟨Z1610,(R Z5286 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R (R Z5767 u102 102) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z6825,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z176,Z3656,Z7403,Z176⟩,⟨Z1195,(R Z4695 u120 120),Z7851,Z1195⟩,⟨Z1862,Z5405,Z1862,Z1862⟩,⟨Z2705,(R Z5996 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u107 Z558 107),Z3843,Z7509,(R u107 Z558 107)⟩,⟨Z1386,(R Z4998 u120 120),Z1386,Z1386⟩,⟨(R u72 Z2093 72),(R Z5494 u86 86),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2942,Z6432,Z2942,Z2942⟩⟩,⟨⟨Z945,(R Z4254 u86 86),Z7629,Z945⟩,⟨Z1483,(R Z5212 u86 86),Z1483,Z1483⟩,⟨Z2294,(R Z5689 u120 120),Z2294,Z2294⟩,⟨(R u126 Z3195 126),Z6680,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1063,Z4516,Z7744,Z1063⟩,⟨Z1632,(R (R Z5309 u120 120) u127 127),Z1632,Z1632⟩,⟨(R u49 Z2524 49),(R Z5789 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z6856,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R Z7073 u94 94),(R u1 Z11 1)⟩,⟨Z1113,Z4566,(R Z7777 u94 94),Z1113⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5336 u120 120),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2576 49),(R Z5815 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z336 72),Z3719,Z7431,(R u72 Z336 72)⟩,⟨(R Z1227 u8 8),Z4932,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z1930 109),(R Z5444 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2795,Z6156,Z2795,Z2795⟩⟩,⟨⟨(R u45 Z634 45),Z3885,(R Z7569 u94 94),(R u45 Z634 45)⟩,⟨Z1418,(R Z5021 u102 102),Z1418,Z1418⟩,⟨(R u43 Z2211 43),Z5544,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3028 107),Z6478,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z991,(R Z4328 u86 86),(R Z7656 u94 94),Z991⟩,⟨Z1574,Z5253,Z1574,Z1574⟩,⟨(R u45 Z2330 45),(R Z5724 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3283,Z6780,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R Z7141 u94 94),Z88⟩,⟨Z1162,(R Z4608 u120 120),(R Z7795 u94 94),Z1162⟩,⟨(R (R Z1782 u66 66) u102 102),Z5370,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2639,(R Z5839 u120 120),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R Z7456 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1287 90),(R Z4951 u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2018,(R Z5461 u86 86),Z2018,Z2018⟩,⟨Z2843,Z6332,Z2843,Z2843⟩⟩,⟨⟨(R Z774 u80 80),Z4104,Z7596,(R Z774 u80 80)⟩,⟨(R u90 Z1441 90),Z5039,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2235 107),Z5574,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3078,Z6566,Z3078,Z3078⟩⟩,⟨⟨Z1007,(R Z4360 u86 86),Z7675,Z1007⟩,⟨Z1590,Z5272,Z1590,Z1590⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z5753 u102 102),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3333,(R Z6809 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7232,Z141⟩,⟨Z1183,Z4656,Z7831,Z1183⟩,⟨Z1843,(R Z5389 u127 127),Z1843,Z1843⟩,⟨Z2674,(R (R Z5865 u120 120) u127 127),Z2674,Z2674⟩⟩,⟨⟨Z512,Z3818,Z7479,Z512⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4971 u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2054,(R (R Z5480 u86 86) u127 127),Z2054,Z2054⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4222 u102 102),Z7614,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1457,Z5198,Z1457,Z1457⟩,⟨(R u43 Z2251 43),Z5667,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3104,(R Z6599 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z1030,Z4410,Z7708,Z1030⟩,⟨(R Z1620 u127 127),(R (R Z5291 u102 102) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2512 113),Z5771,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R Z6839 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3675,Z7413,(R u72 Z186 72)⟩,⟨Z1200,(R Z4705 u127 127),Z1200,Z1200⟩,⟨Z1873,(R Z5411 u127 127),Z1873,Z1873⟩,⟨(R u113 Z2714 113),Z6007,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z573,Z3854,Z7527,Z573⟩,⟨Z1393,Z5003,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5499 u86 86) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6436,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z960,Z4268,(R Z7634 u94 94),Z960⟩,⟨Z1506,(R Z5216 u86 86),Z1506,Z1506⟩,⟨(R u45 Z2300 45),(R Z5698 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6700,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1068,Z4528,Z7754,Z1068⟩,⟨Z1638,(R Z5316 u86 86),Z1638,Z1638⟩,⟨(R u49 Z2528 49),(R Z5793 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3473,Z6863,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R Z7086 u94 94),(R u1 Z18 1)⟩,⟨Z1150,(R Z4573 u120 120),(R Z7782 u94 94),Z1150⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5353,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5820 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3735,(R Z7444 u94 94),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u72 Z1244 72),(R Z4937 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1955,(R Z5448 u86 86),Z1955,Z1955⟩,⟨Z2809,Z6232,Z2809,Z2809⟩⟩,⟨⟨(R u109 Z657 109),(R Z4062 u86 86),Z7573,(R u109 Z657 109)⟩,⟨Z1422,(R Z5025 u120 120),Z1422,Z1422⟩,⟨(R u43 Z2222 43),Z5548,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3047 u127 127),Z6504,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z995,(R Z4336 u86 86),Z7660,Z995⟩,⟨Z1578,Z5258,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5731 u102 102) u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3306 126),Z6786,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3583,Z7158,(R u1 Z100 1)⟩,⟨Z1166,(R Z4620 u127 127),Z7802,Z1166⟩,⟨(R u43 Z1793 43),Z5375,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2648,Z5844,Z2648,Z2648⟩⟩,⟨⟨Z455,Z3774,Z7461,Z455⟩,⟨(R u90 Z1336 90),(R Z4956 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2032,(R Z5466 u86 86),Z2032,Z2032⟩,⟨Z2847,Z6348,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z784 16),(R Z4118 u127 127),(R Z7600 u94 94),(R u16 Z784 16)⟩,⟨Z1445,Z5044,Z1445,Z1445⟩,⟨(R u107 Z2239 107),(R Z5580 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3087,(R Z6578 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z1017,Z4376,Z7679,Z1017⟩,⟨Z1594,(R Z5277 u102 102),Z1594,Z1594⟩,⟨(R u49 Z2491 49),(R Z5757 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3341,Z6813,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3635,(R Z7257 u94 94),(R Z164 u8 8)⟩,⟨Z1187,(R Z4672 u127 127),Z7837,Z1187⟩,⟨Z1850,(R Z5394 u102 102),Z1850,Z1850⟩,⟨Z2678,Z5960,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z542 107),Z3826,Z7485,(R u107 Z542 107)⟩,⟨Z1362,(R Z4975 u120 120),Z1362,Z1362⟩,⟨Z2061,(R (R (R Z5484 u86 86) u102 102) u120 120),Z2061,Z2061⟩,⟨Z2864,(R Z6416 u94 94),Z2864,Z2864⟩⟩,⟨⟨(R Z905 u26 26),Z4234,Z7621,(R Z905 u26 26)⟩,⟨Z1466,Z5202,Z1466,Z1466⟩,⟨(R u107 Z2271 107),Z5675,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6612,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z1036,Z4472,(R Z7733 u94 94),Z1036⟩,⟨(R Z1624 u127 127),Z5298,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2516 113),Z5776,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z6846,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z300,Z3683,Z7417,Z300⟩,⟨Z1205,(R Z4710 u120 120),Z1205,Z1205⟩,⟨Z1880,(R Z5419 u86 86),Z1880,Z1880⟩,⟨(R u113 Z2725 113),Z6028,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3861,(R Z7534 u94 94),(R u16 Z582 16)⟩,⟨Z1398,Z5007,Z1398,Z1398⟩,⟨Z2155,(R (R (R Z5505 u86 86) u120 120) u127 127),Z2155,Z2155⟩,⟨(R u126 Z2973 126),Z6446,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z969,(R Z4284 u102 102),Z7644,Z969⟩,⟨(R Z1514 u94 94),(R (R Z5221 u86 86) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),Z5708,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3235,(R Z6739 u94 94),Z3235,Z3235⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4535,Z7759,(R (R Z1091 u69 69) u86 86)⟩,⟨(R u16 Z1642 16),(R Z5320 u86 86),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2532 49),(R Z5798 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,Z6869,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,Z7103,(R u65 Z32 65)⟩,⟨Z1154,Z4580,(R Z7786 u94 94),Z1154⟩,⟨Z1742,Z5360,Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z5825 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3756,Z7448,(R u72 Z386 72)⟩,⟨(R Z1275 u26 26),Z4942,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z1966 u6 6),(R (R Z5453 u86 86) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6302,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4082,Z7577,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1432,(R Z5030 u102 102),Z1432,Z1432⟩,⟨(R u107 Z2226 107),(R Z5558 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3063,(R Z6536 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z999,(R Z4344 u86 86),Z7665,Z999⟩,⟨Z1582,Z5263,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5739 u120 120),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,Z6794,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3599,(R Z7193 u94 94),(R u65 Z115 65)⟩,⟨Z1175,(R Z4630 u102 102),Z7814,Z1175⟩,⟨(R u107 Z1815 107),Z5379,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z5851 u127 127),Z2652,Z2652⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3797,Z7468,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),(R Z4960 u86 86),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2044,(R Z5470 u86 86),Z2044,Z2044⟩,⟨Z2851,Z6364,Z2851,Z2851⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4196 u86 86),(R Z7604 u94 94),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1449,(R Z5050 u127 127),Z1449,Z1449⟩,⟨(R u43 Z2243 43),Z5653,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3096,(R Z6584 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z1021,(R Z4390 u102 102),Z7684,Z1021⟩,⟨Z1603,(R Z5281 u120 120),Z1603,Z1603⟩,⟨(R u49 Z2499 49),(R Z5762 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3355,(R Z6820 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3649,Z7272,(R u72 Z172 72)⟩,⟨Z1191,(R Z4680 u120 120),Z7844,Z1191⟩,⟨Z1856,Z5400,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z5980,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3830,Z7502,(R u107 Z551 107)⟩,⟨Z1371,(R Z4994 u102 102),Z1371,Z1371⟩,⟨(R Z2075 u8 8),(R Z5489 u86 86),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R u49 Z2898 49),Z6426,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4239 u120 120),Z7625,(R u90 Z924 90)⟩,⟨Z1472,(R Z5207 u127 127),Z1472,Z1472⟩,⟨(R u107 Z2275 107),(R (R Z5683 u102 102) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),Z6628,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1041,(R Z4498 u120 120),(R Z7738 u94 94),Z1041⟩,⟨(R u16 Z1628 16),(R Z5303 u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2520 113),(R Z5782 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3462,(R Z6851 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3691,Z7422,(R Z324 u8 8)⟩,⟨Z1214,(R Z4728 u127 127),Z1214,Z1214⟩,⟨Z1886,(R (R Z5423 u86 86) u102 102),Z1886,Z1886⟩,⟨Z2746,Z6120,Z2746,Z2746⟩⟩,⟨⟨Z611,Z3866,Z7541,Z611⟩,⟨Z1404,Z5012,Z1404,Z1404⟩,⟨Z2177,Z5527,Z2177,Z2177⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6458 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z981,Z4302,Z7648,Z981⟩,⟨Z1521,Z5228,Z1521,Z1521⟩,⟨(R u109 Z2321 109),(R Z5713 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3269,Z6745,Z3269,Z3269⟩⟩,⟨⟨Z1097,(R Z4552 u127 127),(R Z7769 u94 94),Z1097⟩,⟨Z1656,(R Z5324 u86 86),Z1656,Z1656⟩,⟨(R u113 Z2552 113),(R Z5803 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z6873,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7069,(R u1 Z7 1)⟩,⟨Z1106,(R Z4558 u102 102),(R Z7774 u94 94),Z1106⟩,⟨(R Z1673 u94 94),Z5331,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),(R Z5810 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3715,Z7428,(R u72 Z333 72)⟩,⟨(R Z1224 u8 8),Z4928,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z1892 45),(R Z5428 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,Z6140,Z2787,Z2787⟩⟩,⟨⟨(R Z616 u80 80),Z3882,Z7558,(R Z616 u80 80)⟩,⟨Z1411,(R Z5017 u120 120),Z1411,Z1411⟩,⟨(R Z2203 u110 110),(R Z5538 u120 120),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),Z6474,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z988,(R Z4325 u86 86),(R Z7653 u94 94),Z988⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5248,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2326 109),Z5720,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3274,Z6758,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7138 u94 94),(R u1 Z43 1)⟩,⟨Z1159,Z4602,(R Z7791 u94 94),Z1159⟩,⟨(R (R Z1779 u66 66) u102 102),Z5367,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2626,(R (R Z5832 u102 102) u120 120),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z398 72),Z3762,(R Z7453 u94 94),(R u72 Z398 72)⟩,⟨(R u90 Z1283 90),Z4947,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2006,(R Z5458 u86 86),Z2006,Z2006⟩,⟨(R Z2839 u127 127),Z6320,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z767,Z4096,Z7593,Z767⟩,⟨(R Z1437 u26 26),Z5036,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2232 107),Z5567,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3075,Z6554,Z3075,Z3075⟩⟩,⟨⟨Z1004,(R (R Z4354 u86 86) u120 120),Z7672,Z1004⟩,⟨Z1587,(R Z5269 u102 102),Z1587,Z1587⟩,⟨Z2456,(R Z5747 u120 120),Z2456,Z2456⟩,⟨Z3326,Z6801,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3608,Z7228,(R u65 Z128 65)⟩,⟨Z1180,(R (R Z4648 u102 102) u127 127),Z7823,Z1180⟩,⟨Z1837,Z5385,Z1837,Z1837⟩,⟨Z2668,(R (R Z5859 u120 120) u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3811,Z7476,(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4968,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2050,(R Z5476 u86 86),Z2050,Z2050⟩,⟨Z2856,Z6400,Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4216,Z7611,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u90 Z1454 90),Z5194,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2248 43),(R Z5664 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3101,(R Z6592 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z1027,Z4404,(R Z7701 u94 94),Z1027⟩,⟨Z1612,(R Z5287 u102 102),Z1612,Z1612⟩,⟨(R u113 Z2509 113),Z5768,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3386,Z6826,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z177,Z3671,Z7405,Z177⟩,⟨Z1197,(R Z4696 u120 120),Z1197,Z1197⟩,⟨Z1863,(R Z5407 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z3847,(R Z7522 u94 94),Z565⟩,⟨Z1387,Z4999,Z1387,Z1387⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z5495 u86 86) u120 120),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z2946,Z6433,Z2946,Z2946⟩⟩,⟨⟨Z957,(R Z4256 u86 86),Z7631,Z957⟩,⟨Z1490,(R Z5213 u86 86),Z1490,Z1490⟩,⟨(R u45 Z2297 45),Z5693,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z6685,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1064,Z4518,Z7745,Z1064⟩,⟨(R u16 Z1633 16),(R Z5311 u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2525 49),(R Z5790 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3470,Z6857,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7076,(R u1 Z12 1)⟩,⟨(R Z1118 u6 6),Z4568,(R Z7778 u94 94),(R Z1118 u6 6)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5337,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R Z5817 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3721,Z7432,Z343⟩,⟨Z1232,(R Z4933 u120 120),Z1232,Z1232⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5445 u86 86),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2796,Z6160,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3886,Z7570,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1419,Z5022,Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z5545,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z6480,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z992,(R Z4330 u86 86),(R Z7657 u94 94),Z992⟩,⟨Z1575,(R Z5254 u120 120),Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R Z5725 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3284,Z6781,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R Z7142 u94 94),(R u1 Z89 1)⟩,⟨Z1163,Z4610,(R Z7796 u94 94),Z1163⟩,⟨Z1784,(R Z5372 u127 127),Z1784,Z1784⟩,⟨Z2645,Z5840,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R Z7457 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1290 90),(R Z4952 u86 86),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2020,(R (R Z5463 u86 86) u127 127),Z2020,Z2020⟩,⟨Z2844,Z6334,Z2844,Z2844⟩⟩,⟨⟨(R Z775 u80 80),(R Z4106 u120 120),(R Z7597 u94 94),(R Z775 u80 80)⟩,⟨(R u90 Z1442 90),(R Z5041 u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2236 107),(R Z5576 u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3080,Z6568,Z3080,Z3080⟩⟩,⟨⟨Z1008,(R (R Z4366 u86 86) u127 127),Z7676,Z1008⟩,⟨Z1591,(R Z5273 u120 120),Z1591,Z1591⟩,⟨(R (R Z2485 u80 80) u110 110),Z5754,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3335,Z6810,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z161,Z3619,Z7235,Z161⟩,⟨Z1184,(R Z4658 u120 120),Z7833,Z1184⟩,⟨Z1844,(R Z5390 u102 102),Z1844,Z1844⟩,⟨(R Z2675 u120 120),(R Z5867 u127 127),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3820,Z7480,(R u43 Z519 43)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4972,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2055,(R (R Z5481 u86 86) u102 102),Z2055,Z2055⟩,⟨Z2860,Z6410,Z2860,Z2860⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4224 u102 102),Z7618,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1458,Z5199,Z1458,Z1458⟩,⟨(R u43 Z2252 43),(R Z5668 u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3105,(R Z6600 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1031,Z4412,Z7711,Z1031⟩,⟨(R Z1621 u127 127),Z5292,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),(R Z5773 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3418,Z6842,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z187,Z3677,(R Z7414 u94 94),Z187⟩,⟨Z1201,(R Z4706 u127 127),Z1201,Z1201⟩,⟨Z1875,(R Z5412 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z6008,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3858,(R Z7531 u94 94),(R u16 Z576 16)⟩,⟨Z1394,(R Z5004 u102 102),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5500 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2970 u26 26),Z6438,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z962,Z4274,Z7639,Z962⟩,⟨Z1507,(R Z5217 u86 86),Z1507,Z1507⟩,⟨(R u45 Z2303 45),(R Z5701 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3220,Z6708,Z3220,Z3220⟩⟩,⟨⟨Z1083,Z4532,Z7755,Z1083⟩,⟨(R u16 Z1639 16),(R Z5317 u86 86),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2529 49),(R (R Z5795 u102 102) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z6864,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7097,(R u65 Z25 65)⟩,⟨Z1151,(R Z4574 u120 120),(R Z7783 u94 94),Z1151⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5357,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z5822 u102 102) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3737,Z7445,(R u72 (R u70 Z382 70) 72)⟩,⟨(R (R Z1249 u86 86) u120 120),Z4938,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1960,(R Z5449 u86 86),Z1960,Z1960⟩,⟨Z2810,Z6296,Z2810,Z2810⟩⟩,⟨⟨(R u109 Z660 109),(R Z4064 u86 86),Z7574,(R u109 Z660 109)⟩,⟨Z1423,Z5026,Z1423,Z1423⟩,⟨(R u43 Z2223 43),(R Z5550 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,Z6513,Z3052,Z3052⟩⟩,⟨⟨Z996,(R (R Z4338 u86 86) u102 102),Z7662,Z996⟩,⟨Z1579,Z5259,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5732,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3309,Z6787,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,Z7162,(R u1 Z101 1)⟩,⟨Z1167,(R Z4624 u102 102),Z7803,Z1167⟩,⟨(R u43 Z1801 43),Z5376,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2649,(R Z5846 u127 127),Z2649,Z2649⟩⟩,⟨⟨Z459,Z3793,Z7462,Z459⟩,⟨(R u90 Z1337 90),(R Z4957 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2034,(R Z5467 u86 86),Z2034,Z2034⟩,⟨Z2848,Z6350,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z787 16),(R Z4120 u127 127),(R Z7601 u94 94),(R u16 Z787 16)⟩,⟨Z1446,(R Z5046 u127 127),Z1446,Z1446⟩,⟨(R u107 Z2240 107),(R Z5581 u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3089,(R Z6580 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z1018,Z4378,Z7681,Z1018⟩,⟨Z1599,Z5278,Z1599,Z1599⟩,⟨(R u49 Z2492 49),Z5758,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z6814,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z165,Z3637,(R Z7259 u94 94),Z165⟩,⟨Z1188,Z4674,Z7839,Z1188⟩,⟨Z1851,(R (R Z5396 u102 102) u127 127),Z1851,Z1851⟩,⟨(R Z2679 u120 120),Z5972,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3827,(R Z7492 u94 94),(R u107 Z545 107)⟩,⟨Z1365,(R Z4978 u127 127),Z1365,Z1365⟩,⟨Z2063,(R (R Z5485 u86 86) u102 102),Z2063,Z2063⟩,⟨Z2865,Z6418,Z2865,Z2865⟩⟩,⟨⟨Z906,Z4236,Z7622,Z906⟩,⟨Z1467,Z5203,Z1467,Z1467⟩,⟨(R u107 Z2272 107),(R Z5676 u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6616,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z1037,Z4476,(R Z7735 u94 94),Z1037⟩,⟨Z1625,(R Z5299 u120 120),Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R Z5778 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,(R Z6848 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z320,Z3684,Z7418,Z320⟩,⟨Z1208,(R Z4712 u120 120),Z1208,Z1208⟩,⟨Z1883,(R Z5420 u86 86),Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z6112,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z589,Z3862,(R Z7535 u94 94),Z589⟩,⟨Z1399,(R Z5008 u120 120),Z1399,Z1399⟩,⟨Z2174,(R (R Z5507 u86 86) u127 127),Z2174,Z2174⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6448,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z970,Z4294,Z7645,Z970⟩,⟨(R Z1515 u94 94),Z5223,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2311 45),(R Z5709 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3236,Z6740,Z3236,Z3236⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4536,Z7762,(R (R Z1093 u69 69) u86 86)⟩,⟨(R u16 Z1644 16),(R Z5321 u86 86),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2549 113),Z5799,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,Z6870,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3553,(R Z7109 u94 94),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1155,(R Z4586 u127 127),(R Z7787 u94 94),Z1155⟩,⟨Z1748,(R Z5362 u127 127),Z1748,Z1748⟩,⟨(R u113 Z2605 113),(R (R Z5827 u102 102) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3758,Z7449,(R u72 Z389 72)⟩,⟨(R Z1276 u26 26),Z4943,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z1967 u6 6),(R Z5454 u86 86),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6304,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z724,Z4084,Z7584,Z724⟩,⟨Z1433,(R Z5031 u102 102),Z1433,Z1433⟩,⟨(R u107 Z2227 107),(R Z5561 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3065,Z6538,Z3065,Z3065⟩⟩,⟨⟨Z1000,(R Z4346 u86 86),Z7666,Z1000⟩,⟨Z1583,(R Z5264 u120 120),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5742 u127 127),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3320,Z6796,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,Z7215,(R u65 Z116 65)⟩,⟨Z1176,(R Z4632 u102 102),Z7816,Z1176⟩,⟨(R u107 Z1818 107),(R Z5381 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,(R Z5853 u120 120),Z2653,Z2653⟩⟩,⟨⟨(R u78 Z486 78),Z3799,Z7469,(R u78 Z486 78)⟩,⟨(R u90 Z1347 90),(R Z4961 u86 86),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2046,(R (R Z5472 u86 86) u127 127),Z2046,Z2046⟩,⟨Z2852,(R Z6368 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z830,Z4200,Z7605,Z830⟩,⟨(R u90 Z1450 90),(R Z5051 u120 120),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2244 43),Z5658,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3097,(R Z6585 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z1022,(R Z4392 u102 102),Z7686,Z1022⟩,⟨Z1604,Z5282,Z1604,Z1604⟩,⟨(R u49 Z2505 49),(R Z5763 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z6821,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3652,Z7399,(R u72 Z173 72)⟩,⟨Z1192,Z4684,Z7845,Z1192⟩,⟨Z1857,(R Z5402 u127 127),Z1857,Z1857⟩,⟨(R u49 Z2688 49),Z5984,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3831,(R Z7503 u94 94),(R u107 Z554 107)⟩,⟨Z1383,Z4995,Z1383,Z1383⟩,⟨Z2080,(R (R Z5490 u86 86) u120 120),Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z6428,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4240 u120 120),Z7626,(R (R Z932 u66 66) u86 86)⟩,⟨Z1474,(R Z5208 u86 86),Z1474,Z1474⟩,⟨(R u107 Z2276 107),(R Z5684 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3185 126),Z6670,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1042,(R Z4500 u120 120),(R Z7739 u94 94),Z1042⟩,⟨Z1629,Z5304,Z1629,Z1629⟩,⟨(R u113 Z2521 113),(R Z5783 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R Z6852 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3707,Z7424,(R Z325 u8 8)⟩,⟨Z1216,Z4921,Z1216,Z1216⟩,⟨Z1887,(R Z5424 u86 86),Z1887,Z1887⟩,⟨Z2747,Z6124,Z2747,Z2747⟩⟩,⟨⟨(R Z612 u80 80),Z3868,Z7546,(R Z612 u80 80)⟩,⟨Z1407,(R Z5013 u102 102),Z1407,Z1407⟩,⟨Z2178,(R Z5531 u127 127),Z2178,Z2178⟩,⟨(R u90 Z2987 90),(R Z6460 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z983,Z4304,Z7649,Z983⟩,⟨(R (R Z1540 u14 14) u26 26),Z5230,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),Z5714,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3270,Z6751,Z3270,Z3270⟩⟩,⟨⟨Z1099,Z4553,(R Z7770 u94 94),Z1099⟩,⟨Z1658,(R (R Z5326 u86 86) u127 127),Z1658,Z1658⟩,⟨(R u113 Z2553 113),Z5804,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,Z6874,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38599 ok38599)
