import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s35473 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17418838718652) (lf 8388196248887332) (lf 3589)) (node (lf 26147) (lf 17488603052099) (lf 26147) (lf 26147)) (node (lf 34007775917) (lf 7473131447949376) (lf 34007775917) (lf 34007775917)) (node (lf 128735) (lf 16246167885892) (lf 128735) (lf 128735))) (node (node (lf 4758337233296296964) (lf 204069) (lf 6697973597108272) (lf 4758337233296296964)) (node (lf 15965644998792) (lf 6766964731039768) (lf 15965644998792) (lf 15965644998792)) (node (lf 5840189336398889988) (lf 16247762769928) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 12250335175688) (lf 124579) (lf 124579))) (node (node (lf 10884489737) (lf 210267) (lf 8388200543854660) (lf 10884489737)) (node (lf 16380783056014) (lf 7190827272011806) (lf 16380783056014) (lf 16380783056014)) (node (lf 53843653) (lf 15346766466084) (lf 53843653) (lf 53843653)) (node (lf 8812479994762410) (lf 7329639273875476) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9857674860046344) (lf 17480959458328) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33201942183) (lf 7894104281216044) (lf 33201942183) (lf 33201942183)) (node (lf 124627) (lf 15349722413104) (lf 124627) (lf 124627)) (node (lf 25580319066196) (lf 26348652600) (lf 25580319066196) (lf 25580319066196)))) (node (node (node (lf 83591) (lf 65089) (lf 7331290957248550) (lf 83591)) (node (lf 60119717) (lf 7259544870211600) (lf 60119717) (lf 60119717)) (node (lf 17062194719) (lf 7895482428857416) (lf 17062194719) (lf 17062194719)) (node (lf 59095757) (lf 16386969361516) (lf 59095757) (lf 59095757))) (node (node (lf 7048439728771716) (lf 201009) (lf 8601228238968880) (lf 7048439728771716)) (node (lf 6588487205) (lf 6768201681630232) (lf 6588487205) (lf 6588487205)) (node (lf 60661447) (lf 15349713500174) (lf 60661447) (lf 60661447)) (node (lf 61196997) (lf 8386818101245960) (lf 61196997) (lf 61196997))) (node (node (lf 46482065) (lf 207209) (lf 46482065) (lf 46482065)) (node (lf 46488209) (lf 7259822969346088) (lf 46488209) (lf 46488209)) (node (lf 6020685853485730830) (lf 16247770109988) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17349179197644) (lf 8175713477752852) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 79507) (lf 13217267744812) (lf 79507) (lf 79507)) (node (lf 8471737907) (lf 8951009841290284) (lf 8471737907) (lf 8471737907)) (node (lf 45591) (lf 28366630962) (lf 45591) (lf 45591)) (node (lf 130807) (lf 16383194750032) (lf 130807) (lf 130807)))) (node (node (node (lf 43324037) (lf 222127) (lf 8174891796815914) (lf 43324037)) (node (lf 7661178405) (lf 8879262948946960) (lf 7661178405) (lf 7661178405)) (node (lf 50163359) (lf 8952251355283534) (lf 50163359) (lf 50163359)) (node (lf 130783) (lf 12940772145160) (lf 130783) (lf 130783))) (node (node (lf 105099) (lf 198973) (lf 16245742149688) (lf 105099)) (node (lf 46488229) (lf 8880638412233752) (lf 46488229) (lf 46488229)) (node (lf 28104297097) (lf 15348104454164) (lf 28104297097) (lf 28104297097)) (node (lf 61197991) (lf 12116139991054) (lf 61197991) (lf 61197991))) (node (node (lf 11415071251) (lf 215971) (lf 11415071251) (lf 11415071251)) (node (lf 49112723) (lf 8879266170172456) (lf 49112723) (lf 49112723)) (node (lf 21274185) (lf 15972892725286) (lf 21274185) (lf 21274185)) (node (lf 29153897) (lf 16789606033444) (lf 29153897) (lf 29153897))) (node (node (lf 113341) (lf 17480968371258) (lf 113341) (lf 113341)) (node (lf 25684698795) (lf 8879680366084150) (lf 25684698795) (lf 25684698795)) (node (lf 114327) (lf 29981968440) (lf 114327) (lf 114327)) (node (lf 128635) (lf 11704337454116) (lf 128635) (lf 128635)))) (node (node (node (lf 52236935) (lf 206101) (lf 7331428933073962) (lf 52236935)) (node (lf 14107828777) (lf 7895474912664592) (lf 14107828777) (lf 14107828777)) (node (lf 25954187953) (lf 15347295998984) (lf 25954187953) (lf 25954187953)) (node (lf 58987) (lf 7329775102217224) (lf 58987) (lf 58987))) (node (node (lf 9505142734590982) (lf 214345) (lf 8389848737566780) (lf 9505142734590982)) (node (lf 50160271) (lf 6767240414255134) (lf 50160271) (lf 50160271)) (node (lf 5948486421909898250) (lf 29974151206) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 61182633) (lf 8175712672446478) (lf 61182633) (lf 61182633))) (node (node (lf 8139287) (lf 17339223439376) (lf 8139287) (lf 8139287)) (node (lf 32798499988) (lf 7895478133890088) (lf 32798499988) (lf 32798499988)) (node (lf 28105874065) (lf 15350794586154) (lf 28105874065) (lf 28105874065)) (node (lf 53841) (lf 12255731147824) (lf 53841) (lf 53841))) (node (node (lf 42286737) (lf 15420057501768) (lf 42286737) (lf 42286737)) (node (lf 21732014455354) (lf 8950049647657018) (lf 21732014455354) (lf 21732014455354)) (node (lf 59093705) (lf 15972898492476) (lf 59093705) (lf 59093705)) (node (lf 16809515581) (lf 13078728568868) (lf 16809515581) (lf 16809515581))))) (node (node (node (node (lf 5639) (lf 34291445487) (lf 8390120394250276) (lf 5639)) (node (lf 91811) (lf 7891764060893200) (lf 91811) (lf 91811)) (node (lf 129725) (lf 7473268886903872) (lf 129725) (lf 129725)) (node (lf 108187) (lf 16246171031632) (lf 108187) (lf 108187))) (node (node (lf 22720877191) (lf 200999) (lf 8316454725253168) (lf 22720877191)) (node (lf 10488934528992266) (lf 8948395816800280) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 30791799493) (lf 14519711049742) (lf 30791799493) (lf 30791799493)) (node (lf 28627557) (lf 13074970472456) (lf 28627557) (lf 28627557))) (node (node (lf 18702447682062) (lf 207763) (lf 18702447682062) (lf 18702447682062)) (node (lf 8737020457) (lf 8879677144858654) (lf 8737020457) (lf 8737020457)) (node (lf 58041037) (lf 15348108648484) (lf 58041037) (lf 58041037)) (node (lf 32823853) (lf 8314939138657300) (lf 32823853) (lf 32823853))) (node (node (lf 21649239689) (lf 13426109218846) (lf 21649239689) (lf 21649239689)) (node (lf 16929599868054) (lf 7190829151060012) (lf 16929599868054) (lf 16929599868054)) (node (lf 6128983214411523140) (lf 15350796159024) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66448101) (lf 13081975487548) (lf 66448101) (lf 66448101)))) (node (node (node (lf 99979) (lf 32817729) (lf 8597928361883686) (lf 99979)) (node (lf 10351220159693830) (lf 8948394743058448) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 25954186911) (lf 8881881805275208) (lf 25954186911) (lf 25954186911)) (node (lf 66435797) (lf 5991119685426184) (lf 66435797) (lf 66435797))) (node (node (lf 19682827) (lf 202035) (lf 8316454993688626) (lf 19682827)) (node (lf 14641550885) (lf 8949632767390744) (lf 14641550885) (lf 14641550885)) (node (lf 10890807817) (lf 15971275821070) (lf 10890807817) (lf 10890807817)) (node (lf 62245541) (lf 8175849306094600) (lf 62245541) (lf 62245541))) (node (node (lf 28093784713) (lf 209261) (lf 28093784713) (lf 28093784713)) (node (lf 25950509737) (lf 8948672842192936) (lf 25950509737) (lf 25950509737)) (node (lf 32132931215) (lf 15347303863334) (lf 32132931215) (lf 32132931215)) (node (lf 8882779749193900) (lf 8317000722974740) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 49102491) (lf 17340436379692) (lf 49102491) (lf 49102491)) (node (lf 8202774059) (lf 8881878047178796) (lf 8202774059) (lf 8202774059)) (node (lf 36375) (lf 15349991373874) (lf 36375) (lf 36375)) (node (lf 64874167) (lf 16798732839016) (lf 64874167) (lf 64874167)))) (node (node (node (lf 100997) (lf 206089) (lf 8315766725174314) (lf 100997)) (node (lf 6587436553) (lf 7261194137665552) (lf 6587436553) (lf 6587436553)) (node (lf 8950050334534814) (lf 8954176305952852) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30257029793) (lf 5851894024521736) (lf 30257029793) (lf 30257029793))) (node (node (lf 88721) (lf 203071) (lf 7331431348993084) (lf 88721)) (node (lf 62218925) (lf 8952244107526168) (lf 62218925) (lf 62218925)) (node (lf 29180138121) (lf 14525081352212) (lf 29180138121) (lf 29180138121)) (node (lf 64868007) (lf 6625951021549582) (lf 64868007) (lf 64868007))) (node (node (lf 18977855382532) (lf 213919) (lf 18977855382532) (lf 18977855382532)) (node (lf 49637029) (lf 7261197358891048) (lf 49637029) (lf 49637029)) (node (lf 21274129) (lf 16795915839526) (lf 21274129) (lf 21274129)) (node (lf 56937) (lf 13491339560998) (lf 56937) (lf 56937))) (node (node (lf 10069198377858070) (lf 14044996081728) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33737762475) (lf 8880504999811126) (lf 33737762475) (lf 33737762475)) (node (lf 8670640303869078) (lf 31730751544) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66976507) (lf 8174478674646052) (lf 66976507) (lf 66976507)))) (node (node (node (lf 43855495) (lf 214297) (lf 8317003675764778) (lf 43855495)) (node (lf 22726658697) (lf 8951418400057360) (lf 22726658697) (lf 22726658697)) (node (lf 25953925280) (lf 18275397640) (lf 25953925280) (lf 25953925280)) (node (lf 120549) (lf 6204150064894984) (lf 120549) (lf 120549))) (node (node (lf 41755279) (lf 211277) (lf 8601367288536124) (lf 41755279)) (node (lf 44912271) (lf 8948671500015646) (lf 44912271) (lf 44912271)) (node (lf 54367883) (lf 29976772656) (lf 54367883) (lf 54367883)) (node (lf 28628523) (lf 7331837491841038) (lf 28628523) (lf 28628523))) (node (node (lf 40185491) (lf 13421544225816) (lf 40185491) (lf 40185491)) (node (lf 8470687283) (lf 8951421621282856) (lf 8470687283) (lf 8470687283)) (node (lf 30253882057) (lf 15972893773866) (lf 30253882057) (lf 30253882057)) (node (lf 12955422593949744) (lf 13492681738288) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 25946308241) (lf 17482178690124) (lf 25946308241) (lf 25946308241)) (node (lf 25953662637) (lf 8951011720338490) (lf 25953662637) (lf 25953662637)) (node (lf 56988313) (lf 16385215355964) (lf 56988313) (lf 56988313)) (node (lf 32815677) (lf 6697971986495524) (lf 32815677) (lf 32815677))))) (node (node (node (node (lf 4650039322884967428) (lf 17557085600958) (lf 6626778876502054) (lf 4650039322884967428)) (node (lf 5263725831013024772) (lf 6555170228419600) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740697631) (lf 7895893671979072) (lf 8740697631) (lf 8740697631)) (node (lf 8811378329097370) (lf 16795926849616) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 27022135943) (lf 208167) (lf 8316592164207664) (lf 27022135943)) (node (lf 10492234942923786) (lf 7470927055968280) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8036082504795268) (lf 14522663851022) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30726757) (lf 16236078460936) (lf 30726757) (lf 30726757))) (node (node (lf 42279567) (lf 217441) (lf 42279567) (lf 42279567)) (node (lf 17064493) (lf 8951420279105566) (lf 17064493) (lf 17064493)) (node (lf 62241485) (lf 14525353983012) (lf 62241485) (lf 62241485)) (node (lf 6561611424266754092) (lf 8315214016566292) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 7610840062175368) (lf 17480961031198) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 7664849433) (lf 8879679023906860) (lf 7664849433) (lf 7664849433)) (node (lf 32941386437) (lf 15971284734000) (lf 32941386437) (lf 32941386437)) (node (lf 125669) (lf 16243071440956) (lf 125669) (lf 125669)))) (node (node (node (lf 5509637) (lf 199939) (lf 8317827772620838) (lf 5509637)) (node (lf 44387975) (lf 8948669620967440) (lf 44387975) (lf 44387975)) (node (lf 34276212407) (lf 8881057708419148) (lf 34276212407) (lf 34276212407)) (node (lf 129757) (lf 8313288260590600) (lf 129757) (lf 129757))) (node (node (lf 104075) (lf 214327) (lf 14318905096248) (lf 104075)) (node (lf 14645748269) (lf 7894513913724952) (lf 14645748269) (lf 14645748269)) (node (lf 5912387943877872648) (lf 16385203297294) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 118375) (lf 8317823746088968) (lf 118375) (lf 118375))) (node (node (lf 75283) (lf 218023) (lf 75283) (lf 75283)) (node (lf 10770410849977362) (lf 7260510164118568) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8389164252632206) (lf 29974097958) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293583) (lf 12254120535076) (lf 34288293583) (lf 34288293583))) (node (node (lf 79509) (lf 17480967322678) (lf 79509) (lf 79509)) (node (lf 16525325867) (lf 7049680686969910) (lf 16525325867) (lf 16525325867)) (node (lf 111303) (lf 15971285258290) (lf 111303) (lf 111303)) (node (lf 64875241) (lf 6203878945082404) (lf 64875241) (lf 64875241)))) (node (node (node (lf 69127) (lf 213265) (lf 16240641863722) (lf 69127)) (node (lf 14103629321) (lf 8950044010512400) (lf 14103629321) (lf 14103629321)) (node (lf 17071677) (lf 14519709476872) (lf 17071677) (lf 17071677)) (node (lf 15491736383648) (lf 6625950216243208) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 105093) (lf 222127) (lf 7331843665856572) (lf 105093)) (node (lf 8316454742348964) (lf 6555859302240286) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 7614145052117128) (lf 15352399437844) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 27562537) (lf 6626363338413070) (lf 27562537) (lf 27562537))) (node (node (lf 76435) (lf 13420736819216) (lf 76435) (lf 76435)) (node (lf 64317093) (lf 8950047231737896) (lf 64317093) (lf 64317093)) (node (lf 13040392721) (lf 14523744937002) (lf 13040392721) (lf 13040392721)) (node (lf 56881) (lf 12254925841450) (lf 56881) (lf 56881))) (node (node (lf 21650814607) (lf 15418975371328) (lf 21650814607) (lf 21650814607)) (node (lf 8809175004828826) (lf 8881879389356086) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 23374361) (lf 32807643192) (lf 23374361) (lf 23374361)) (node (lf 66975475) (lf 6626778608066596) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9802355205) (lf 213279) (lf 8390121199556650) (lf 9802355205)) (node (lf 31317118601) (lf 5921852599843864) (lf 31317118601) (lf 31317118601)) (node (lf 35395) (lf 14525078206472) (lf 35395) (lf 35395)) (node (lf 120551) (lf 7330049980126216) (lf 120551) (lf 120551))) (node (node (lf 41754247) (lf 210255) (lf 8177093504442430) (lf 41754247)) (node (lf 62740111) (lf 7893827524258846) (lf 62740111) (lf 62740111)) (node (lf 14651005509) (lf 29980442686) (lf 14651005509) (lf 14651005509)) (node (lf 65919723) (lf 11703824700436) (lf 65919723) (lf 65919723))) (node (node (lf 41758355) (lf 13425302336536) (lf 41758355) (lf 41758355)) (node (lf 5588619561984091158) (lf 6556823253969964) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 7895689420968080) (lf 16385210637354) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 65924851) (lf 16378899782704) (lf 65924851) (lf 65924851))) (node (node (lf 50676369) (lf 15421668114516) (lf 50676369) (lf 50676369)) (node (lf 66419387) (lf 8952248670928954) (lf 66419387) (lf 66419387)) (node (lf 38427) (lf 15352410447934) (lf 38427) (lf 38427)) (node (lf 34023009005) (lf 8316453114640420) (lf 34023009005) (lf 34023009005))))) (node (node (node (node (lf 83589) (lf 65149) (lf 15965226037286) (lf 83589)) (node (lf 30781297317) (lf 6415119933788176) (lf 30781297317) (lf 30781297317)) (node (lf 17062723103) (lf 8952249476235328) (lf 17062723103) (lf 17062723103)) (node (lf 24422989) (lf 16386432490600) (lf 24422989) (lf 24422989))) (node (node (lf 5921439234722948) (lf 204075) (lf 8599304093605936) (lf 5921439234722948)) (node (lf 49108619) (lf 7049401782529048) (lf 49108619) (lf 49108619)) (node (lf 20746823) (lf 14523737596942) (lf 20746823) (lf 20746823)) (node (lf 30722597) (lf 6909074462504968) (lf 30722597) (lf 30722597))) (node (node (lf 28089589385) (lf 202083) (lf 28089589385) (lf 28089589385)) (node (lf 17064465) (lf 6415398032922664) (lf 17064465) (lf 17064465)) (node (lf 14919441935) (lf 14527769911332) (lf 14919441935) (lf 14919441935)) (node (lf 34019330765) (lf 8315626333429780) (lf 34019330765) (lf 34019330765))) (node (node (lf 14864921995400) (lf 15419379335208) (lf 14864921995400) (lf 14864921995400)) (node (lf 21448141328408) (lf 8950597524426796) (lf 21448141328408) (lf 21448141328408)) (node (lf 8600134121530516) (lf 16383601597488) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66448085) (lf 14319999819844) (lf 66448085) (lf 66448085)))) (node (node (node (lf 18098693) (lf 205711) (lf 12117459623978) (lf 18098693)) (node (lf 60640903) (lf 8949356815739920) (lf 60640903) (lf 60640903)) (node (lf 50165431) (lf 8954175232211020) (lf 50165431) (lf 50165431)) (node (lf 65119) (lf 11291504691208) (lf 65119) (lf 65119))) (node (node (lf 53302923) (lf 205113) (lf 14319173532728) (lf 53302923)) (node (lf 45438629) (lf 7895063669542936) (lf 45438629) (lf 45438629)) (node (lf 28104298121) (lf 15346762271764) (lf 28104298121) (lf 28104298121)) (node (lf 27037223) (lf 8389841758244872) (lf 27037223) (lf 27037223))) (node (node (lf 47000211) (lf 205173) (lf 47000211) (lf 47000211)) (node (lf 5516420955310408722) (lf 6768203829113896) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 10892384841) (lf 15350793537574) (lf 10892384841) (lf 10892384841)) (node (lf 66969319) (lf 14315704852516) (lf 66969319) (lf 66969319))) (node (node (lf 96929) (lf 15419384053818) (lf 96929) (lf 96929)) (node (lf 25685227179) (lf 8949636793922614) (lf 25685227179) (lf 25685227179)) (node (lf 126675) (lf 28369254456) (lf 126675) (lf 126675)) (node (lf 64612568) (lf 8174203796737060) (lf 64612568) (lf 64612568)))) (node (node (node (lf 18632199) (lf 198933) (lf 8175716430542890) (lf 18632199)) (node (lf 7661177353) (lf 7895062595801104) (lf 7661177353) (lf 7661177353)) (node (lf 17070649) (lf 15346490689544) (lf 17070649) (lf 17070649)) (node (lf 54885) (lf 8385168833792008) (lf 54885) (lf 54885))) (node (node (lf 4165213707) (lf 204101) (lf 8177093236006972) (lf 4165213707)) (node (lf 62743211) (lf 7259546749259806) (lf 62743211) (lf 62743211)) (node (lf 8177645701662856) (lf 16247765915668) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31333388969) (lf 14312731078670) (lf 31333388969) (lf 31333388969))) (node (node (lf 55915157) (lf 14590444349456) (lf 55915157) (lf 55915157)) (node (lf 64322197) (lf 8950596987555880) (lf 64322197) (lf 64322197)) (node (lf 21271057) (lf 15349720840234) (lf 21271057) (lf 21271057)) (node (lf 28627505) (lf 14316510158890) (lf 28627505) (lf 28627505))) (node (node (lf 7824008820896910) (lf 17343110481472) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 16793237037) (lf 7261199774810170) (lf 16793237037) (lf 16793237037)) (node (lf 59093717) (lf 15350799304764) (lf 59093717) (lf 59093717)) (node (lf 65918651) (lf 8174890991509540) (lf 65918651) (lf 65918651)))) (node (node (node (lf 9808654857) (lf 220447) (lf 13080339181616) (lf 9808654857)) (node (lf 31319216777) (lf 8877339877325848) (lf 31319216777) (lf 31319216777)) (node (lf 104131) (lf 14527762571272) (lf 104131) (lf 104131)) (node (lf 124651) (lf 7330462296989704) (lf 124651) (lf 124651))) (node (node (lf 74257) (lf 211285) (lf 8389849006002238) (lf 74257)) (node (lf 62750351) (lf 7049677465744414) (lf 62750351) (lf 62750351)) (node (lf 11688645606021706) (lf 31730778220) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62772939) (lf 14315164835860) (lf 62772939) (lf 62772939))) (node (node (lf 48049799) (lf 14594741413912) (lf 48049799) (lf 48049799)) (node (lf 33201942195) (lf 8878991829134380) (lf 33201942195) (lf 33201942195)) (node (lf 15421267873936) (lf 15348380230704) (lf 15421267873936) (lf 15421267873936)) (node (lf 125557) (lf 15966851354674) (lf 125557) (lf 125557))) (node (node (lf 7894515137982608) (lf 17347424090208) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 50690733) (lf 7472856570040384) (lf 50690733) (lf 50690733)) (node (lf 113355) (lf 16385215880254) (lf 113355) (lf 113355)) (node (lf 17419646130364) (lf 8316590553594916) (lf 17419646130364) (lf 17419646130364)))))) (node (node (node (node (node (lf 5637) (lf 130687) (lf 8599302482993188) (lf 5637)) (node (lf 84643) (lf 17488621141116) (lf 84643) (lf 84643)) (node (lf 66421437) (lf 7895343916161088) (lf 66421437) (lf 66421437)) (node (lf 114331) (lf 16247778498628) (lf 114331) (lf 114331))) (node (node (lf 4758337233298133510) (lf 207141) (lf 6909079831214128) (lf 4758337233298133510)) (node (lf 15966585310344) (lf 7470652178059288) (lf 15966585310344) (lf 15966585310344)) (node (lf 5840189336935760900) (lf 16385201724424) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 100003) (lf 6626912288924680) (lf 100003) (lf 100003))) (node (node (lf 18698144586760) (lf 212315) (lf 8600957656027216) (lf 18698144586760)) (node (lf 16380783053966) (lf 7261196016713758) (lf 16380783053966) (lf 16380783053966)) (node (lf 62233291) (lf 14522669618212) (lf 62233291) (lf 62233291)) (node (lf 121453) (lf 8314801699702804) (lf 121453) (lf 121453))) (node (node (lf 9857679021583380) (lf 13422887981086) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 13081309170838) (lf 8879266707043372) (lf 13081309170838) (lf 13081309170838)) (node (lf 108179) (lf 14525357128752) (lf 108179) (lf 108179)) (node (lf 66448115) (lf 27959271480) (lf 66448115) (lf 66448115)))) (node (node (node (lf 99975) (lf 33342017) (lf 8175715893671974) (lf 99975)) (node (lf 8033879178167428) (lf 7470651104317456) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11197297584796726) (lf 8880644854684744) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 66437853) (lf 16799283079276) (lf 66437853) (lf 66437853))) (node (node (lf 71179) (lf 203057) (lf 6909080099649586) (lf 71179)) (node (lf 8200149547) (lf 7049676660438040) (lf 8200149547) (lf 8200149547)) (node (lf 54365831) (lf 15349981936654) (lf 54365831) (lf 54365831)) (node (lf 61196965) (lf 8597924335351816) (lf 61196965) (lf 61196965))) (node (node (lf 54870673) (lf 209257) (lf 54870673) (lf 54870673)) (node (lf 50684585) (lf 7470929203451944) (lf 50684585) (lf 50684585)) (node (lf 32132931275) (lf 16383598451748) (lf 32132931275) (lf 32132931275)) (node (lf 17349179197612) (lf 8316450967156756) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 79499) (lf 13426112888876) (lf 79499) (lf 79499)) (node (lf 8471737899) (lf 7895890987624492) (lf 8471737899) (lf 8471737899)) (node (lf 42567) (lf 29977243698) (lf 42567) (lf 42567)) (node (lf 126695) (lf 16795511613520) (lf 126695) (lf 126695)))) (node (node (node (lf 51712645) (lf 198921) (lf 8315629286219818) (lf 51712645)) (node (lf 5513169417) (lf 8949631693648912) (lf 5513169417) (lf 5513169417)) (node (lf 66944695) (lf 8954175500646478) (lf 66944695) (lf 66944695)) (node (lf 114335) (lf 14315161690120) (lf 114335) (lf 114335))) (node (node (lf 53828235) (lf 203069) (lf 16383181627448) (lf 53828235)) (node (lf 31856089765) (lf 8881050729097240) (lf 31856089765) (lf 31856089765)) (node (lf 31329718981) (lf 14523739169812) (lf 31329718981) (lf 31329718981)) (node (lf 64872167) (lf 12940773718030) (lf 64872167) (lf 64872167))) (node (node (lf 11415071237) (lf 199555) (lf 11415071237) (lf 11415071237)) (node (lf 63796915) (lf 8949634914874408) (lf 63796915) (lf 63796915)) (node (lf 10892382737) (lf 16246160021542) (lf 10892382737) (lf 10892382737)) (node (lf 56941) (lf 11704633152550) (lf 56941) (lf 56941))) (node (node (lf 15143559836820) (lf 13769707917376) (lf 15143559836820) (lf 15143559836820)) (node (lf 25684694683) (lf 8950049110786102) (lf 25684694683) (lf 25684694683)) (node (lf 126663) (lf 28374507576) (lf 126663) (lf 126663)) (node (lf 33356411) (lf 6626366291203108) (lf 33356411) (lf 33356411)))) (node (node (node (lf 39657095) (lf 208149) (lf 8175853869497386) (lf 39657095)) (node (lf 14105727497) (lf 8880637338491920) (lf 14105727497) (lf 14105727497)) (node (lf 25954181793) (lf 14523467587592) (lf 25954181793) (lf 25954181793)) (node (lf 54851) (lf 8174200038640648) (lf 54851) (lf 54851))) (node (node (lf 21378702987) (lf 216393) (lf 8600954971672636) (lf 21378702987)) (node (lf 62750385) (lf 7259821627168798) (lf 62750385) (lf 62750385)) (node (lf 54368971) (lf 28364587050) (lf 54368971) (lf 54368971)) (node (lf 16042568028328) (lf 8316450161850382) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14430743) (lf 17343518406672) (lf 14430743) (lf 14430743)) (node (lf 32795871380) (lf 8880640559717416) (lf 32795871380) (lf 32795871380)) (node (lf 30253883081) (lf 14527771484202) (lf 30253883081) (lf 30253883081)) (node (lf 53809) (lf 23664291888) (lf 53809) (lf 53809))) (node (node (lf 50676383) (lf 17344202864712) (lf 50676383) (lf 50676383)) (node (lf 21732013667372) (lf 8950599403475002) (lf 21732013667372) (lf 21732013667372)) (node (lf 115417) (lf 16246165788732) (lf 115417) (lf 115417)) (node (lf 32828013) (lf 14315683868708) (lf 32828013) (lf 32828013))))) (node (node (node (node (lf 9735) (lf 34291441343) (lf 8601226628356132) (lf 9735)) (node (lf 84517) (lf 8876926486720528) (lf 84517) (lf 84517)) (node (lf 66419373) (lf 7895481355115584) (lf 66419373) (lf 66419373)) (node (lf 128715) (lf 16247781644368) (lf 128715) (lf 128715))) (node (node (lf 27015844487) (lf 202023) (lf 8386823469955120) (lf 27015844487)) (node (lf 10492234943190562) (lf 6556133374842904) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 30791801541) (lf 29972569102) (lf 30791801541) (lf 30791801541)) (node (lf 30724709) (lf 13487288905736) (lf 30724709) (lf 30724709))) (node (node (lf 9575653213215752) (lf 211297) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 6588486161) (lf 8950045889560606) (lf 6588486161) (lf 6588486161)) (node (lf 62235341) (lf 29973573668) (lf 62235341) (lf 62235341)) (node (lf 28613165) (lf 6204151675507732) (lf 28613165) (lf 28613165))) (node (node (lf 21649238665) (lf 15419376713758) (lf 21649238665) (lf 21649238665)) (node (lf 16930540702870) (lf 7261197895761964) (lf 16930540702870) (lf 16930540702870)) (node (lf 6128138514200037396) (lf 14317295280176) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66448085) (lf 13494292351036) (lf 66448085) (lf 66448085)))) (node (node (node (lf 99987) (lf 49729) (lf 8316590822030374) (lf 99987)) (node (lf 5299825683971458054) (lf 6767238535206928) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34276212411) (lf 8954174695340104) (lf 34276212411) (lf 34276212411)) (node (lf 113365) (lf 9776433994760) (lf 113365) (lf 113365))) (node (node (lf 73355) (lf 205107) (lf 8316592432643122) (lf 73355)) (node (lf 14645746219) (lf 7050088977301528) (lf 14645746219) (lf 14645746219)) (node (lf 14112033289) (lf 15972886433806) (lf 14112033289) (lf 14112033289)) (node (lf 64342725) (lf 7331836686534664) (lf 64342725) (lf 64342725))) (node (node (lf 28097979017) (lf 205711) (lf 28097979017) (lf 28097979017)) (node (lf 25950509713) (lf 6556822717099048) (lf 25950509713) (lf 25950509713)) (node (lf 32132404935) (lf 14523475451942) (lf 32132404935) (lf 32132404935)) (node (lf 17349177612460) (lf 11429486808100) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 49100435) (lf 17343525746732) (lf 49100435) (lf 49100435)) (node (lf 8202769947) (lf 8952246791880748) (lf 8202769947) (lf 8202769947)) (node (lf 6165082517612825622) (lf 14526162962482) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66973415) (lf 16386952846444) (lf 66973415) (lf 66973415)))) (node (node (node (lf 43330181) (lf 208137) (lf 12942094397482) (lf 43330181)) (node (lf 14105727527) (lf 7472300371771408) (lf 14105727527) (lf 14105727527)) (node (lf 98881) (lf 8954177916565600) (lf 98881) (lf 98881)) (node (lf 30255981217) (lf 5992631513925640) (lf 30255981217) (lf 30255981217))) (node (node (lf 105105) (lf 209815) (lf 8175856285416508) (lf 105105)) (node (lf 49633957) (lf 8954168252889112) (lf 49633957) (lf 49633957)) (node (lf 31327621769) (lf 15349983509524) (lf 31327621769) (lf 31327621769)) (node (lf 60657319) (lf 7329638468569102) (lf 60657319) (lf 60657319))) (node (node (lf 18977856170500) (lf 211867) (lf 18977856170500) (lf 18977856170500)) (node (lf 49637013) (lf 7472303592996904) (lf 49637013) (lf 49637013)) (node (lf 21273161) (lf 16797526452262) (lf 21273161) (lf 21273161)) (node (lf 29151825) (lf 14315973287974) (lf 29151825) (lf 29151825))) (node (node (lf 10069198377858062) (lf 14182435036224) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 6697975103968410) (lf 7895480012938294) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 111193) (lf 31733897272) (lf 111193) (lf 111193)) (node (lf 66451187) (lf 8315216164049956) (lf 66451187) (lf 66451187)))) (node (node (node (lf 52252295) (lf 217369) (lf 8317828309491754) (lf 52252295)) (node (lf 31317118629) (lf 8881874289082384) (lf 31317118629) (lf 31317118629)) (node (lf 13288409751712) (lf 28355620872) (lf 13288409751712) (lf 13288409751712)) (node (lf 124645) (lf 11700579357704) (lf 124645) (lf 124645))) (node (node (lf 54338191) (lf 212301) (lf 7331843934292030) (lf 54338191)) (node (lf 62740135) (lf 6556821374921758) (lf 62740135) (lf 62740135)) (node (lf 8247326714725514) (lf 58540088) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 8177087061991438) (lf 29152811) (lf 29152811))) (node (node (lf 41759383) (lf 11841667356696) (lf 41759383) (lf 41759383)) (node (lf 7664854567) (lf 8881877510307880) (lf 7664854567) (lf 7664854567)) (node (lf 30253882001) (lf 16246161070122) (lf 30253882001) (lf 30253882001)) (node (lf 30729779) (lf 14317315465264) (lf 30729779) (lf 30729779))) (node (node (lf 42283665) (lf 17344999782478) (lf 42283665) (lf 42283665)) (node (lf 50690747) (lf 8881055292500026) (lf 50690747) (lf 50690747)) (node (lf 111257) (lf 16795921606716) (lf 111257) (lf 111257)) (node (lf 16807942717) (lf 6909078220601380) (lf 16807942717) (lf 16807942717))))) (node (node (node (node (lf 69253) (lf 17557083503806) (lf 8174891259944998) (lf 69253)) (node (lf 10280713976038404) (lf 6766276462525456) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17062723131) (lf 8881056097806400) (lf 17062723131) (lf 17062723131)) (node (lf 25475669) (lf 16248990390376) (lf 25475669) (lf 25475669))) (node (node (lf 20573393541) (lf 197931) (lf 7331842055243824) (lf 20573393541)) (node (lf 49109675) (lf 7893139524179992) (lf 49109675) (lf 49109675)) (node (lf 8036632260609156) (lf 15347297571854) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625477) (lf 16373517938696) (lf 28625477) (lf 28625477))) (node (node (lf 46473871) (lf 220075) (lf 46473871) (lf 46473871)) (node (lf 12868113) (lf 8881876168130590) (lf 12868113) (lf 12868113)) (node (lf 8318658068976836) (lf 15349987703844) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34019333837) (lf 8385582761268244) (lf 34019333837) (lf 34019333837))) (node (node (lf 14864921996436) (lf 13425306530856) (lf 14864921996436) (lf 14864921996436)) (node (lf 8739115545) (lf 8950047768608812) (lf 8739115545) (lf 8739115545)) (node (lf 32939281045) (lf 15972895346736) (lf 32939281045) (lf 32939281045)) (node (lf 125653) (lf 16380510395452) (lf 125653) (lf 125653)))) (node (node (node (lf 9703941) (lf 201607) (lf 8599302751428646) (lf 9703941)) (node (lf 60641959) (lf 6556819495873552) (lf 60641959) (lf 60641959)) (node (lf 50691743) (lf 8951426453121100) (lf 50691743) (lf 50691743)) (node (lf 114271) (lf 10188750858248) (lf 114271) (lf 114271))) (node (node (lf 40705675) (lf 198969) (lf 15968178829368) (lf 40705675)) (node (lf 14645746213) (lf 8879676339552280) (lf 14645746213) (lf 14645746213)) (node (lf 5912387943877871624) (lf 16795909548046) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29151847) (lf 8388192490790920) (lf 29151847) (lf 29151847))) (node (node (lf 13380115) (lf 199029) (lf 13380115) (lf 13380115)) (node (lf 10774259678340642) (lf 7893828866436136) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8389164252630158) (lf 14525086070822) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969323) (lf 22053679140) (lf 66969323) (lf 66969323))) (node (node (lf 96923) (lf 13219146793018) (lf 96923) (lf 96923)) (node (lf 5660817894048293914) (lf 7260786921075766) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126681) (lf 15972895871026) (lf 126681) (lf 126681)) (node (lf 64344793) (lf 11429459545124) (lf 64344793) (lf 64344793)))) (node (node (node (lf 3936775) (lf 215313) (lf 6697972791801898) (lf 3936775)) (node (lf 7663276581) (lf 7191375148781584) (lf 7663276581) (lf 7663276581)) (node (lf 8740696625) (lf 15344343197704) (lf 8740696625) (lf 8740696625)) (node (lf 15491736379552) (lf 7329637663262728) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 105133) (lf 198981) (lf 8176268602279996) (lf 105133)) (node (lf 46487207) (lf 6766965536346142) (lf 46487207) (lf 46487207)) (node (lf 8177095005538440) (lf 15971277393940) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12673603213496360) (lf 8315213211259918) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 40184453) (lf 13425300239376) (lf 40184453) (lf 40184453)) (node (lf 64317077) (lf 7472853348814888) (lf 64317077) (lf 64317077)) (node (lf 21273105) (lf 28364533802) (lf 21273105) (lf 21273105)) (node (lf 29139505) (lf 22858985514) (lf 29139505) (lf 29139505))) (node (node (lf 25677872795) (lf 15419385626688) (lf 25677872795) (lf 25677872795)) (node (lf 8809037429298330) (lf 8952248134058038) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25473609) (lf 14525360274492) (lf 25473609) (lf 25473609)) (node (lf 66975467) (lf 6697147352768548) (lf 66975467) (lf 66975467)))) (node (node (node (lf 5509489161) (lf 215327) (lf 8601227433662506) (lf 5509489161)) (node (lf 23800924809) (lf 6555171302161432) (lf 23800924809) (lf 23800924809)) (node (lf 38467) (lf 15349711927304) (lf 38467) (lf 38467)) (node (lf 124647) (lf 8315212405953544) (lf 124647) (lf 124647))) (node (node (lf 54337159) (lf 215375) (lf 8317830993846334) (lf 54337159)) (node (lf 50155151) (lf 8878989950086174) (lf 50155151) (lf 50155151)) (node (lf 14654151237) (lf 28371402820) (lf 14654151237) (lf 14654151237)) (node (lf 62248651) (lf 12116141563924) (lf 62248651) (lf 62248651))) (node (node (lf 48049811) (lf 13426107645976) (lf 48049811) (lf 48049811)) (node (lf 5588619561848556566) (lf 6767929488075820) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 14390073069712) (lf 16795916888106) (lf 14390073069712) (lf 14390073069712)) (node (lf 64874163) (lf 16791216646192) (lf 64874163) (lf 64874163))) (node (node (lf 59064977) (lf 17345813477460) (lf 59064977) (lf 59064977)) (node (lf 49641133) (lf 8954172816291898) (lf 49641133) (lf 49641133)) (node (lf 6237280849675981850) (lf 15972899016766) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34021432029) (lf 8386821859342372) (lf 34021432029) (lf 34021432029))))) (node (node (node (node (lf 99973) (lf 33356385) (lf 16240104992806) (lf 99973)) (node (lf 44386949) (lf 6555857423192080) (lf 44386949) (lf 44386949)) (node (lf 8471211551) (lf 8954173621598272) (lf 8471211551) (lf 8471211551)) (node (lf 32815701) (lf 16798746208360) (lf 32815701) (lf 32815701))) (node (node (lf 7047339141565572) (lf 207147) (lf 8319478382252080) (lf 7047339141565572)) (node (lf 61699755) (lf 7190139271932952) (lf 61699755) (lf 61699755)) (node (lf 54366919) (lf 28357193742) (lf 54366919) (lf 54366919)) (node (lf 26511909) (lf 7331286930716680) (lf 26511909) (lf 26511909))) (node (node (lf 42279561) (lf 199017) (lf 42279561) (lf 42279561)) (node (lf 10700453749739536) (lf 6556135522326568) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 14918915599) (lf 15352403632164) (lf 14918915599) (lf 14918915599)) (node (lf 34019330733) (lf 14313536385044) (lf 34019330733) (lf 34019330733))) (node (node (lf 79387) (lf 17343524698152) (lf 79387) (lf 79387)) (node (lf 10981929802813464) (lf 8880503657633836) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 8599858840176788) (lf 16385212210224) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 126583) (lf 16244145182788) (lf 126583) (lf 126583)))) (node (node (node (lf 18106885) (lf 206083) (lf 6626779413372970) (lf 18106885)) (node (lf 8104935117636742) (lf 6768200607888400) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34275686071) (lf 8881057976854606) (lf 34275686071) (lf 34275686071)) (node (lf 48671) (lf 11703821554696) (lf 48671) (lf 48671))) (node (node (lf 74379) (lf 207161) (lf 14319978842168) (lf 74379)) (node (lf 31855040165) (lf 8950594840072216) (lf 31855040165) (lf 31855040165)) (node (lf 31325523593) (lf 14522665423892) (lf 31325523593) (lf 31325523593)) (node (lf 62771943) (lf 8390116636153864) (lf 62771943) (lf 62771943))) (node (node (lf 47003283) (lf 207221) (lf 47003283) (lf 47003283)) (node (lf 49114803) (lf 7190416297325608) (lf 49114803) (lf 49114803)) (node (lf 13040393805) (lf 14527770435622) (lf 13040393805) (lf 13040393805)) (node (lf 62770895) (lf 15964972306468) (lf 62770895) (lf 62770895))) (node (node (lf 113313) (lf 17342315427898) (lf 113313) (lf 113313)) (node (lf 25416263339) (lf 7050093003833398) (lf 25416263339) (lf 25416263339)) (node (lf 108183) (lf 29979867192) (lf 108183) (lf 108183)) (node (lf 33081643224) (lf 8314941286140964) (lf 33081643224) (lf 33081643224)))) (node (node (node (lf 37556871) (lf 199957) (lf 8316453919946794) (lf 37556871)) (node (lf 14107824677) (lf 8950593766330384) (lf 14107824677) (lf 14107824677)) (node (lf 17070641) (lf 14522125405192) (lf 17070641) (lf 17070641)) (node (lf 58981) (lf 6203875186985992) (lf 58981) (lf 58981))) (node (node (lf 4165213703) (lf 206149) (lf 8317830725410876) (lf 4165213703)) (node (lf 50160295) (lf 7892865451577374) (lf 50160295) (lf 50160295)) (node (lf 104011) (lf 16795911120916) (lf 104011) (lf 104011)) (node (lf 61197001) (lf 6697969033705486) (lf 61197001) (lf 61197001))) (node (node (lf 76421) (lf 14594739316752) (lf 76421) (lf 76421)) (node (lf 64309909) (lf 7895340694935592) (lf 64309909) (lf 64309909)) (node (lf 25469457) (lf 14525355555882) (lf 25469457) (lf 25469457)) (node (lf 55889) (lf 15965777612842) (lf 55889) (lf 55889))) (node (node (lf 7824008820894862) (lf 17343530989632) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 16794286637) (lf 7472306008916026) (lf 16794286637) (lf 16794286637)) (node (lf 56994505) (lf 14527776202812) (lf 56994505) (lf 56994505)) (node (lf 8954181570909370) (lf 8315628480913444) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 4757210232804084740) (lf 198949) (lf 14317294481456) (lf 4757210232804084740)) (node (lf 12117354301576) (lf 8947708622027800) (lf 12117354301576) (lf 12117354301576)) (node (lf 100933) (lf 15352396292104) (lf 100933) (lf 100933)) (node (lf 120515) (lf 8174887233413128) (lf 120515) (lf 120515))) (node (node (lf 6581132809) (lf 212309) (lf 8390123883911230) (lf 6581132809)) (node (lf 13080367549582) (lf 7894102402167838) (lf 13080367549582) (lf 13080367549582)) (node (lf 11688645606021700) (lf 31733923948) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772907) (lf 15964432289812) (lf 62772907) (lf 62772907))) (node (node (lf 6414433838244998) (lf 15419375140888) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24608853655) (lf 8949360573836332) (lf 24608853655) (lf 24608853655)) (node (lf 43603) (lf 28366106672) (lf 43603) (lf 43603)) (node (lf 25580319073380) (lf 16241729263666) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 18979) (lf 17484854656096) (lf 18979) (lf 18979)) (node (lf 99005) (lf 7895069038252096) (lf 99005) (lf 99005)) (node (lf 128733) (lf 16797532743742) (lf 128733) (lf 128733)) (node (lf 17419646122172) (lf 7331840444631076) (lf 17419646122172) (lf 17419646122172)))))) (node (node (node (node (node (lf 9733) (lf 33349183) (lf 8319476771639332) (lf 9733)) (node (lf 85667) (lf 6765864145661968) (lf 85667) (lf 85667)) (node (lf 96941) (lf 8880506341988416) (lf 96941) (lf 96941)) (node (lf 108235) (lf 16795923703876) (lf 108235) (lf 108235))) (node (node (lf 4758337233298133508) (lf 208165) (lf 7331292299425840) (lf 4758337233298133508)) (node (lf 15966585309320) (lf 7892864646271000) (lf 15966585309320) (lf 15966585309320)) (node (lf 28642218693) (lf 16795907975176) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 7330599735944200) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 18702439554056) (lf 217435) (lf 8390126299830352) (lf 18702439554056)) (node (lf 16380781481102) (lf 7472302250819614) (lf 16380781481102) (lf 16380781481102)) (node (lf 31864494789) (lf 15347303339044) (lf 31864494789) (lf 31864494789)) (node (lf 28628557) (lf 8385170444404756) (lf 28628557) (lf 28628557))) (node (node (lf 5047131659050690568) (lf 13425303909406) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16930540709030) (lf 8949635451745324) (lf 16930540709030) (lf 16930540709030)) (node (lf 109141) (lf 15349990849584) (lf 109141) (lf 109141)) (node (lf 125683) (lf 31180509240) (lf 125683) (lf 125683)))) (node (node (node (lf 75403) (lf 64097) (lf 8316453383075878) (lf 75403)) (node (lf 10347921624810502) (lf 7892863572529168) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 25954186935) (lf 8951013599386696) (lf 25954186935) (lf 25954186935)) (node (lf 115421) (lf 16799286225004) (lf 115421) (lf 115421))) (node (node (lf 11279883) (lf 197939) (lf 7331292567861298) (lf 11279883)) (node (lf 14642600491) (lf 7894101596861464) (lf 14642600491) (lf 14642600491)) (node (lf 102985) (lf 15350787246094) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 6909211901459464) (lf 64346853) (lf 64346853))) (node (node (lf 54878865) (lf 199021) (lf 54878865) (lf 54878865)) (node (lf 46486161) (lf 7893141671663656) (lf 46486161) (lf 46486161)) (node (lf 32132931271) (lf 16385209064484) (lf 32132931271) (lf 32132931271)) (node (lf 16317982808236) (lf 8386819711858708) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 95899) (lf 15416291016748) (lf 95899) (lf 95899)) (node (lf 8471737883) (lf 8881053413451820) (lf 8471737883) (lf 8471737883)) (node (lf 42519) (lf 14525089216562) (lf 42519) (lf 42519)) (node (lf 126647) (lf 16248977021032) (lf 126647) (lf 126647)))) (node (node (node (lf 76421) (lf 200969) (lf 8597104265027626) (lf 76421)) (node (lf 14103629349) (lf 7050087903559696) (lf 14103629349) (lf 14103629349)) (node (lf 34275683999) (lf 8881883415887956) (lf 34275683999) (lf 34275683999)) (node (lf 115297) (lf 15964429144072) (lf 115297) (lf 115297))) (node (node (lf 74373) (lf 205117) (lf 16386939738168) (lf 74373)) (node (lf 49636013) (lf 8951419473799192) (lf 49636013) (lf 49636013)) (node (lf 31325522569) (lf 28358766612) (lf 31325522569) (lf 31325522569)) (node (lf 62770887) (lf 14315163262990) (lf 62770887) (lf 62770887))) (node (node (lf 18969802318852) (lf 201607) (lf 18969802318852) (lf 18969802318852)) (node (lf 32664022707) (lf 7050091124785192) (lf 32664022707) (lf 32664022707)) (node (lf 25469519) (lf 16247770634278) (lf 25469519) (lf 25469519)) (node (lf 29153873) (lf 12116950016038) (lf 29153873) (lf 29153873))) (node (node (lf 81439) (lf 13770118172736) (lf 81439) (lf 81439)) (node (lf 33738815147) (lf 7895067696074806) (lf 33738815147) (lf 33738815147)) (node (lf 102039) (lf 31193878584) (lf 102039) (lf 102039)) (node (lf 32831035) (lf 6696735035905060) (lf 32831035) (lf 32831035)))) (node (node (node (lf 43851399) (lf 211225) (lf 8316591358901290) (lf 43851399)) (node (lf 14107824649) (lf 7895887229528080) (lf 14107824649) (lf 14107824649)) (node (lf 13288409751712) (lf 15348101308424) (lf 13288409751712) (lf 13288409751712)) (node (lf 6381115388755739682) (lf 8314937528044552) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 21378702983) (lf 221513) (lf 8390123615475772) (lf 21378702983)) (node (lf 62743183) (lf 7893140329486366) (lf 62743183) (lf 62743183)) (node (lf 61709003) (lf 29975199786) (lf 61709003) (lf 61709003)) (node (lf 120427) (lf 8386818906552334) (lf 120427) (lf 120427))) (node (node (lf 8138259) (lf 17476662393872) (lf 8138259) (lf 8138259)) (node (lf 32798492820) (lf 8951009304419368) (lf 32798492820) (lf 32798492820)) (node (lf 28105872017) (lf 15352405205034) (lf 28105872017) (lf 28105872017)) (node (lf 27566641) (lf 12942925920304) (lf 27566641) (lf 27566641))) (node (node (lf 59064991) (lf 17481641819208) (lf 59064991) (lf 59064991)) (node (lf 21732014455340) (lf 7895480549809210) (lf 21732014455340) (lf 21732014455340)) (node (lf 59093657) (lf 16247776401468) (lf 59093657) (lf 59093657)) (node (lf 32827965) (lf 15964957601828) (lf 32827965) (lf 32827965))))) (node (node (node (node (lf 9739) (lf 34290392767) (lf 6626366559638566) (lf 9739)) (node (lf 10276865685341188) (lf 8947295231422480) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 97855) (lf 8880643780942912) (lf 97855) (lf 97855)) (node (lf 104091) (lf 16383609986128) (lf 104091) (lf 104091))) (node (node (lf 22722974343) (lf 204071) (lf 8597929704060976) (lf 22722974343)) (node (lf 10492233063875594) (lf 6767239608948760) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8036632798268098) (lf 15346492262414) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576901) (lf 14311925772296) (lf 27576901) (lf 27576901))) (node (node (lf 18702447682056) (lf 213345) (lf 18702447682056) (lf 18702447682056)) (node (lf 12868137) (lf 7895476791712798) (lf 12868137) (lf 12868137)) (node (lf 58038981) (lf 14525085546532) (lf 58038981) (lf 58038981)) (node (lf 14656248365) (lf 6626364143719444) (lf 14656248365) (lf 14656248365))) (node (node (lf 29167530633) (lf 17339227109406) (lf 29167530633) (lf 29167530633)) (node (lf 8739122729) (lf 7472304129867820) (lf 8739122729) (lf 8739122729)) (node (lf 6128983214411523092) (lf 14527773057072) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 129781) (lf 14318926078012) (lf 129781) (lf 129781)))) (node (node (node (lf 6836920372497540) (lf 197891) (lf 7331840713066534) (lf 6836920372497540)) (node (lf 10351222038742022) (lf 7893138450438160) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50691767) (lf 7895482965728332) (lf 50691767) (lf 50691767)) (node (lf 66435789) (lf 6624438387743752) (lf 66435789) (lf 66435789))) (node (node (lf 79499) (lf 207155) (lf 13081949796408) (lf 79499)) (node (lf 8200149541) (lf 7261195211407384) (lf 8200149541) (lf 8200149541)) (node (lf 14114132489) (lf 16246153730062) (lf 14114132489) (lf 14114132489)) (node (lf 64342693) (lf 8316999112361992) (lf 64342693) (lf 64342693))) (node (node (lf 28097987217) (lf 215409) (lf 28097987217) (lf 28097987217)) (node (lf 13217941246096) (lf 6767928951204904) (lf 13217941246096) (lf 13217941246096)) (node (lf 8389164252632262) (lf 15348109172774) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 122479) (lf 11704364717092) (lf 122479) (lf 122479))) (node (node (lf 49100427) (lf 17343528368182) (lf 49100427) (lf 49100427)) (node (lf 16524801579) (lf 8954170937243692) (lf 16524801579) (lf 16524801579)) (node (lf 111315) (lf 15350796683314) (lf 111315) (lf 111315)) (node (lf 66973367) (lf 16799269709932) (lf 66973367) (lf 66973367)))) (node (node (node (lf 51718789) (lf 206095) (lf 13079533875242) (lf 51718789)) (node (lf 7661178377) (lf 7894512839983120) (lf 7661178377) (lf 7661178377)) (node (lf 8740698681) (lf 29975160362) (lf 8740698681) (lf 8740698681)) (node (lf 15491736383696) (lf 6203737748031496) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 53828241) (lf 211265) (lf 8316593774820412) (lf 53828241)) (node (lf 62216869) (lf 6063278089326622) (lf 62216869) (lf 62216869)) (node (lf 31329718921) (lf 15350788818964) (lf 31329718921) (lf 31329718921)) (node (lf 8671741968485542) (lf 8314800894396430) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40184467) (lf 219519) (lf 40184467) (lf 40184467)) (node (lf 64322227) (lf 7894516061208616) (lf 64322227) (lf 64322227)) (node (lf 10891858449) (lf 14523476500522) (lf 10891858449) (lf 10891858449)) (node (lf 29151793) (lf 15965240741926) (lf 29151793) (lf 29151793))) (node (node (lf 10069198377856014) (lf 14594341644352) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8809175004832938) (lf 8880642438765622) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 25473621) (lf 32002333752) (lf 25473621) (lf 25473621)) (node (lf 66451179) (lf 8385584908751908) (lf 66451179) (lf 66451179)))) (node (node (node (lf 6977933276680327) (lf 220441) (lf 8319477576945706) (lf 6977933276680327)) (node (lf 23800925833) (lf 8952243033784336) (lf 23800925833) (lf 23800925833)) (node (lf 25953919136) (lf 18278543368) (lf 25953919136) (lf 25953919136)) (node (lf 117443) (lf 6626362533106696) (lf 117443) (lf 117443))) (node (node (lf 41754251) (lf 216397) (lf 8176268870715454) (lf 41754251)) (node (lf 50157199) (lf 6767927609027614) (lf 50157199) (lf 50157199)) (node (lf 105037) (lf 28369305660) (lf 105037) (lf 105037)) (node (lf 28087851) (lf 8317824551395342) (lf 28087851) (lf 28087851))) (node (node (lf 40185479) (lf 13423423281176) (lf 40185479) (lf 40185479)) (node (lf 8470687271) (lf 8952246255009832) (lf 8470687271) (lf 8470687271)) (node (lf 30253879953) (lf 16247771682858) (lf 30253879953) (lf 30253879953)) (node (lf 65923827) (lf 15966582919216) (lf 65923827) (lf 65923827))) (node (node (lf 50676377) (lf 17345008171086) (lf 50676377) (lf 50676377)) (node (lf 34007775931) (lf 8951424037201978) (lf 34007775931) (lf 34007775931)) (node (lf 47691) (lf 16797532219452) (lf 47691) (lf 47691)) (node (lf 16805837373) (lf 7331290688813092) (lf 16805837373) (lf 16805837373))))) (node (node (node (node (lf 71301) (lf 17556546632894) (lf 6626916315456550) (lf 71301)) (node (lf 10280714512909316) (lf 8947707548285968) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740695583) (lf 8951424842508352) (lf 8740695583) (lf 8740695583)) (node (lf 25475661) (lf 16248993536104) (lf 25475661) (lf 25475661))) (node (node (lf 27017945737) (lf 199979) (lf 8317004481071152) (lf 27017945737)) (node (lf 45438603) (lf 8878301950007320) (lf 45438603) (lf 45438603)) (node (lf 8036632797480068) (lf 14523469160462) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28625445) (lf 16785836371976) (lf 28625445) (lf 28625445))) (node (node (lf 54862479) (lf 221537) (lf 54862479) (lf 54862479)) (node (lf 17064489) (lf 8952244912832542) (lf 17064489) (lf 17064489)) (node (lf 106063) (lf 15350793013284) (lf 106063) (lf 106063)) (node (lf 34019333805) (lf 6626776460582932) (lf 34019333805) (lf 34019333805))) (node (node (lf 14863981684872) (lf 13216730873896) (lf 14863981684872) (lf 14863981684872)) (node (lf 10981929802813464) (lf 7895066353897516) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 8600134121530564) (lf 16246162642992) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34021427925) (lf 13494560786494) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 18092549) (lf 201987) (lf 8319477040074790) (lf 18092549)) (node (lf 48057991) (lf 6767925729979408) (lf 48057991) (lf 48057991)) (node (lf 66945727) (lf 8881882342146124) (lf 66945727) (lf 66945727)) (node (lf 49759) (lf 6624850704607240) (lf 49759) (lf 49759))) (node (node (lf 44899979) (lf 201017) (lf 16243057784888) (lf 44899979)) (node (lf 46488235) (lf 8950045084254232) (lf 46488235) (lf 46488235)) (node (lf 31325523653) (lf 28361959444) (lf 31325523653) (lf 31325523653)) (node (lf 27577895) (lf 8599298724896776) (lf 27577895) (lf 27577895))) (node (node (lf 39660179) (lf 200053) (lf 39660179) (lf 39660179)) (node (lf 10774259140674578) (lf 8878991292263464) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8389164117101710) (lf 15349719791654) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62772943) (lf 12941315307556) (lf 62772943) (lf 62772943))) (node (node (lf 82581) (lf 13426116558906) (lf 82581) (lf 82581)) (node (lf 5660817893911712794) (lf 7894105623393334) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 111255) (lf 16246163167282) (lf 111255) (lf 111255)) (node (lf 33081643224) (lf 6626091413294116) (lf 33081643224) (lf 33081643224)))) (node (node (node (lf 10228231) (lf 216337) (lf 6909079025907754) (lf 10228231)) (node (lf 6587435529) (lf 7261743893483536) (lf 6587435529) (lf 6587435529)) (node (lf 17071673) (lf 28361953288) (lf 17071673) (lf 17071673)) (node (lf 15491735330976) (lf 8174062599686152) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 14041896522884) (lf 200005) (lf 8317006091683900) (lf 14041896522884)) (node (lf 50160299) (lf 7048440515153950) (lf 50160299) (lf 50160299)) (node (lf 8177644761352328) (lf 15972888006676) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61198025) (lf 6626775655276558) (lf 61198025) (lf 61198025))) (node (node (lf 78485) (lf 13216054804496) (lf 78485) (lf 78485)) (node (lf 49629845) (lf 7895065817026600) (lf 49629845) (lf 49629845)) (node (lf 25469513) (lf 29975146538) (lf 25469513) (lf 25469513)) (node (lf 55913) (lf 12942120613930) (lf 55913) (lf 55913))) (node (node (lf 7821947101064334) (lf 17343110479907) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 96829) (lf 8954172279420982) (lf 96829) (lf 96829)) (node (lf 25473561) (lf 15349993995324) (lf 25473561) (lf 25473561)) (node (lf 66975419) (lf 6908253586874404) (lf 66975419) (lf 66975419)))) (node (node (node (lf 9804456457) (lf 217375) (lf 6626917657633840) (lf 9804456457)) (node (lf 31319216805) (lf 6766277536267288) (lf 31319216805) (lf 31319216805)) (node (lf 101059) (lf 15349980363784) (lf 101059) (lf 101059)) (node (lf 118467) (lf 12112896221192) (lf 118467) (lf 118467))) (node (node (lf 54345359) (lf 216399) (lf 8388199738548286) (lf 54345359)) (node (lf 62750375) (lf 8949358694788126) (lf 62750375) (lf 62750375)) (node (lf 5984586550283113540) (lf 28374548560) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248619) (lf 12940775290900) (lf 62248619) (lf 62248619))) (node (node (lf 41758343) (lf 13770107686936) (lf 41758343) (lf 41758343)) (node (lf 25683650215) (lf 7260510700989484) (lf 25683650215) (lf 25683650215)) (node (lf 15421268400272) (lf 16797527500842) (lf 15421268400272) (lf 15421268400272)) (node (lf 65922739) (lf 13492950173746) (lf 65922739) (lf 65922739))) (node (node (lf 59081377) (lf 17483252431956) (lf 59081377) (lf 59081377)) (node (lf 34006726317) (lf 7191381591232576) (lf 34006726317) (lf 34006726317)) (node (lf 114397) (lf 16246166313022) (lf 114397) (lf 114397)) (node (lf 34021431997) (lf 8597928093448228) (lf 34021431997) (lf 34021431997))))) (node (node (node (node (lf 71303) (lf 33356353) (lf 6697972254930982) (lf 71303)) (node (lf 60117669) (lf 6766963657297936) (lf 60117669) (lf 60117669)) (node (lf 17062196791) (lf 7262026287585352) (lf 17062196791) (lf 17062196791)) (node (lf 32815693) (lf 16798749354088) (lf 32815693) (lf 32815693))) (node (node (lf 7048438653193348) (lf 208171) (lf 8389847126954032) (lf 7048438653193348)) (node (lf 8245948021818506) (lf 8878989144779800) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 60658375) (lf 29967806478) (lf 60658375) (lf 60658375)) (node (lf 62247653) (lf 8175711867140104) (lf 62247653) (lf 62247653))) (node (node (lf 46473865) (lf 201065) (lf 46473865) (lf 46473865)) (node (lf 46488233) (lf 6767241756432424) (lf 46488233) (lf 46488233)) (node (lf 6020121941324106766) (lf 15972892200996) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31869737645) (lf 6909076073117716) (lf 31869737645) (lf 31869737645))) (node (node (lf 15482395) (lf 17477338463272) (lf 15482395) (lf 15482395)) (node (lf 21449081638936) (lf 7895478670761004) (lf 21449081638936) (lf 21449081638936)) (node (lf 8600133718083732) (lf 16795918460976) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33353271) (lf 16793901000772) (lf 33353271) (lf 33353271)))) (node (node (node (lf 70277) (lf 207763) (lf 6908254392180778) (lf 70277)) (node (lf 86569) (lf 7190413076100112) (lf 86569) (lf 86569)) (node (lf 50165407) (lf 8951426721556558) (lf 50165407) (lf 50165407)) (node (lf 115423) (lf 12116138418184) (lf 115423) (lf 115423))) (node (node (lf 45425291) (lf 210235) (lf 16244131530808) (lf 45425291)) (node (lf 49633963) (lf 8880500973279256) (lf 49633963) (lf 49633963)) (node (lf 29180138181) (lf 15347299144724) (lf 29180138181) (lf 29180138181)) (node (lf 64869095) (lf 11291506264078) (lf 64869095) (lf 64869095))) (node (node (lf 7400970914441363) (lf 209269) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 48064147) (lf 7260785042027560) (lf 48064147) (lf 48064147)) (node (lf 21274189) (lf 15352404156454) (lf 21274189) (lf 21274189)) (node (lf 66969295) (lf 16239850215460) (lf 66969295) (lf 66969295))) (node (node (lf 96917) (lf 17343529416762) (lf 96917) (lf 96917)) (node (lf 25416259227) (lf 7261199237939254) (lf 25416259227) (lf 25416259227)) (node (lf 114375) (lf 29980392504) (lf 114375) (lf 114375)) (node (lf 64606424) (lf 8385310030842916) (lf 64606424) (lf 64606424)))) (node (node (node (lf 39654023) (lf 202005) (lf 8386822664648746) (lf 39654023)) (node (lf 14103628297) (lf 7262018771392528) (lf 14103628297) (lf 14103628297)) (node (lf 17068593) (lf 15346759126024) (lf 17068593) (lf 17068593)) (node (lf 54887) (lf 11425701448712) (lf 54887) (lf 54887))) (node (node (lf 10611335695) (lf 209221) (lf 8388199470112828) (lf 10611335695)) (node (lf 46485135) (lf 8878027877404702) (lf 46485135) (lf 46485135)) (node (lf 20748875) (lf 28363014180) (lf 20748875) (lf 20748875)) (node (lf 61196969) (lf 6909075267811342) (lf 61196969) (lf 61196969))) (node (node (lf 109205) (lf 15415078076432) (lf 109205) (lf 109205)) (node (lf 25279678612) (lf 8880503120762920) (lf 25279678612) (lf 25279678612)) (node (lf 28105874121) (lf 15349989276714) (lf 28105874121) (lf 28105874121)) (node (lf 55857) (lf 16240655521834) (lf 55857) (lf 55857))) (node (node (lf 7824008685366414) (lf 17480559688768) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 21723960603692) (lf 7894518477127738) (lf 21723960603692) (lf 21723960603692)) (node (lf 111317) (lf 15352409923644) (lf 111317) (lf 111317)) (node (lf 129661) (lf 8597103459721252) (lf 129661) (lf 129661)))) (node (node (node (lf 4758336132710927364) (lf 199973) (lf 16241447170096) (lf 4758336132710927364)) (node (lf 15966585310372) (lf 6063277284020248) (lf 15966585310372) (lf 15966585310372)) (node (lf 11428729413) (lf 15972884860936) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 8315624722817032) (lf 120483) (lf 120483))) (node (node (lf 10876100105) (lf 217429) (lf 8177094309748804) (lf 10876100105)) (node (lf 16380783056038) (lf 8949633572697118) (lf 16380783056038) (lf 16380783056038)) (node (lf 31864494795) (lf 32002359406) (lf 31864494795) (lf 31864494795)) (node (lf 65918635) (lf 16239310198804) (lf 65918635) (lf 65918635))) (node (node (lf 78361) (lf 17337741772312) (lf 78361) (lf 78361)) (node (lf 33199842983) (lf 6768204365984812) (lf 33199842983) (lf 33199842983)) (node (lf 109267) (lf 29976719408) (lf 109267) (lf 109267)) (node (lf 25579378755668) (lf 25274906680) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 20003) (lf 17484863044704) (lf 20003) (lf 20003)) (node (lf 66421437) (lf 8880231464079424) (lf 66421437) (lf 66421437)) (node (lf 113307) (lf 14527778299972) (lf 113307) (lf 113307)) (node (lf 17419644025020) (lf 8317002870458404) (lf 17419644025020) (lf 17419644025020)))))) (node (node (node (node (node (lf 34309) (lf 6885977045520137278) (lf 8389845516341284) (lf 34309)) (node (lf 87715) (lf 7469551592681488) (lf 87715) (lf 87715)) (node (lf 66419373) (lf 8950875086690368) (lf 66419373) (lf 66419373)) (node (lf 128723) (lf 16797534316612) (lf 128723) (lf 128723))) (node (node (lf 20573393543) (lf 197927) (lf 8175717235849264) (lf 20573393543)) (node (lf 87595) (lf 8878027072098328) (lf 87595) (lf 87595)) (node (lf 30789702341) (lf 16797518587912) (lf 30789702341) (lf 30789702341)) (node (lf 117349) (lf 12937530994696) (lf 117349) (lf 117349))) (node (node (lf 9575653213215752) (lf 221531) (lf 8390129521055848) (lf 9575653213215752)) (node (lf 90673) (lf 7894514719031326) (lf 90673) (lf 90673)) (node (lf 54893253) (lf 14523474927652) (lf 54893253) (lf 54893253)) (node (lf 32823885) (lf 6626089265810452) (lf 32823885) (lf 32823885))) (node (node (lf 9857679021583368) (lf 13216058474526) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16930540709014) (lf 7050091661656108) (lf 16930540709014) (lf 16930540709014)) (node (lf 15725791765) (lf 14526162438192) (lf 15725791765) (lf 15725791765)) (node (lf 34021435093) (lf 31717382200) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 83595) (lf 64065) (lf 8386822127777830) (lf 83595)) (node (lf 10351222039006754) (lf 8878025998356496) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 50691771) (lf 8951425916250184) (lf 50691771) (lf 50691771)) (node (lf 58043085) (lf 11014210853896) (lf 58043085) (lf 58043085))) (node (node (lf 11286027) (lf 199987) (lf 8175717504284722) (lf 11286027)) (node (lf 8199099941) (lf 8879264022688792) (lf 8199099941) (lf 8199099941)) (node (lf 14114132549) (lf 15352397864974) (lf 14114132549) (lf 14114132549)) (node (lf 62245573) (lf 7331424369671176) (lf 62245573) (lf 62245573))) (node (node (lf 23798817417) (lf 200045) (lf 23798817417) (lf 23798817417)) (node (lf 50684561) (lf 8878304097490984) (lf 50684561) (lf 50684561)) (node (lf 28105870991) (lf 14522670142502) (lf 28105870991) (lf 28105870991)) (node (lf 17349179185324) (lf 7331838297147412) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 41760403) (lf 15419380383788) (lf 41760403) (lf 41760403)) (node (lf 16525326907) (lf 8951422158153772) (lf 16525326907) (lf 16525326907)) (node (lf 60999) (lf 15349722937394) (lf 60999) (lf 60999)) (node (lf 66973427) (lf 16386415975528) (lf 66973427) (lf 66973427)))) (node (node (node (lf 84613) (lf 204041) (lf 7330604299346986) (lf 84613)) (node (lf 7663276583) (lf 7190825392963600) (lf 7663276583) (lf 7663276583)) (node (lf 66944671) (lf 8952252160589908) (lf 66944671) (lf 66944671)) (node (lf 12391577405141072) (lf 16239307053064) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 45425285) (lf 201023) (lf 6909218880781372) (lf 45425285)) (node (lf 31859237549) (lf 8881875362824216) (lf 31859237549) (lf 31859237549)) (node (lf 31329723081) (lf 29969379348) (lf 31329723081) (lf 31329723081)) (node (lf 62770855) (lf 5992632319232014) (lf 62770855) (lf 62770855))) (node (node (lf 9716662359303172) (lf 212349) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8527424342803602) (lf 7190828614189096) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393745) (lf 16385209588774) (lf 13040393745) (lf 13040393745)) (node (lf 29153841) (lf 12941583743014) (lf 29153841) (lf 29153841))) (node (node (lf 10069194215795726) (lf 14044585826368) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25145726619) (lf 8950598866604086) (lf 25145726619) (lf 25145726619)) (node (lf 126615) (lf 31197024312) (lf 126615) (lf 126615)) (node (lf 33355323) (lf 7330053738222628) (lf 33355323) (lf 33355323)))) (node (node (node (lf 52240007) (lf 213273) (lf 7331841249937450) (lf 52240007)) (node (lf 23800925861) (lf 8881049655355408) (lf 23800925861) (lf 23800925861)) (node (lf 25953925296) (lf 14523736024072) (lf 25953925296) (lf 25953925296)) (node (lf 118501) (lf 8385306272746504) (lf 118501) (lf 118501))) (node (node (lf 38084231) (lf 209227) (lf 8601229849581628) (lf 38084231)) (node (lf 50157223) (lf 8878302755313694) (lf 50157223) (lf 50157223)) (node (lf 61710027) (lf 28366159920) (lf 61710027) (lf 61710027)) (node (lf 29153899) (lf 7331425174977550) (lf 29153899) (lf 29153899))) (node (node (lf 14433815) (lf 17480957361168) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 8881052876580904) (lf 93751) (lf 93751)) (node (lf 30253883025) (lf 15971283161130) (lf 30253883025) (lf 30253883025)) (node (lf 41521) (lf 13080364874800) (lf 41521) (lf 41521))) (node (node (lf 25946308249) (lf 15420594372684) (lf 25946308249) (lf 25946308249)) (node (lf 50690747) (lf 8880642975636538) (lf 50690747) (lf 50690747)) (node (lf 111305) (lf 16383604743228) (lf 111305) (lf 111305)) (node (lf 32823869) (lf 16239836557348) (lf 32823869) (lf 32823869))))) (node (node (node (node (lf 34323) (lf 17557085609182) (lf 8315216432485414) (lf 34323)) (node (lf 10280714513697314) (lf 5921851526102032) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740697655) (lf 8951012525644864) (lf 8740697655) (lf 8740697655)) (node (lf 128667) (lf 16385220598864) (lf 128667) (lf 128667))) (node (node (lf 27017941639) (lf 207143) (lf 7331429738380336) (lf 27017941639)) (node (lf 5372024290913567754) (lf 7048714587756568) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 7473132551373956) (lf 15346760698894) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576869) (lf 15961199505416) (lf 27576869) (lf 27576869))) (node (node (lf 38084233) (lf 215393) (lf 38084233) (lf 38084233)) (node (lf 8737020433) (lf 8951007962242078) (lf 8737020433) (lf 8737020433)) (node (lf 62233285) (lf 15349719267364) (lf 62233285) (lf 62233285)) (node (lf 16805829165) (lf 7330051590738964) (lf 16805829165) (lf 16805829165))) (node (node (lf 11015690987656) (lf 17343522076702) (lf 11015690987656) (lf 11015690987656)) (node (lf 8739122713) (lf 7894516598079532) (lf 8739122713) (lf 8739122713)) (node (lf 32940337861) (lf 15352406777904) (lf 32940337861) (lf 32940337861)) (node (lf 64342741) (lf 15968193531964) (lf 64342741) (lf 64342741)))) (node (node (node (lf 68101) (lf 199555) (lf 8317003138893862) (lf 68101)) (node (lf 48059047) (lf 8878300876265488) (lf 48059047) (lf 48059047)) (node (lf 25954184863) (lf 7895895282591820) (lf 25954184863) (lf 25954184863)) (node (lf 113357) (lf 7328125834763272) (lf 113357) (lf 113357))) (node (node (lf 87691) (lf 208179) (lf 13494268229688) (lf 87691)) (node (lf 14642600485) (lf 7472301445513240) (lf 14642600485) (lf 14642600485)) (node (lf 5912387943877872708) (lf 16247764342798) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60132005) (lf 8177086256685064) (lf 60132005) (lf 60132005))) (node (node (lf 7330465535302792) (lf 216433) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 91699) (lf 7190141419416616) (lf 91699) (lf 91699)) (node (lf 7825252091006094) (lf 28363485222) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33349199) (lf 12116681580580) (lf 33349199) (lf 33349199))) (node (node (lf 82587) (lf 17479217511478) (lf 82587) (lf 82587)) (node (lf 8471209515) (lf 6768205708162102) (lf 8471209515) (lf 8471209515)) (node (lf 114393) (lf 14527773581362) (lf 114393) (lf 114393)) (node (lf 64868023) (lf 5992772710976548) (lf 64868023) (lf 64868023)))) (node (node (node (lf 51726981) (lf 211217) (lf 14316489175082) (lf 51726981)) (node (lf 14107824679) (lf 8879675265810448) (lf 14107824679) (lf 14107824679)) (node (lf 8740698673) (lf 15343537888264) (lf 8740698673) (lf 8740698673)) (node (lf 7931769028452512) (lf 11288262494216) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 88709) (lf 215361) (lf 8386962519522364) (lf 88709)) (node (lf 62225069) (lf 6415121812836382) (lf 62225069) (lf 62225069)) (node (lf 8177645701663940) (lf 14527765717012) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 6626088460504078) (lf 119401) (lf 119401))) (node (node (lf 40184467) (lf 221567) (lf 40184467) (lf 40184467)) (node (lf 47008405) (lf 8879678487035944) (lf 47008405) (lf 47008405)) (node (lf 25469517) (lf 15348110221354) (lf 25469517) (lf 25469517)) (node (lf 56913) (lf 12117486886954) (lf 56913) (lf 56913))) (node (node (lf 5155429569463331854) (lf 14594751899712) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832922) (lf 8951011183467574) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 23374409) (lf 32804497464) (lf 23374409) (lf 23374409)) (node (lf 66451131) (lf 12116654317604) (lf 66451131) (lf 66451131)))) (node (node (node (lf 70153) (lf 210207) (lf 8389846321647658) (lf 70153)) (node (lf 31319216807) (lf 8954167179147280) (lf 31319216807) (lf 31319216807)) (node (lf 25953394848) (lf 29966233608) (lf 25953394848) (lf 25953394848)) (node (lf 117411) (lf 6907837511914504) (lf 117411) (lf 117411))) (node (node (lf 54337163) (lf 221517) (lf 8317006360119358) (lf 54337163)) (node (lf 62750379) (lf 7260508821941278) (lf 62750379) (lf 62750379)) (node (lf 14649955909) (lf 29979918396) (lf 14649955909) (lf 14649955909)) (node (lf 62773995) (lf 11291507836948) (lf 62773995) (lf 62773995))) (node (node (lf 48050839) (lf 13424765463576) (lf 48050839) (lf 48050839)) (node (lf 8470160935) (lf 8954170400372776) (lf 8470160935) (lf 8470160935)) (node (lf 15421268400328) (lf 16383600024618) (lf 15421268400328) (lf 15421268400328)) (node (lf 64349875) (lf 16241460828208) (lf 64349875) (lf 64349875))) (node (node (lf 59064985) (lf 17482447125582) (lf 59064985) (lf 59064985)) (node (lf 96955) (lf 8881879926227002) (lf 96955) (lf 96955)) (node (lf 47643) (lf 15350799829054) (lf 47643) (lf 47643)) (node (lf 6849877879488034876) (lf 8175715625236516) (lf 6849877879488034876) (lf 6849877879488034876))))) (node (node (node (node (lf 75397) (lf 8989227831901374) (lf 12941557526566) (lf 75397)) (node (lf 45437605) (lf 6063276210278416) (lf 45437605) (lf 45437605)) (node (lf 17062723127) (lf 8881880731533376) (lf 17062723127) (lf 17062723127)) (node (lf 32817757) (lf 16386429344872) (lf 32817757) (lf 32817757))) (node (node (lf 27022144137) (lf 203051) (lf 8317829114798128) (lf 27022144137)) (node (lf 61692587) (lf 8948670694709272) (lf 61692587) (lf 61692587)) (node (lf 101959) (lf 15348102881294) (lf 101959) (lf 101959)) (node (lf 30722629) (lf 6697968228399112) (lf 30722629) (lf 30722629))) (node (node (lf 21647138441) (lf 200035) (lf 21647138441) (lf 21647138441)) (node (lf 12866065) (lf 8954169058195486) (lf 12866065) (lf 12866065)) (node (lf 10892383815) (lf 14315684667428) (lf 10892383815) (lf 10892383815)) (node (lf 31871310509) (lf 7330463907602452) (lf 31871310509) (lf 31871310509))) (node (node (lf 14864921996424) (lf 15415754145832) (lf 14864921996424) (lf 14864921996424)) (node (lf 21449081646120) (lf 8880228779724844) (lf 21449081646120) (lf 21449081646120)) (node (lf 7755433910044820) (lf 16247773255728) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66448101) (lf 14319194513470) (lf 66448101) (lf 66448101)))) (node (node (node (lf 9710085) (lf 203659) (lf 8389845784776742) (lf 9710085)) (node (lf 60649127) (lf 7893825645210640) (lf 60649127) (lf 60649127)) (node (lf 34276212383) (lf 8952251086848076) (lf 34276212383) (lf 34276212383)) (node (lf 48719) (lf 7328538151626760) (lf 48719) (lf 48719))) (node (node (lf 44906123) (lf 202041) (lf 16380497262648) (lf 44906123)) (node (lf 31856089771) (lf 7472851201331224) (lf 31856089771) (lf 31856089771)) (node (lf 31327621831) (lf 14522128550932) (lf 31327621831) (lf 31327621831)) (node (lf 29150759) (lf 8319473013542920) (lf 29150759) (lf 29150759))) (node (node (lf 40708755) (lf 202101) (lf 40708755) (lf 40708755)) (node (lf 10774259677545490) (lf 8949360036965416) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 107089) (lf 15349988228134) (lf 107089) (lf 107089)) (node (lf 34288291535) (lf 13491071125540) (lf 34288291535) (lf 34288291535))) (node (node (lf 49627797) (lf 13770116599866) (lf 49627797) (lf 49627797)) (node (lf 25685227187) (lf 8879268049220662) (lf 25685227187) (lf 25685227187)) (node (lf 108231) (lf 16385212734514) (lf 108231) (lf 108231)) (node (lf 64612584) (lf 7329778860313636) (lf 64612584) (lf 64612584)))) (node (node (node (lf 10231303) (lf 220433) (lf 7331291494119466) (lf 10231303)) (node (lf 14105727525) (lf 7472850127589392) (lf 14105727525) (lf 14105727525)) (node (lf 8740172337) (lf 14521856968712) (lf 8740172337) (lf 8740172337)) (node (lf 52837) (lf 8314800089090056) (lf 52837) (lf 52837))) (node (node (lf 73231) (lf 202053) (lf 8387374836385852) (lf 73231)) (node (lf 46487183) (lf 7189178004557854) (lf 46487183) (lf 46487183)) (node (lf 8177645701663880) (lf 16246155302932) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197993) (lf 13075775778830) (lf 61197993) (lf 61197993))) (node (node (lf 55915157) (lf 13426105548816) (lf 55915157) (lf 55915157)) (node (lf 64322213) (lf 8880228242853928) (lf 64322213) (lf 64322213)) (node (lf 13040390673) (lf 14525087119402) (lf 13040390673) (lf 13040390673)) (node (lf 28627537) (lf 13491876431914) (lf 28627537) (lf 28627537))) (node (node (lf 7824008820896918) (lf 17343120734272) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740173357) (lf 7050093540704314) (lf 8740173357) (lf 8740173357)) (node (lf 23368217) (lf 14526165583932) (lf 23368217) (lf 23368217)) (node (lf 65922747) (lf 7330466055086116) (lf 65922747) (lf 65922747)))) (node (node (node (lf 9808650761) (lf 218399) (lf 12942899703856) (lf 9808650761)) (node (lf 31317117577) (lf 7047752515075096) (lf 31317117577) (lf 31317117577)) (node (lf 102083) (lf 14526151952392) (lf 102083) (lf 102083)) (node (lf 118435) (lf 6626774849970184) (lf 118435) (lf 118435))) (node (node (lf 7258857692533894) (lf 221519) (lf 8319480261300286) (lf 7258857692533894)) (node (lf 62738063) (lf 6768202486936606) (lf 62738063) (lf 62738063)) (node (lf 11688643994620996) (lf 29985161296) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 65920747) (lf 13490531108884) (lf 65920747) (lf 65920747))) (node (node (lf 48053911) (lf 14044985595928) (lf 48053911) (lf 48053911)) (node (lf 25683650199) (lf 7893829403307052) (lf 25683650199) (lf 25683650199)) (node (lf 15421268398224) (lf 14523746509872) (lf 15421268398224) (lf 15421268398224)) (node (lf 8813030826419378) (lf 14317583900722) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25946305169) (lf 17347415701600) (lf 25946305169) (lf 25946305169)) (node (lf 66419387) (lf 7261750335934528) (lf 66419387) (lf 66419387)) (node (lf 113363) (lf 16247776925758) (lf 113363) (lf 113363)) (node (lf 17419646130396) (lf 7331428127767588) (lf 17419646130396) (lf 17419646130396))))) (node (node (node (node (lf 75399) (lf 65121) (lf 6909078489036838) (lf 75399)) (node (lf 45435525) (lf 7189176125509648) (lf 45435525) (lf 45435525)) (node (lf 17062196767) (lf 7895344989902920) (lf 17062196767) (lf 17062196767)) (node (lf 59095765) (lf 16386966215788) (lf 59095765) (lf 59095765))) (node (node (lf 7048439728771718) (lf 198961) (lf 8390122004863024) (lf 7048439728771718)) (node (lf 88621) (lf 8949357889481752) (lf 88621) (lf 88621)) (node (lf 52792967) (lf 14525079779342) (lf 52792967) (lf 52792967)) (node (lf 64344805) (lf 8316449356544008) (lf 64344805) (lf 64344805))) (node (node (lf 54862473) (lf 204137) (lf 54862473) (lf 54862473)) (node (lf 50684589) (lf 7048716735240232) (lf 50684589) (lf 50684589)) (node (lf 6020685853485732878) (lf 16246159497252) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34019318445) (lf 7331288541329428) (lf 34019318445) (lf 34019318445))) (node (node (lf 81563) (lf 17480963652648) (lf 81563) (lf 81563)) (node (lf 95803) (lf 8880641096588332) (lf 95803) (lf 95803)) (node (lf 45639) (lf 16797529073712) (lf 45639) (lf 45639)) (node (lf 126707) (lf 16245755795536) (lf 126707) (lf 126707)))) (node (node (node (lf 39129733) (lf 209815) (lf 7330466860392490) (lf 39129733)) (node (lf 6587436581) (lf 7894100523119632) (lf 6587436581) (lf 6587436581)) (node (lf 66944699) (lf 8881882610581582) (lf 66944699) (lf 66944699)) (node (lf 114383) (lf 21510516744) (lf 114383) (lf 114383))) (node (node (lf 88715) (lf 212283) (lf 15970863194168) (lf 88715)) (node (lf 62216875) (lf 7473263518194712) (lf 62216875) (lf 62216875)) (node (lf 31327621829) (lf 14523470733332) (lf 31327621829) (lf 31327621829)) (node (lf 61198023) (lf 11703823127566) (lf 61198023) (lf 61198023))) (node (node (lf 76309) (lf 203659) (lf 76309) (lf 76309)) (node (lf 63794867) (lf 7894103744345128) (lf 63794867) (lf 63794867)) (node (lf 10892384785) (lf 15971282112550) (lf 10892384785) (lf 10892384785)) (node (lf 17486886587598) (lf 16377289169956) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 113301) (lf 17479754382394) (lf 113301) (lf 113301)) (node (lf 33738290859) (lf 7894517940256822) (lf 33738290859) (lf 33738290859)) (node (lf 126687) (lf 28371355704) (lf 126687) (lf 126687)) (node (lf 64082136) (lf 6204153822991396) (lf 64082136) (lf 64082136)))) (node (node (node (lf 43848327) (lf 205077) (lf 8597928898754602) (lf 43848327)) (node (lf 7663276553) (lf 7895337473710096) (lf 7663276553) (lf 7663276553)) (node (lf 11263474171670576) (lf 14522662278152) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 58983) (lf 6626087655197704) (lf 58983) (lf 58983))) (node (node (lf 9501844199707654) (lf 213321) (lf 8319479992864828) (lf 9501844199707654)) (node (lf 62743207) (lf 8948396622106654) (lf 62743207) (lf 62743207)) (node (lf 28088907) (lf 29973626916) (lf 28088907) (lf 28088907)) (node (lf 31332864681) (lf 7331287736023054) (lf 31332864681) (lf 31332864681))) (node (node (lf 77335) (lf 15419373043728) (lf 77335) (lf 77335)) (node (lf 32798500004) (lf 8950871865464872) (lf 32798500004) (lf 32798500004)) (node (lf 30253883085) (lf 14526160865322) (lf 30253883085) (lf 30253883085)) (node (lf 28615217) (lf 16790411339818) (lf 28615217) (lf 28615217))) (node (node (lf 42286745) (lf 17480969944128) (lf 42286745) (lf 42286745)) (node (lf 11126791401141292) (lf 8879680902955066) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 56994457) (lf 15971287879740) (lf 56994457) (lf 56994457)) (node (lf 32831037) (lf 12941289091108) (lf 32831037) (lf 32831037)))) (node (node (node (lf 4758337232222555140) (lf 202021) (lf 16378886647856) (lf 4758337232222555140)) (node (lf 8174891678910600) (lf 6555858496933912) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5840188786643076100) (lf 16246152157192) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 8385993467518984) (lf 124611) (lf 124611))) (node (node (lf 10884489743) (lf 214359) (lf 8317831799152708) (lf 10884489743)) (node (lf 16378902432910) (lf 7050089782607902) (lf 16378902432910) (lf 16378902432910)) (node (lf 54893259) (lf 32804520052) (lf 54893259) (lf 54893259)) (node (lf 61707947) (lf 6625951826855956) (lf 61707947) (lf 61707947))) (node (node (lf 7656974857) (lf 17343520503832) (lf 7656974857) (lf 7656974857)) (node (lf 25683644055) (lf 7260785578898476) (lf 25683644055) (lf 25683644055)) (node (lf 108227) (lf 14525088692272) (lf 108227) (lf 108227)) (node (lf 13097123365570644) (lf 25543343160) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 22051) (lf 17488603052067) (lf 22051) (lf 22051)) (node (lf 50690733) (lf 8950600208781376) (lf 50690733) (lf 50690733)) (node (lf 114379) (lf 15352412020804) (lf 114379) (lf 114379)) (node (lf 8918858818762940) (lf 8317827504185380) (lf 8918858818762940) (lf 8918858818762940)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d7c5ce730635b05787de0e083668a8853a37e8c218d5c8120e083668c78e518d4c372721634f23a892b28789298d2c8e234b8b0e24162df1ab9d69492c406492853e8b7924a14f923e73c84063348d52758854a1589ce274d815e1f78539436d28645250830c39082436524b4929d198d1cefe0a4a34341e9275400d15249f912d3fccff22fd90018cdcfca1f2631b0338b918c2c8ea24a62ef35d8dc549cd1b249bd25649c524b48f9cf28bb9d3622ba30a75a808e8cd85721669ce275883fe3f5924a71b869e74287528c6a2fa1ef524b48fa2ee74d808e8cd859a8c29d6a7588fd61108d2215c9ce237483fe49b8b0a2c39d5623a892a2768e22492905e449a31a14687460529d4e71785f2888526f48f9cf28bb9d3622b808e8cd859a49b633f17a9d4d49be30a75aa2ee74d9d623f58d223c0926e8ced06e46187c98cdd23e73c84061118d463549d5e3ac9d618bbe30a75a923e73c840663c86aa71b9d1a0238596111a2ae3519d567578b0e130a2ee59150733b591b241c92723be630b8c285728b86333101a2dd8c2cd5a101a2de73883fe48f9cf21ab9d368c2a31a449905e746918222b87b98c2dce21d4a309494d07e494632f4a1910d8cad06e445632737485158c8ce428c7cde23798c218c6c53e8c662971dda2958c6c516374859a7586317444a2c74a2912948fd23e8b185b675362c748fa31a8c5a2c58c6c3fe8b563178b5a2ff1d1875e8bc9d098b1e2c671b858248f84ce8ab9d568c59d6a2c38d2e101808e1118d52758a2fe8c69d361a49d0a3b5a30e3be914a4a192658c6dc6e2c38d2e746889a3f58f0249b906e46187c18bfcd527588cce8c59d6a48f84ce74684061b386d211d9d0a03285a61a49c5e7389d3605285562268fd68bf87bd8c5d23e133a313160a2e31018d5a8b762d71699ce148fd23e75aa2d68b8630f09986618bdcfea39162d78b59d4e48f9d6a8bd87428c2c6a274262f7730a2d6753a2f67389d1a22686da0fe85b216b9d667178d6e02b845a445906e464a30740288458bdc582746a2d67539cc21b6923e75a8d5a0fea2c671b84061d1808e111847a13a86a27579d0a35a82668bd62ff144a2fb8b691818bdc6624539066444844d8b5d23e75aa2d68b8c6ae74d62d748f9d6a3569cc20fea2c671b8582746840616a9ce2023844613a86a27579d0a35a82661b58752198914e419911211ea29e1709c5d493d14a4a1916548fdcc2160840648f924e75784ea8b8524f8b59d0a1a49d363f29d1a345a2c671b849e35a924e369894a8bd8f0249c907246ca2fa8bf630323a809e35789218bfc5828bf8eaa75862ff3548e4a3778e9275962fb8b19c6e276a2fa75588e201c89058beceaa2879d618bdcb0a2c39d568bac8ea0278d5e249524f7468d161b69d4e8b59d0a8b19c6e48e9066493926a3c08ef62c28b0e3309d5623a809e357892a276869274d8a1e7588e2215585aa738629737a853948fdcc28b59d0a8b19c6e746a2ea11e84ea7578d1635aa2f62c28b0e75588ea0278d5e249894a1a48da648f907245ca2961cb62f7730a2ea13a9d5e7468d1611ea2d6742869274da2961cb916a419926a3f28f018bcc69274d62ef2ee8b358bae2c671b8582746a2ae75588e234b80722c3a2ea757a2ee3c08fba8bc910e41791a624189da3838e4e75862f3746849e35a90c30fe844d41ed07a43062ef1278d6a0fe9266417910e11362eb160a2e7101a2e3351a2df02384458b6d28644962d70fea2c671b858274682663b586d619a914a41792668b5a2ae7558d2e2c38ef98b5dd1a1b583fa3b5a2c671b826619a914e419911211e84ea7578d6a11362d3444a2cf4a2914d26cc40212786d626c62cb0909c858b1c36a72149b326ca2c300586698afc5a673062bb2da87158adcbb68accc562cc51af49f91ad8abc4060278d5e11162ab49f90fd8a9cd2a01b84298a8cdfe05c853948cd06e48c8cc9395cc3e2ec8c9d393ce4e3348e558a7c3fe02b84518a6d09e8a4d29643754ab52a8ab22a5a29152ae29a8a48a7a52a629b2a98a9260e61738a6a172228a1618a6c8aa22ca1918a5dd3622c9d198a4d4ba2a094a58a3c0aa35a8451471d262471628b31e8bc22b68c9d072c1ca0ea6287125847e72a628331e89872f18ca10eac33e0ea496b261896a2e4627f6c49b0e2e4627b8988e7d89dc7a689ccfb23eb8d0926ccd6a11549a726c8b62269626f23a8b26355892989ac8ea2838d5e0ae8929899cd16369626337c8dee308625f2f48329896c3420d18059895d29247d62532748a69893c2b20ca624b31f89362718aba29747eb3e785261fa87a1891cfaa409624331e8ad23108c9988fc30e1e6d0de4a590c90ccd0ee48992990c7c3322da831d1dec77a05b85391e5c79a307879588ecce233381960648e4988dce2638c8d0988cce2a38d8d0988bce963a2a1bd88ac33e0eb62270b38391888dd667588e8e73c621f0568162308621b0ff874614562170fd8421884cd2634da011) (ReplayFast.packedGroup 6 0x8cdcdd68cd6373375a3f925ae3de73085ba717856a738814a8f79cc21629d3625a85b68dc637b1f09ca60fda3fd8dcc53e1f09ca60fd9d4e1d1851244b927e43f841e34a8592758496b74687c2729858a74da3de730a37215a9ce214f84120fd84b67578d8216d9d4e2268746144912e449927e4a190fe460896a1ef80761649d5675888ea3508fd68de8d098f7c56a738853e74687c272984828f785c2717a40302b83f6900845232b8cba107a3d28fe64030fd910e44492864a290f644a841e32ca3f98f7c7c2729848214f83f675386da1629d368f7928643da3ff107a26e1068d2a75a892a758633b8ce90fd462d25646263a3512904a513637315a9ce214f9d1a1f09ca60fd8dca164858a7589d3634aa372730848210790f64a1910e449a3a2753a3361719d658fec14a146633735ba3358e8c6da8e8637374687c2729858a74d85927588d2a372856a738853e0fda3fa10a800616d9d4e22687468dc851d8fec53e43d9286449a3fa05285ba71763fb37287c272983f6146496b14f9d1a1f09ca60fd842a1068d1e1209d5e25a9cc18fdcc3e2cc63f32f38dc23dd63ef0fd848211363eb1f09ca616985aa7309d4e120a36d8f9cc623fd63e34a190f610963df44391268e863db1f09ca615383f68868512759814a1729c5d8f5ccba11663d38b690f546dd21246d63cf8cb90f58f2d0f64a191261f09ca60fd85c68f1e38614563c30fd84298efca062888c218eec93a26b63b72808c218eccd6a36963ab1f09ca6159a3a98ebc54e1599ce28eadd620578dea8e363a702b84598e8c746145851232e801211663973748e218e3c56a14e638324f80598d8c8e22c389018d7c3f6150814a144912e49f90fe10a633f375a33e145523f052923d8cfd12e49f90fe10762ff00f868d8bcc14a8bc621b375a2198bcc7c2729855a0fd851a48f8dd61d1a33e759629710487c2729853e150855e7389d62057a2958b7c37a71b492b35287c2729805e01d806e7559c6e23a8b2624a626f0fd8d32107527b449910e145851232e8012114524b43f927e46187b948fc3f6150851141fcd3e371496b360840a1f09ca60fd98f263d842a1068d0e34c8d3611e9d6a7558dc63d8896a1bd80d211d506f0358475419c09a89b4f7f41f92791f0c7c249284d6757923e3b19cf13dbcf6e2d98f7d417cdde391435b0d6835601647c38d79cc273883fe1f0924a11e9d1a41b905e74286d61139112419912a453a2de74d87528e08cc214562df8d79ce20ff86aa71b826619a8ed68b7505f492847a8d79ce20ff9cc248f906e746a2f275386da113910e417918273c88a61f086921a8a2fe8e562f348f9d1a73ca36222ba2f18d8d06e8d79cc273887c2492847a1a49d361a89d6a8d89d623748fd68cd905e46087c98d8d8f6101924a48f8506351a36235d8dde8e38e468e88e4a31686923fd63a33058f964058d0a39f88ee17c8a5d8d8dd6648f8ea273c63370ff910e44984528b0c012146506f32f924a8d79cc273883fe11ea3368b09d361a486aa7429c6e41b8266004a3618b0dcc235b9d6632ea35e73883fe1f0a3a2145851a8bf814a8b09d4d8e8d23e73c9d1a22ba336492847a449905e459872d8cde35e7468cba7308d6e75986da7539ce20ff87c28cd905e449851a052a2c18e7cc5a3fd63377469cc21b59d0a1a49d361a89d6a460923e73c88ae1f0a3358e4dd668b0c5f2717506f8d79cc273883fe1f0924a11e8cba32f851a44a912e419906e746911245486d68b084498e1cdd67596373449905e8dad1821ee636319aa2d2112505b41680218d7d24a11e923e73c9d1a8d788ae2299d3675386aa1ab869271b9d6a74282663b584028da9cc21b5866a4539066444a362113635f8dc9d4e8d7815e0fea3727539d1a492847a48f85de1769c5e8df910e41791828e4a2218dcdd1a492847a8e1905e443a3718e5dd3675a8fca1ef63870579182492843a8e387c248f9cf2101a3964d1a392758a2223ac8df6757853a35d8d0a1a184d62069d1a73086da8e196e58e4d24a10ea38e1f0840637a853a391873e3ee87e28e46397460923e8e5a39e37da2218e7d1828e387c2101853a8e6c73e1f387ba74d6397492843a8e3840637a853a3918fba1f0873e1f6a3931ef9d358e3c42e492638b0d5879d8e1cf521c263830fe86d6199637f8db80ae753a362114637b3b79d698ddcd5239163670fe844e11486de02b9d4e1769c5d1f0c53e492923e73c84068d49d3615185627389d620578dea14e873e1f09d6a1ad86a271b9d1a74282668dda3667306377100924a11e86d6198914e41991128db844e753a36335b85de75947c314fa35274d923e73c856275885467389d1a0578dea101853a1cf924a11e87c2417910e452a3627428782753a3738dba36a730636f0fe86da113844a35b80ae75985e2717636b492923e73ca36713585d67578e9a75963631008ed68d886651f0d23e73c88ae0578dea101853a1cf91823f287c18d8c6d21b59d4e)) (q (ReplayFast.packedGroup 6 0x16c85be1729ce27309c5e1d780ae052852244b927e445844e1124feb32f800e75380d674287c272983f635b9cc216985ba7389c5e1d7814a148912e49f896b454866510ac42a7588cca25a9d65332c00e75380d674287c272983f616c85be1729ce27309c5e33286de02b912e8ca8459332c3f61d785528c948470039d4e0359d0a1b4a3ea22a9ce21d7884525ac42a3a19d6110ac92a0039d4e0359d0a1f09ca60fd858e74d874210a854e73885ae16985b27179cc275980ae1b7845a44391164a1927e43d919214f84268b2a2d611e865910ac0d674287c2729800e75387420fd842a43d928644391261459d5e7389cc216b86de8e99c5d163c58e3528fea3918de239398f263d83668ef4783116801214847771f08782729400f00387c272987761e0dcf21299d191ddc96a003444f1209d19003c7c272983f60039cc216d85ce17a85e673c9ce27599c5e150a37244b927e43fa379003c7c2729844e738800e75885521dd400f1e0800e74d47831139ce21f09ca61538775003c00e1ddc44e73887c2729a37a90090f6717928617ca336759400f1139ce20359d0a1f09ca60fd853e1509cf217085c67179d663758d6e8a7910e44492864a290f648b877675a8d323b584260038cc91ddc7c272983f663c98f624a8d4a1098d368d58a1e75547733fa9d69113c0d674287c2729840e16a85de73c9d6635ba366443928643da37a156855e74d9d621dc9249035c7c272983f674680d673c84a61e0a2de43d92864438776730844e753a22273885da8df9c5d888c44e753877673087828b790f64a19d1a1f09ca60359cf2129a336900a391113c77673087828b790f64a191264439d1a1f09ca60359cf212983f61b6a36e113844a7388cba8b0527b02280591e0c0d673c87c2729855a8a59d351ddc0d61dd84121e09ce2175a222492cdea057857e14e47830359cf21f09ca6150a2de43d9286449a2fe17b9c5e8bca41d1dddd1a1f09ca60359cf21cf878275388a649e9ce21dd9d36156924a8b763531b68d6e8fb527b74680d673c873e1f09ca612983f6150a3528b790f64a1912649e8512730814a17b9c5d8e6cfea3528e518d4c0d68bfdcf23a89d658b7dd1a1f09ca60359cf2129a3791e0c73e74687c272980d673c84a60fd878273885428de90f64a191268f19d1a1f09ca60359cf21299ce2150a37a43d92860fd85ea49e9cc105bc16e30840d7104a2fe035a3ae90740d703585aa8b79ce18c1c69a3db62df8b7a37a43d928644980d6171a3861f09ca60fd85c290362ff8b780d61f09ca61cf87821db9ce274d854e8f2a3798b7c0d625add1a1f09ca612085b673046fb3528ff5035c6fa03587c272998f263d834a8d49d36159854e7589ce21e4a3be8b2896a74687c272983f605781aa01780927558d36169a3ea730910e120a3e18b5c8968c15d5f169a3da73840d703588961be873e75787ce74d924a8de5d5f1cf9d1a1f09ca61209cc21699ce28bf91264a1918275762bf2f38b91757c8968e640d7753896a74684121f09ca663c98f68afa2d68b7869674d889a5b9963a1c886da12d951a7309d5e2f58d8211d85be03580d27598b923d0900a5c962df1f09ca625a9d4e8afa2d68b79d6a34c86fa1cf9d1a0fd9c6e1b2806e1dd842a73890f64a191268bf963a58c882a1c7959a53e82d68cfcbd60ca62ff74687c272983f61209cc216e9c5e05285118b7dd1a10487c2729869a1a99d3622696e658e87221b684b65469cc27578bd60ca8d820b684758b5c6761be62bf1be873e1f09ca60fd847a9019ce28af9cc290592798afc47a9019ce21be873e1f09ca60fd84de7578d1e16fa33e75946fb753896a74684121be847a8d49d36226a3ae8de90f64a1910e19196fa1d1a3fd545cde28ef46fb8b59d4e25a9d1a10487c272983f68ea84828af9cc273885ba717814a1be9d36226a3ae1d19516144872244a85be4a29d66463a3051bedd1a1f09ca61209cc212d9d5e36086fa8b79d6234e8dc62f38ee71a68f711bec4123b986fa8bf84758eadd4e25a84128ea9ce2906a41f8d49d35906e3ae1d196358eadd1a8fa8412901a3aa74d910e4a190f61f09ca60fd869a1a59d6a71b8d3201b8425905d28643da3798b5dd4e104a41674da3ae8b5a41a738a4068afdd1a1f09ca6120a2bd906c4128eb9d1a226896a1f09ca60fd98f263d874658d848212d9cc27578d8216e9c5e052851216f912a759928a463a41a1b3a305906c41211d803e03580d21a38bd63b98b918b5c646104a41674da3ae7469d4e226896a5be8746738a2d611ea4078de90f64a1910e90162d7746896a104a2d68ebc7c28eb9ca58b5c89a1f09ca658e96fa12087468b59cc1905cbd61a686963dc8b8e0ca64130fd916645c9286495910e440844e1128cae00084258b7c7c27299d1a0fd848273085ba717a4121699ce2374814a146912e49f90fe8a9a2dd904c7c272985528b5640f8fe9c5d902c8aa1ca64078fa9d198ffe3ea73863df1b38731) (ReplayFast.packedGroup 6 0x3dc63873208f42408563f3c5963d594cafa31496511c2c9c630847071c18b8e1c262ff320a2fd097cf322cc41cf073825d049c12604380598dfcc823e48f5a21890218adcafa8ad517f4a4917d8dec07a06a636f399a3598d9c2aa0d2a3358d6cf4e3d58d098accafa8ac63570aaa33731888120e151eb49891e98bfcf9240862f703a830d594c2b22cc50cf89c90cd217c33e217564b2c08c21433c8721e787a21a290cd58ccd8237142a758c887659282a640f96518bccf963fd62df3d28f71464c7da46462d703a8301591cba62ab8c8d58fcc522cc563b075a24958dcafa8fd50f346890f158cd63a0a99042594559b3078ff5458d28245854fb48790d34a090d150bcf463cf8d094a3cc623e787ee3fd51933e78ff50a9c2a63208f424a3963a21596363dc8b6a2f58bba2f18bce53e9646592963e3098c6a2aa96321b792164a590de0f183e2566942e0ce82c20e49192206902958ccc6a8b49632566833a0b0839245286dd58ce2d25668c82206883640a88da47d96318b4cc8221b83ae30790210c1c2c620d83058b2cc8221ba229452d14a43743072ea8c6a0ce83060e462c33e98fa234262972c08fa23bb62232be8c4e2cc5d6b2be8b31759c90a2ca5d5f0b390ed755cd3a3915d0b7bf88ae7b3564f2be8b294a3c2a64a3904e5939cf331887994a3cf424a35ce30f98ca1730cdde1165c6f3e4879b2048ff50c1c79a0c141430b090ed04fc13e009814163ccf92590cc463fd528f3e4964e0a990523dc8bc6592522f35d922734e8dc547dc5be1c551bf3678f7944ace6639c8d090a9cf1a59382a64139639261cf0a3c88d090a9c9860a996523d08c82215963646f902a206886e218959a58c8c760cea22643788760f683e24a5964a53e912a50b51bf26191be0f1959946fc2a6594885658d898631d88760f683e259294fa50b82c246490de4a5912b4858ab61b7904a3099129464c33a31d838e06e8e7a59049870a9965232091922619649466c6761e551933c6904a593518f3188ff9455c6761e7514f2f58325452d296485485f321885e0bb83ad072c2ea072512b5918f165934feb0f78c4a0e14e570f7910d0a9cfea39582a5449c2d20b68059395c876395964921dcc7a2f18875071c1c60628059433c53634248770fa90cd113c87611342a740e96390a6c2a60a680591e0cc7a1e0511731e90cd443cc7a261cc4a26150ff4a4928d43bcc76208833a0e450cf3128ca141bc966418d1f64a491bd3facf1a5934e573c690365934d9747d929243348573ea8f42320885640847832f18781332cd764074cc70b7832525ac1ba085492b3c18f12342484748990ed1e0cc46328477f4379296466477b31e8e551ddcf421dccf262ee8f711b7cbaa323442301d8421163cd963648b91113cfaa10acf5a40840d71028d9641b400f0359d0a1f09ca60fd98f263d842a73c844e003853e150855e1569ce27589d361038dea492877a1dfa3be0de9c6e01b826616386de10990f64a1914a19b8ed68e69d691b7d8f663c842a73c87c2729800e1579d621509ce21569d3614f840e37a877a492877e8ef8d0e34c8772394458f10a8775003c42a73c800e75380d674287c27299d1a1b484a6229a37a43e928a45a872d15ed0da43d445b34e8e49113c00e75380d6742875e738840e1d09d3615e98f263da35910ac00e75380d674287c272983f610a9d6a34c8ed6163875e73885ae16985b27179cc275980ae1b78d6e116910e44492864a290f6453866a002844e109458f0359d0a10a9d6a3b587c2729800e75383f61639ce21e09cc216e8fea717814a148912e49f915243f86651e0c58e73880d6742842a75a8ed61f09ca60039d4e0fd86de1999156495911a44c884671785ca7598dd635b8781211c14a02ba3d6148458f0359d0a10a9d6a3b587c2729800e75383f616b85a616c9c5e7309d661b780ae35b86668b4845910ac7c2729892a10a8d0e34d8d2a7559d62163856e37a8a1e392458f24a842a0039d4e0359d0a1f09ca6738875e2119c5e16e9cc216386de44b927e25a458f0039d4e0359d0a1d787c2729892a10a8d2a758a3da1639d3525accb60fd8969211c00e75380d67429ce21d78cc675987c2729892a0fd814a148912e44a927e4a29d1a445918e4028845331c92a10a8cae0039d4e0359d0a1f09ca60fd85b216f85ca7389cc2717875e1b780ae052845a8c5852124ac00e75380d674287c272983f63728cba3fa9cc21b7892a75985b21728cca7389c5e758875e02b814a352845a444928a44a85128f6853e8bd9d3524ac0d6742800e7538fea73086de32e8cc637287c272983f63758dce7389d6210385ae15b892a71780ae11691124a29062449873e1d0853a74d814600882661ac9c6d449c7c272983f63fa9cc232e80d6742800e75386de3759ce216b9c5e02b845a444928a4538cc21994feb16985be8e19ce110ac00e75380d6742842a3fa90ff1b49d193fac00e75380d674287c272983f63fa9d66))) (q (q (ReplayFast.packedGroup 6 0x29b95c20b081ba92a91c22588d9e594644b02d81354a0c1ba4a051bf4d083ca46f57233c98f71591cfaa40851bf912972291e934257091be5c58abe5c48c3a40c97263d096465c4951a5c38bae922945603aa47a3258a6e23ea4333de8d9e4188ef23dc51bf54682c2912970e2eba48a51580ea5c8a47a4d08c9629b893206ea4aa90c91c246f8961912d0de370a47a4d09722325a4323de63cb408901e2068e5a5c7c39a28f934747a90e94d0e47a922971e0fc8c860cf928a318a3ca2bb8af227193422d6a44a308534331890de4d093463c68f6e3dc8dae36e8b729018c2192fcffa3fd8c223528de639264bb3e68ff23538e4992dca1606a63af3bca3ad3d4c9ca289467f3d4867e3bb648f311a48d92cc5321e864af88781a991ee4a6915506325990622c442e70b9a47992ad0e64799281929cc4a92364a301e81aa00e8135927c936297649b9018ff58f2cbce4378dc25c7903e8f28f79925c08624764933528e454a1c2f24a1648f2f18c9947ec8fa2c589ea475d1d647e495f30c88fa2578b15922e456921cbc6498cc4a49864830b8805991fcbce370a2a78a989a991ec67a09e6477355892191cc9c6296646f3128ca591acbe228e64670b88279918cf92409644f2f08c998fecd4224863c711787158e3cc3e2ec8c998c9cf92407630f19d87058a9cb863dd6227889a3c63e497258a3cb863de6287117870589acc423265ce33508919591cb325c654fb30f8ca14a5c72253e52930308b914a2d722412971d4a1c2e6016528331ba44d244cafa244527f023a26949acc6a591442334d8421498cc7a7385257103a38d491c3fa8fe5213124a285100c4028c3520f128a28d482c3fe8c952070fda2a50e5cc760e5444b0fe844919cc40219c466b1008669199c402199466f100866d198c40219844530fe8451146c3fe14645130ff8511147c3fe14745170ff8515148c3fe14848ff23888fd240c8e224049072388905107c3f61074a3b31b8a392c6caf62c64b132bd8b110e7cc760e7438f31d838d0e6cc760e6500f31c900d290cc6e2904a3f31b8a3d109c3f6109441b0fd8419008d27e00850bb49f90b945bd27e45b51db4a2926946ad28a46a50b74a290b543ed28a43e51d749891d942ad26242a4b574a08b5541ad29241a51cf4a491d5465d296473517b4a59179270d1962705203465924546ed19646e509b4849099424d2124245173495917142fd25642f505b4a190592f9d20e2f951ff4828be5473d2022f9506b4818be52d5d1fe2d549c347389c1008d06a008645f35a84570fe8455916c2ce0e4cc760e45d672ea8c8f31a8c8d313cbb63139d6590ac33e0ef82d60eb4ccb3208cc98dccbd68fb62cb0f1a2c98d2c0728d262a30ffa371072cc8607243ab32183a9891cc82891625331fa251246c8ea246492723a89253bbcb023bb427b2c18279111c40611144771028475329cc7a3294ca331e8ca1327cc7a3274c9b31e8c992cecafa2ce4b2f2be8b2d2cdcafa2cd49d723c89d5247c8ea247492323a8921297cc7e2974cab31e8ca914ec40e14e4a6331f8a61296cc7e2964a6731f8a6529acc7e29a502f320902d407cc8240750273209025729c7c2729468f104868d0edcc860ed622b321a2290ebcc860eb43b332183b1408cc82408502b32090298a5cbc290a485f0f1885d890cf928e15cff3d3a295492c40e492551f103a2a1478cbc28904323016829a0b48321437e4565468c4a31e8bc632883ca57082c20a99ce251580e6326865a18b90de5c3813e3689cf647887225b9a3fe3d28f7234f8dc63388d763919cfe3a19cf9478c2a63128c7a2f19ce2515862e54680e61968c9a32883ca57082c254790df31d8a6e31ea2422b197125c589ba06e8216427929643791e20e3839a28f833a2068e5a40296fa89197250eecc860ee64575c7904a40f97225c99c6f3188f1a71b4b332ee8b31914cc622f38f1a2048f723db8ff63d18db69014b333158afa0ae8b31913c38e2f88a392cccf262cc54fb0b186df2ea8c6a0c394fa1b7644b3e4903e5c9644701e8131910c25204f4ccb3d58cc9097cc562be82ba097643f05d805990ecd9e259643725d8b9190ccf4240c972590bcb0e6ce642b31e8c422b48c9d909cd46371495f418895d908c9c6906cc422af8a25905cf6a3fb8d9e3818ed1903cc760b08391901cf9a3e58d09470d282470515349f91518ffcf4a8fdcf1a3dc63ef3d28f79594cf1a3db4b2b2ef965110acc8622284292c5caf62c549132ca9d662448e498facdde8d663e324c896158fcbba58f63db3de8d7e2e463d73d08f71889cc768f1a2265c9881a8e151a31af91a21b063cb3d0972541dc0224849075594cf3259463c731d8842889444f320844d8ebcaf609f8b19468c09611150af46890ad429d0d24295ccf75c9cb21229ccd8ead29647847e33e787e28e9cf1a3fd639b35d8e7d547c2a604f9cea03980ee547519f434919d58fcafa58f5d672be9d65497d26249763932da8b8e) (ReplayFast.packedGroup 6 0x8db9025975cc16289643f062a43d973c3c697365d30678059919d11623f434f0d3a465973cc6297342e30b8a229973c806972c33e0e148d70f888d5971d88206e94d9490d09249065c32948ae996fc9ba28f65bb149879596dcc1640964830baa48196cc1d20ec65a3310a5a196bcb662daa2d196ac86e40865a701ea449968cad6329659f33c8e49934e4d20e7651330c88fa944659396497e1966c542157855a82d65971538552844659320d962947ec09a8c2495f30c89ba2578eaa47e498f263896e2e4658f35f8d7a2e4658b29785f2296652334fa521961c8fa2c56583052851195fc84e95ec5261e865738b19141958d14a21150ff43f90e1951c0e6085653b05a8059948cd3a3fc57333709731947cf923d08ff64078c5a546637737aa375934d346290645702fa4458dfc8f230852db21688cd4a0c84e233516f1fd88cd211cc26323444f0db83ea0db9522211844e4a09526947972a0f195ca4b6836e5bba37e5d582c22ac80ea2018fba9159702515833a20f8f8e43890e643a917e43490aa0c0830e09f8f1a1b0865e1d9916e1f26457201a5614b6c0ea0f195ca0b08806318934a4d392da5d587e25c0945643990d20c387220a98f1a3db8ff68bfcdba5b8cdae901528311388460db92828df96fe113836e21192828df96e25d3d03e5d356e30db844e21192828df8c2640f97329488aaa03a926a48a90ae201885a5b8528354892815bfd03e54b528340fa56695aa53a5cc974e5c296f62aa8c269349711113c8460db844e4d395264d29752947972a0f180ea2ac95ca1fd90325d592823d096ee218a546233902a2da91f55bacdba3db528321597025c490ea42a87f621a96e1113c846548836e8bf8b66915904a40f8c2654a972e5d68aaa0f183e22158c8e573945e485a2928ea844e4a056e3233860e08652830b092825bf96e25ba833a903881a95c56ff5c496fe95dc86a95cce7a40a62ff21195220dba456412903e309972e5d68aaa0f18856323a2fe573970648596f28a49711951cf4a951656f35da2c1951c86294ad02240aa3d63de8fa63e8a45b35d8d3e342516f461916e951872d8bfc8623d68f7a3dc902a35d8d3e37197471fda5494b5e2c2407529b20d833a485a29291648472f395220dba52a4b595265d1a51e0f18c6220195ca4b69756211a3fe5bb48470b08c762bd8f3a21087e25c094563e390e643a88462d590aa4a6892e4038e5a3a78ea2397973a3c68ff63fc8c163e68a6a29681ae2ae821639280de36d8d4e26a52db4d2934e8bf52d740fa3fe95b92d64b6952e8bfc86a8bf656f548a56695a974e948a53a5bd970a3098ab60ce8836323914a903656b3c6a559959cc621f86563212834a3e79155957cdb236f8d098fac46213d62ff95688063e48c623fe8d4a8bfa3ea409655b3e48c622018ff5955cd4a954cdde342652b548836e94a97524d4935640f975a3d08f7a36a8db68b0886a408652b41290324d395264d2a51e5d583c63d088565728f7a5c082c23708daa36d833a0a9a52a03996ee20d872288fa459953c81a952c646233444f0b088623d6844e40a97060ce838e06e8e7a5cf654718b80e608656fb06e96fa28f65433708f7994fcdc20a9653b0f195d194dcbe227c653314d87a194bc1ba0e3652b218a2c2408652746b88fd515c33a51565230f89461545c9ca3178a260d79515548e5225488baa5d165232e88b9a549651f0f89459915d74a41297454a5c0e64a5511746e91090dbe4560db8bca445836e0f7a455946ce6e3988d09945cd4e24865132c491d627d650f3e29195889e2260e3650b3558919941c2da04e65033ea902d93fc93629664fb04682da8cf64f70f5812a0c764f33cf8eed93bc09224764eb2e38325939c1a201664e30248d5624964df06e8395078c3ba076c1da0788059936cc5e89683854a0c9324a064d73d08f79934d14a32364cf3e4a4cb3d0901d931cb622e28329930cdba34264bf357a30992ecaa232364ab06e8209922cc262e68c8e48a90ae082647b47a922190ccb16895921a32362272d48a395c9c9a226b8d425c6c0928c257170aa831d5c4c8365c3c33a91643230b683215becbe20e356e724d8ae9570ce723998929546cdde39254fb2ec94f946fcb8629a436f0db91be1e0a45541bc8fa30c906e2c5545720fa40d4d0c092248528b05581a9437c93206e90de92a51bf0db910e4a250df47089613cdcbc23284c9302181350dbd3420f2a4c246fa47a4d08c963248f365c6963e3c5836e593a4ba3fd4f3754695c2922a4c25c491be91e93423248c7a29b94562e88c32437970e03a88fa5c58b723cd8f4a3d096e65c988425c796fa0ce8f8e88990e621191c24a689663a4900d5c7c34a1fb8f9e92f5717546a48a51580ea2e8a47a3258a6e90c50df930971254682c291e93423258a6e92294564378ac637097163de89ba06e8f4a3d096e65c98842397971d930d3420f2a47a4d08ad25c38abe5c589325468bae922945603a91be)) (q (ReplayFast.packedGroup 6 0x3ac9a4156bcc7e3208e8e8e69a49507c22266f51479879615061c572061459721096550accc7e31e94422a29449061e67210b8c063008c7a1668596160a68a0619b020ac941e45187a66bc875259f541f3218c7a56d8c7e5b0823651281ba64b81569a142b316685820619b2e1659b029a2a67210b8c7e3008c862fa82b250786a24518ffe6cf82363f595ba51381ba5b1541f6c08c7e3018c021e99af21d4a57259e9436091819a6c78a7659d51476329b2e6c08c022e08bea2d7869e1a899823ff9b3e6be832a3f594310acc59a16081866cb85966c0a68a99c842e14f8c7e31e8b823218b5e64b822205581ee02880b60329a5a507a6a644f82b256b86ce11291128b1914648242b332082b25a1513f3018c0231e8b823218b5e1e9a57e44f55af6c08c0630095ae206874621087a259555af6329b023008b822fa8b5e59a875240d9af21a79afa0ca8ffa66094330bf950d507c58264b81563218c7e08881ee02d859610b941e56b965e50c81a60b388429a0839a2cca2925119b4f4858845597db0231e8b823218b5e5af9436451c83e1d49b0a6bc885a44fc69e0ca83f1061c582165859a99c842e44f818645195ae5979b4e50c56bf3018c029ab565f56b941e31f82ce210839a43aa29247a921606996be59794415afd65e50fa68230a89ba3238b3e28e565f09182226578ebe65355af31f8c825b29452091819a088a24e5af541f31f8c8656c941e091819a088a24e56b543331f943259882460668222597a24f29d994d451c18610b8c7a0649449061d13e9a28582165859a10b8c7a45181860ce82b220f839643c929e40fa24e5998c0231e8bea3fe96d640e92da5a6624f31f8c7a5b08f8e3ce8e5e4035b4f3008bea41190363fe92da5a742b30ce8c7e3208c7a2e08b5e5b696ca2a3a24e59b82b2485922a8a490ae0e5838e08287461d782c20379b4e544869e0ca42b33208c7a5b68c022fa88465b4a69e2ea95123c982b1893cc8231e96da31f96ca2a38b822d7971243aa29242a921608280de21196d29ad8baa89395119adcc8231e96da31f96ca2a38c022faa69f3238c2e3fe96dd211cb9a2114187165842e31f8c063008c8231e8bea2d781865b696ca5a18a8e1e987a219d869e1a8881a59b9d6a0b3a69e5b44187165842e3018c022df8c7a2d7818659f87a69acc6a23dc418707c8596166842e10f840631f8c063008b7e31e8b8259a881a21087a259e93265958a8e1c3871619e846a01681560618aea65366af19d87a559ad66a9ab90365a066af3008bea3fe566b31f8c063008bea2d787a619d869e1a88ffe75a90365b1966a5b38a8e0b3a69f2e688464528399451c42e16685969a9513f9a28596166a67210b913e08d91469a7a6a73218c7a56d8c8256f8c022fa90363fe95b99a7cc7e3008c8231e8bea06e96ca5b090363fe96c595ccc7e32195a206e9679451c5961668c8231e9452512a6a6411943944fe68a0528596166a67214fa69e225a6ae07ca57218d8cba3748dd6451913e6f29c428caa2da8a785126a2874617a9bed9abe6729a2a69e165859a10b8c7e31ea6a607f81f61f0a6ab0698ae99a9c896052853e3018c0295c863695f8cba3748dd645194366f2a32a1d1a29e99ee67a6fb66a3514944a40d944d9a7cc7a2e08c862d781920fca69b0aa83299a2e68a99f66971b596699a2c42e31f8c7a069819205fa68a9a4caea6b2668f48091219a2cc7e321a68207f820264998c29a1c0b607b668331f8c7a512944229d943d99fc5721609a9d99edc4217a9a8999dc14a95ce57218d6673166858267d8eba674666f8f48519999e6666e39afa12b9a1599acbd63de66679999b2612d9a11999c4a61309a39998c9828c0657395c851960eca9e60e665f29e8a8260f583b2a28aaa60e665b3778e41994cbba3148f165934b372628d4202189250accbd60aca2229948b35944cb9e944426f34e8d4a3da416709b8166016665736e8f75994cf4a0b78f760caa64f0218d4226289217d5cdea35485763925f4f7d59ee23ac9f4d992c3da23460330ab8b2d72ae0327f29f721269ca980ce03212084b27316033747848680c66473148c5a8c25f633538d563fc5cb772d84ae12584c67245cb77d884ba1229cb57d8df627266643990a0b27f78542843664399085461569f91990dfb2153a08198fc94a23f663b1b2a63709c868d98cc23e2ba662f12284967e8662b3e4918d989ca162ba61230c58131840c042011a3597e9dfa68409ff21589fd1840c55a157a1997e9dfa6848856684066233548445987c652233661b8b68515985e6161d7874282c66178658752831661308690ae48a43af0f383ad983d712958cb9a958660b2af8c99981c2fe08666031549df97d8c4a27d865ff28fa5fb2f68c8d97dc8063fc65f3409902a3d5a2c197bcc5659365eb2fd8bfa1e865e71198d99274c9d201665e337989d5977c08a0248b2d0b8cd3a13f41cb8d69029071c33e07282e207183b1976e2c28dbd022) (ReplayFast.packedGroup 6 0x31e8add1d8c0de31f8b7a31e8b5e25289a22858aea07c824608a80fe0299915051c53e373807634d8e060518e9a1d8414714f8ea64198a160668c7e3219aca63d8dd68a8851a65381469a1506731f8c7a3218ea62b79aca63d8dd68a8851a6538146388c21e9a14763373894a24088fe2bd8c323198e22375a2a2145851a0048152053a24e3a989f247491961d8875a6ea99421799a69388d8c26b4899647e4dcf4198dd66b04cb701780922878d4e8d3892232d8e9a373405f106805e1074dcf3538092287892259e8dd68d390f6440a2da42f851a0018dce0ae8e2132dce9a59e8dd60198cb68f4841932dc066106910244190be4248e9a32d967b6b4897e47ecea66b24cb72528b0a1468cb600480fe08082ba66a897e66850676b09bb28a8851a886994a0049bde89385e669c4dcf0248a1e8d389222c28cb6630898a6b44cb7146801a0a4405f34c8d1e34d8cb632c8d0e0178006002806601b8dce146912e45490666ec999a70386a66d6875219b50672878922388906670ea64e6434e23629898a66a4dcf6b0997a6ba8a1e2c991f9190ce2270a4597373856a1628dce66c90f68b6859614f86425b1967a900976665185ca6fc576717185c2658567b59e95dd5b1daba1719ae159ec53e052851a374859299e464366c90f68b6a32e14f8642375a2a2146801289395df57785c216d991d577d94616e9a6d373c596162818614f9b0a57785a26a78dce43da32e8b6967a6cd85ea17c9a5a900992d59ecdd68a8851a64b8012179a24e69655df1659b0a162853e15f9b2e34a841e43da32e17685ce177992e6969b36167c0ae89345973018c02206a57a167856a165530702b8449165c59e162853e15f9b2e34a841e43da32e1659a5a4c186da6be5307430844a35b80ae6cd85e264b514731f8c8232195dd165c57e6cb815e1038c7e3208c8617585d26cd992e1659306117967a45195df5b1961e20e95dd5b1cc7e320883e20d979d451cc8228c9b1e451883e20d81ba674824651c51472068c823218e5e57a881e451567b3208c8659e900a57e567b32099d259e96c606e946621094855b1cc7e32097d2210976559ec2463a29b1d4c1cc7e5b1930695c967a50d8a3267482466c753076c08c7e32087426bc867a4c1883e5b2933e06e805a06394514c1cc864c1a5d15b1c4763608e826c9559f20f959d165db2e6c08c7e3008c822fa803e11a846216587426bc868e3b79b3e3ff8fd65b78e5e5b145973208c8656885965a1459f162818614f859e6c085a26a7874637390f68cba2da8869b36145851232e8012052845264b85ee6964dcf0fd8b7a2df8b822d78422106a26e89f806e6cf8a1e4199981167c58a373859d66cc3f614f8422106841e019806e3478d3234aa68a1648e21373c53e3208c8618e863e1908dce43d841e34aa6721d195af59c95a2507c8325a14e2364099b27129c062c98b35373cdd68cba2da8a8a21a146994200485ba8939a69190c64214f8c7e31e9ab21649ada34a8dce107910a4948fce38889da3a2a691167c58a14f941e56b859e6b48d1e10790f68cb85ca64985be59a9a51986c0ae114459f14fa61a06ba40216f85921678dd26a2661b9868592172995d9a2c59270a66731649bc9986c53e3818dd216f85ca16755af14f9ae270c9bd21648d1e1d19c421078dd2986541f162853e56b9ae26f485921d19c423748d2a507661b98690f556bc53e31f8c8235d95ba39f85be1728dca1679ada694992634a80ae10790f68cb844a1b69aa9167c59e657994234a8746507c5168f4841d167c14a900851a6a2912e34aa2aa107458b0618c0630095ae682859e5079a4a99c9a1218e858a19085c61729a1e1e89a26646874695c943599cd5ba183a6ad56ecd7631f8c823778e7d507da0a31f8c063008c8256e9a265079a1218e858a68787a21d196863979679507ce5a31f8c86183860217e8156032941e07b55bb14f9a0a56e8ea268455bb16d95ba35b9a01893cd6e114459f064818668ea69e167818631e8c8699c459f89395ae0618c7e3208c7a9a2a6a61678e069ad96da5b294522a3a6aa68d66b718ea6af20285a19a9da3a9a7c63e9a7668b0619a3a1909a123aca68a167624f0619a3a56ba24e69085929a7cec66844e2f38b8d099a2c3ee66f459f061859e69066730fc99bd167c592684859e6878c7e31e8b823218b5e68588ae067819205f81a699c95a65a6969250e968e29d81ba66f9a3664683f20da8ae207b811e0ca66736849a1e68588ae68e8c7e31e8c8613e850a11881ee64699be0fc831604b86ca2b88d4a68d892207fa67268a668305581ed99cc94e522624f68e8e06893880a687624f682853e3018c021ea85a218e863e99c87a2689a24e1d1967199cc5c656e8d66692624f1ea9a0a3018c0232187a2689874620c95a156ec5b617185c26809a4a646a29e8c5a2a156bc18615f856a6909a1214b95ae56e567706483f156ec57e68e856a56e9a1159ac0ae597cd6a11455bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4923e6bc85ce17a992e6a79b361efc7be1d497ba40d97c1400cc8232198fa6c09b0a6be9b26224849e13286ce69698ca17985ce17a86ea0c5992e6a79b366bc900266058fb3208c8663e83165af88921b3a57217985ce17a86ea6f8998e1309bc26d99ad266a9002655598f6dd998e64e9aaa6d19003099a2a21d49002198657395c9a621259b8d95cc48e1309a815afdb7a1309be544fc80a3018c022df8b5e14987a65af86a23dd8c022028c0614987a65af869e1a8844210fa6721a08686104805e11e8bea1668ffe0e1817e064967644fa68a95c805a3428d7698c668b3388cf6016811e3715bb36ec99d195ccc8231e93be4ed90364e956bf300880a30185261e9868610496be1cf805e11e853e2df8b5e99985a2712a57234ea68a360847600980463428dca3dc8f268d3967668a99be34d80768f090f68b685166a784aa630668b388a68911cccea11c80599a2d5ba98c85fe99ecd8211d6673300880a30185261e98b7e2d798a659da6b295c663302f80b617f6573300880a30185261e996be017847a2df8b822d7a6667128d8211d80be0ca86a63dc4cb72028c06300881a95e880a32d997a2068b7e2e0a5721c5870e102846a19e819e974c17e01665733208c864da93be20f931189fd60a23e95fd68acb7a2df8b822d79a2a89f84a66e063d350a882252162fb06e991565ecc82321997a8be91fa165c59658562fb65e8c8232195da5e1a26f20f975d886e2a244ba2aa4815c4b7109afa68484826965c437109a021299a61710c48e11f9a1570eda6e63a9c173609c0f02f8475701cdd21465973663848e65c5be370c84c26e65bdb8be87c51efe2a244c918a1ef87461d49b0a1ba9af16ecd9c212399d56e8cb7e2e087156a5dba21239a9563edbda6ec98f96f6c4c612f9b8d6dbd0323208c7a4139b6d6ecc4c213198dd59dcc7a3219675455cc0630091556dbd04a60c5b5b6d69bda3f19bc96badaea1238fce6e55b5b3f38fca7125aeb3f39b2d6b6c63e2335ac32fa8b5e1a786a275a5a7b8f3859d32dccb66c0889a6be59b33978a8a67e825a70759a311984f9666ced63bd597b321997a575c83220b8826575597b3208c8665e977220895e965ecc82321881e20a95f9652d1823f287c5643c8b222d9af9640cc7a32182aa0fc58f714987a562ed9de22c99d5629d9de67488ae675589f0118d095b1db7622e9b0156bcc8232195ae3208c865b195a65d9c83e5a856c73208c86208967b20995bd48fcb7e3208b823218892179871147ec84220e95ed465cc8231e96d640e96d9419d69e4129699190c0aa893459720d97c1162c89216d87110acc6da430405f202805d061c14a146414741590424139895017c1861628596017864214f806610690f68cba2da43e91420ac857e051476302a8455051c76218d88b6051476307d87621788eba710476341999610acc0de18383f614f85a247e919648f95ba13f82b237795ba31f8c8231e8e7e35887624838eca69e8a1667082462ba42b356e80de31f8b7a31e8b5e5b182b2066822208a89ae67b983a99796c10acc2b259e56c707c820259ecc8631f815607b80a23778c8231e8e7e358845269e8a16970523f31f8c8231e8c866f49a8e02a844a11486ce32e85161cf87466fc8892225863607c82025d9519731f8c86465815603281ee07c85ee17986366f4889e6fc51973208c864659bd265881f648f86361cf87521d188966db9bf21ba889147edab26b895ba6b4920e69485ea17b9aba649889e07d8635190c05e165860e162818619085a214f967a6b8990647e853e38899629009a8e01e8c7e31e96c670c8eca5d9e62670756c702f84e204e899670781fe0ac4e2331f8c86388567b31f8c8656e967a6b498fa5b18e2265556c756ea4024659a8159ecd1e10790f68b6967a63098e65b1989e900923e62e874617a98e95b1cc7a3b2800e285822a970567b31f8c8646596c659e8e230558e215b1cc7e31e8a1698c567b3b29aca653a40269e51973778c7e3208d8e39f464315f805e165858a14f919619090f68cb906664191fb08d99f9465c53e31f8c7a19090f68cb90666419c423ac8ebe70c9c1e2658aed419cc7e3208df61758e7e1788d6235d87623ac995e9869a891d8da829869955051cc7e3209bca6f48eb237d8e7e35d9bc1017c596162805e15f81461d88e8e41999011d8c7623a39901190c3f6108841a107a26e01b8d1e34a86411d8c23e1d8506731f8c7a3a38e9a1d88aee2659c29373c36a1ae4cb722788a66dd414715f81461d8cea63a39c15051c53e019841a441909215f814625281a61d881f208a80fe3a380a6657476331f8c7a2ba41470699065017c58a165860e061853e168805e43d91068cba2da46d909232d8dce34d80760518762465895247e8a1641951fb6b29bba375a2a2886851a6539be2004a24e1799a79465cc7e32188fe276906646581f207d8202653815607b80a2032a24e69e519703f8ea60049aca3758519419cc7e) (ReplayFast.packedGroup 6 0x1699ae151fc64e2068c7e31e883e210947e5f2976a39781ba6e885be16e9961162c81a0178c7e3018c023208c7a14387a2655858a193959e1d1966266c97e251f97ca5c0884206e976a660991966ccc06300881a14387a256787462df8c822d7903e412a3f65f959ab40f9709665c54e15599be56b99f5663cc7e31ea625660c5ba6e856633208c7a32195fa40f95f5567d662650858a1938c7e3208c7a6dd959e595a5c6639cb7e3208b5e63981ba412a3f653758e731f8b7e3208b5e412a3f662156572df8c8231e8c862d7962a57bd04a8fd962d567cc06300881a14387a2655959e16f900a6f455b331f8c8639795b1567c81a0178c866e89a6a1b695ee5679655598cc06300881a14387a2655805e31f8c8217285ba6f49ba269a9b761b695ee59b8e5e59855ef126848212798e668796026f0458b3018c02206850e1e88b7e2e0997a1c5805e0c5836e3018c02206850e1e8995616f85ba64695ee1d19bd2162900a65ccc7e3208c86585981e06e94a1162cc7e3209972162981d65ccc7e321883e397960557bcc7e3208c7a32197c257b97ba5ec81ba66c9475646d942153855664695ae65759572068b7e2e086468f1997964bc8c667e58bb13a8445162ca32677825a6ee4317162831662e589f16987a10c5c58a6278315643c5ea14158fb104840e1e9589f090989e0178896196458b1f7858962cce02342520f0fe920d19be3ce109457b15e866d5afd6be1e758a708ea455400c0be04c46971509a1d162c6961629002192989e62e5197677991667099ca46599bd627c8962df8c7a2e08c862d799020fc832a13c8f79465c54e90050031a58315162c69616283151badbca6c0855e687458b225900216286ea1a5919601788963008bea3fd86a662c8c062fa83851bac89640086962df8b5e63e98a616285b61ba989e1a88f751bad002225869663e98a6162881a017a2e61ba58fb1a58316225805e62cc242196589f62798b268e84826a058b312784b6680589f6989b8e1229a15400c69640054e75399bee4929aba1539a2656bc08e98854e715585666ae9a26057853a0238cd21114ee73b999bd32dccb61094ee7674854267246972df8b5e3b9837267583721a5889622e99e216299d11bacc8232199e266f99d622484821ba99c11a5c8962df8b82206997a1c5870e117869656b989e53987260dc99d5627cb822d783720c954e732094e620c882255454e73208c86539882653d56c73208c862fa8b5e8ff87e22245197320919641190525b756bf16a87a559dc33a903560335184ee4c3c082111523f1389c15162cb7e3208b82321858944fd0b642250034009baa22c9b79400c8a222a9b7532dd09244147bf3388e4914ac4f2196405f017863e14a847214a805e18f9b6e3208c7a4109056625452b017880a3008bea14a467b66f99c212099d514ac5923fe44736db8c8231e982e40f9835047c52e14a84726278475017cb7e2d78f7a32d84060478b7e2d7805e11e8c022ff9002216867a36085ce17a8476011859a38089863dc467b1ef9a5a04790022169afa32d8b7e2d78f721a89af21b5805e202867a047a3f63008c0695f859a99f9aea1d4976d1efccb616687bd08ccc7e31e899608c8aed1efc05e3ae87bd400c11e20288cd32dc11e202805e11ea6667128d8232d80be4b6847532dccb64009a1212c98c9400c4be12998b132ddafa68584aa6374ae326581391efdb961239a8919ec47a6c09b7613084be1239bc26399c1669a411f44f8c863208cb62b89b0a224880a6c0811e629805e14f8c7a19e9c4a17385e617a86ea6a7992e6cd87be6bc4ae344f8cb6017900219e8ae1400cc82321889248f96bd19ec80a04798a632d900219e99e1400c11e6ec805d19ecb7e2d7846e17385ea3dc84063008bfe19e89861668e012b8c80a44f8cb6017a666712923e2b885ce17985ea1ba85a21af8d4a3c9930e1ae808a8d3900268a530f3a89a49400c4a634d80766dd9aaa64e9b461d4a35d2b8db7a1299a25047c11e59d467b3208c7a2d79955047c80a047831764396c5047c05e32d913e14f880a400923e2e08b5e19ea69a3218c7e5818c7a58393124c38c062fa8b5e0c582e608d942601e81a62a3a5d299396020478b2e2b8a27e6ff523f11e8c82321889263e9b0919ec53e017880a32d913e400847a3208c8648f867a22498fb6de848e12f9c3919ec05e2df8b8265c841219e98fa6de871612984be11a9a2663a843e6b086a21a7a5d22cd939e6fd99962c39bdd65ccb822d7a69a2e08b7e1c4846a102880a3018c8231e8b5e0c586ba0b9843e97499574ef93a640da3fe4ed58fb0178b822d786ea7109ac21a8869e6a5832a65c8b366608b0e6558e2263e59836e0848e69c595731f981206e823652558fb647848e64e523f14f805e2028cb644f900231f8c822e08c862d79b026c2889248f86ea7129ac21a8869e6cf832a6608b366c48b0e60482365258e2206e992d48fcc863209b0a2248b7e31e8b82)) (q (ReplayFast.packedGroup 6 0x3d08c824fc80362bf805623b804607c8b321fd95de194933204c862e57b93c22f38b920bd88626b653c34cc93c23718da218f9cf5194cf421948dc204d95ee21aa61d194cf7a2f3813619495ef1138e4638487b274f465310b865214255df03a80e64f093324f8cbce95053cf23aa6523c693e231888124a38ff63fc93723e493fa41093a60f183e20f68f6e4c592be4bd82c25158ba243890e689590d24f395ee09f830203780ea57755ef00d80561b086ca1a3844613a92d94f3c81223aa6524f88f1a38f93ce57b827e16686c957bcc322e888ea2c5830223e80de577c0e64f0a47e4cc48c334288c24e9904241393fa71b93f1567cf1a8f948c3342959e57795ee23095b157bc05623496064fe90324fc863e57b560721588621a355ef23480563c68ff23928c5a1f8885a1a355df342959e56c88c218f864621a91a24fe8f1a40c93f1571cf1a1af85863fc55b31fd88d1567cd0a23788da21a93fa40c88064fc54e74e488fa4e75257057925551fe65a3908de2407546f2b383e6329546b30f8b2d510cb26249519721f9645455cdae930514735d8dee342431711c8232237831608c84722fac3da23743170178bea0c58b7e2d797221134c672498a252fac47208c867a1a58a371d388cd1a5ca361a59ab21569a091a5c5461a54a376c09a121539a9d1d3c84e49246eb009803a06a467b1ba867a15685666cb467b6848562690458b1899439097c092353a34d08cc232193847108cc58a08c85c616d83160178c860979a8e19e9b9a58699fa23195a519ec232171825e64b8c65097c58a08c85aa097805e19e88c631f8c7a1d38a3519ecc860c58c66017858a19e8c022fa808e1118d523568ffe6d69611319c05e08c85aa170858a0c5836e319867a0978c7e3008c7a2fa914606e981602384463548d5a3ff90366065147097823231e831652690365b1949d19ec23217085aa16d8472231919608c847223185b619e4c676469925162c64611c423308c84730c58c022faa3a611c423309782320178c7e32186463199b7a451858a69b85be1699bf24558e5e57151470a995b245585b26fc4c67191864e08c825e0178c6645585b216b85a66fc994669b914631f8c7a51081ba40f96c1510ce5e51051576ea8c0630087a25394c67191805e0a98c66451c58a6de4c6731f8c7a69b85be6fc8a37397903e5ce425f08c805e3018c023208c7a097864e1918a366ea9b7a31991461e894e60a9975616298e657751476de8646193805e3208c7a16b85a66519a6e639858a5b64c676ea8c063008c8232195be574858a539989e69b4a370978646193805e31f8c8223185aa170965628d992664694628be974128dc05e3208c7a63997561d3d9de66599c91d2c1ba56f458b12784821269be6689960263a425f08c8316097858a16a994665c8242678458b097805e0c5836e1d29972649858a646474b3208c7e6078c7a28d9831162cc8231f981e31e983219294a265c8a8e650994e155998e657425f01783160db82323018c023208bea17085ae6ae9baa1e8854e5f09a261d487b26d498361a88ff508cc3163018c022df8b82206858a08c825e1d2874e16b87a21c599791d3c316320823231f825e6078c7a60c8c86585858a183805e2fa8b5e1d38c6645194a22a396626539902057821242a9222211982a9778b2e28381a9451cc660909915319c31608c825e3208c7e6078c7a60c997228dca8a090824a67b474f0c5858a08c825e649997209099c91d2cc8231f981e16f85ba16999266b8997228c99ca0969ac9097c58a0978232206831631f8c063008c861d296061d3997a57687a216c853228d94ea319864a56987223979b99319cc8631e83f251f4a370aa8c8631e83165838c7e581860e0178b822d7832a0c980de093942601e8a8e08681aa42a9222211960a3c9a2211d3c81a6e8474b08c881a0c58b7e2e087162068c06300997a1e885b216b8c7a210977e31f977a3978a8a67e996270781ba096946908cd46e40f8231097c5be169900a6b84233455946e193858a0178c7e3198c823218b5e08c85be16e85a66ac989a6b8992663995fa58795d21d2874e1ec8a3628c962e0979622309906a486884508cc64e2068c826e895ee45194722a3959e1918c8216b9aca6aa9a521b6966e126849e63082326b45473521883651c56638be85ae672514731f8c8245197d1455d46e598915657bcb7e3208c862d795ed455d6623018c0220687a216985ae455946e193959f2df8c822d7959e412a3f65ea559f639959d598d03e51b561b12684821279906692960270c547f67586da670546f193858a2068c7e3018c0231e8c8651f91561e885b216b85a6598946e58695e23979a8e1b69b9951bcc7e31e88425e5946e39781ba658566331f8c8231e8c8658a94da62097a606e959f64786da64e547f193881a31f8c8231e8c8651f962a536a59262097a606e9ba216e85a6649547f2068c7e31e8c8651f95f6586883a39795e26e885be) (ReplayFast.packedGroup 3 0x371a306233412b4f988564de8c823d08afe01588ee0118b928f58ef2581931e582812a0bd886256c412b3098b9a57b935a5c490e28a4a2564858b1a323827e2aa8ab60c793c604a92c5582d31e0af93e6215937a3208f42015804658282f621883e240a92c63968ab6211921639ea2928ea96fa4f6560b0fb95ee4b1935a2ada60d581c86e0f195b157bcbd62bf88ee3d282de2e448c39588391194cd0a19488c1577cc624dc53cf0bb87154f0c56e39253733e7834a30846534f393f241390324e993fa0f693a619483c64c546534e986520f892bd194c38a4bd93a62159372))) (q (q (ReplayFast.packedGroup 2 0x13aa2e54decf1a1fe8c623fd8c024a393820ce8f1a3db87fa21192168a497124d8a3fe57b8bce4c08dc6953a40d4d6cab62a792ce06593d12c6c8ea994412b4ed94063d087724f9812a2da8bce4f18aaa2c6a2ca4c74b1b215937a3d08846485886a8a4902a5c4935a1c3871611785be) (ReplayFast.packedGroup 1 0x4a885e71b93bd217cd0a2c6a56a21793e94d6cbd68ff51a313a91a1217cf1a3db87fa4a3935a4de932297383c6217a63623786be57193d3)) (ReplayFast.packedGroup 0 0x4acd0a194904a415903e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,27952979976),(8,7154040715702963204),(23,114349),(53,26757124263),(71,586198478027804544332276868),(73,3500503712831706249),(74,8530729333014690),(79,13766483845257),(80,19662509981209),(81,34157477953),(89,3500503850672786564),(91,4511425704497862283),(97,20492642702863),(113,6838846671109777),(114,4602061611485199522),(115,7330465535299719),(118,6836922119429764),(120,1792762621682012202116),(140,58554545),(151,62236869),(155,33079806680),(158,12252775786643),(166,6836921314907270),(169,23129511976),(172,10351223251423271),(184,4277481785309874312),(185,24602290323),(193,1749476389053805076),(197,58554532),(199,21515020424),(200,1021823418447585646022788),(204,196383),(211,23932512403),(214,6838640511356036),(219,25814925356),(227,19657937923086),(228,19662099985430),(229,19662099985422),(230,19662099983374),(231,10066995192540174),(234,21516594318),(235,6803661894791830),(236,13078217176206),(237,13078217174158),(238,13078081645710),(256,21035958691349),(262,20072003291652),(263,20079520534565),(264,10278584209918498),(265,20079519484420),(266,34291150495),(273,15691170269828),(274,20210784423430),(275,7470928281763884),(276,20217226874374),(277,10351222039006726),(278,16317984118956),(284,58556604),(285,15829951401606),(324,20486200251914),(325,20492646373419),(326,20492642702858),(327,10492234943190538),(328,20492646372874),(330,8211176637931657),(334,16105367230090),(350,20150122735122),(354,3464685392538917416),(355,8142874722520726),(357,2346201817042747686455),(359,20218434833935),(400,20218434833929),(408,21035958691346),(409,21043475934259),(410,21043474884114),(411,20285677914628),(412,10774259678340626),(414,8318861535430701),(415,33618519735),(419,16655125669522),(421,7859057904404525),(439,1750639122732821512),(442,27425579143),(446,8918857877403836),(449,25549431974),(450,4511425704499190426),(466,2345768484110763827727),(467,31860293291),(472,10351222039006729),(476,126165),(477,130773),(478,30254932128),(479,164639),(480,66437792),(485,13081982624938),(486,34022746332),(495,16317580155052),(496,14315832778760),(504,66435259),(506,17411578092186),(529,47270111824),(533,66945723),(541,115393),(560,1750392832935080982),(565,13288409751697),(575,11406618723912196),(576,11406619797654020),(577,11406619798702596),(580,2254780437729713164972),(582,15696548434117),(583,14595962014340),(584,15695473642116),(585,15696547383940),(586,8918513877615778),(599,813190783305485945876),(602,4902736579635454472),(609,16867739141282),(611,4439755275993715350),(617,15970888681608),(620,5522757997423781415),(624,7335595107140011018),(628,3736136272356904068),(629,16108059989642),(653,16312469381291),(654,11757088458443790),(655,11759150178276366),(656,11759150178274318),(662,16383207118022),(663,14321487285390),(664,16383207117966),(665,16383207115918),(666,16383071587470),(696,4204719950711295108),(708,11970670340647492),(709,11969020535539732),(714,66431641),(715,15147331848340),(716,213),(717,31328406153),(718,16797136160916),(725,7588219999861902358),(761,7786519121491432474),(762,25953394841),(787,32805067465),(793,1116585389422719347036292),(803,24202299093072),(804,7050432593597062),(806,30256771280),(807,15491466895520),(808,30256771232),(809,30256767136),(810,30255718560),(813,18224093612548),(817,14868010840724),(818,34291176167),(869,174873),(883,25279678625),(904,58531465),(907,2236333553466789681826),(915,33885100204),(917,115353),(953,7858232463802413),(955,17212950832818),(973,30256763552),(980,8319690472528580),(987,125160),(991,208757),(1018,15487155647124),(1020,34021169340),(1024,5922471102452356),(1027,13449173917031486),(1031,34291182830),(1032,34291182782),(1033,34291178686),(1034,34290130110),(1035,17557085609150),(1046,7009925527627107332),(1047,17349448419500),(1048,548755403131451269744648),(1049,8881880743051304),(1050,7516303143849202714),(1051,960818955081270700040),(1052,22349559670835),(1053,7298155903778819076),(1054,207637),(1055,16867604926632),(1056,15240887951174664),(1060,207625),(1062,207631),(1065,144145),(1066,217873),(1067,221969),(1069,201493),(1070,203541),(1071,204565),(1072,20217230544935),(1075,2125489690049353958554),(1076,215833),(1078,199475),(1079,491939214894153164399112),(1083,19662509981206),(1084,221983),(1086,201509),(1087,195359),(1091,115360),(1093,166693),(1097,6836921315431556),(1098,8988677133927586),(1103,142089),(1105,4530145099213014178),(1106,181023),(1107,21515021460),(1108,203571),(1109,8530729726726818),(1112,215863),(1115,50691248),(1116,204601),(1118,211771),(1119,213819),(1122,204605),(1123,34022742204),(1124,17418834510523),(1125,66972859),(1126,13081982627498),(1127,164633),(1128,1154410581414558578068130),(1130,201541),(1131,203589),(1133,207685),(1134,208709),(1135,17005708940430),(1136,215881),(1137,217929),(1139,213837),(1141,174925),(1142,201589),(1144,59087561),(1146,217935),(1149,8671805038224022),(1150,3465319681768848951),(1151,7642403933415576602),(1152,208745),(1153,20080728492565),(1154,20493049026603),(1155,39487557129),(1156,8174062585270823),(1161,16317849112744),(1163,16455825723560),(1164,7155734524663464994),(1167,31320526473),(1168,185097),(1169,10492233063878159),(1170,62223531),(1171,160563),(1172,208749),(1173,31455797931),(1175,217969),(1176,59093137),(1178,24202299085329),(1179,204661),(1180,191301),(1182,6836920777249926),(1183,28103232149),(1184,25953400496),(1185,6838365632402564),(1186,14041896525444),(1187,66447547),(1188,4439367835568378503),(1189,1750639122602799633),(1190,47394352671),(1205,4602343361617167522),(1206,25953398448),(1217,20210784423439),(1219,15691170269833),(1232,30655221957),(1233,171807),(1238,66416281),(1244,8916931445363899),(1264,8354807197819563),(1267,16930540702879),(1268,31319218341),(1272,64590505),(1287,2346093090933624557599),(1291,17005177570466),(1292,2327321528790430001673),(1296,8635866097724036),(1301,19670831480345),(1306,15490929232020),(1307,30256766609),(1308,2346093588952129486352),(1311,8989365270595788),(1322,14183645126737),(1337,3826243522003241536),(1342,59091616),(1349,4241209039393228961),(1350,16455824414892),(1351,27295045803),(1352,7895891002307116),(1382,17418834507931),(1383,66450620),(1387,31854776485),(1388,50691232),(1390,32140284639),(1392,8989433856361634),(1397,6556821393015359),(1399,17415879103675),(1403,29847547545),(1408,31317904009),(1420,16042292236455),(1421,16797808044692),(1422,27836912273),(1423,66431636),(1424,17419646124732),(1425,34290105531),(1426,8812821709165722),(1427,16797136956100),(1428,129768),(1431,20217629527558),(1434,20217629527567),(1437,19662107328025),(1438,2345768479916733255710),(1455,8809037429301914),(1464,4566490142583902882),(1465,7895689151745680),(1466,64080553),(1470,3085762254072306215953),(1471,8948670687107096),(1475,19662107340319),(1476,38401764895),(1477,42021512),(1478,30657321157),(1479,4565468900026840748),(1481,3898583486015310984),(1484,4583867022570983468),(1489,50691241),(1491,8951422150551596),(1497,2346201177255962234911),(1550,14183645102673),(1577,12185939816585),(1580,605607921918219961953244322),(1582,8213650539104900),(1596,17557487731388),(1597,8809037429299866),(1598,17205151221402),(1603,8425033529643656),(1618,26678876468268),(1635,31868166800),(1638,25580319066163),(1640,15973969121956),(1642,8949635444143148),(1694,20149715357199),(1718,25953925293),(1747,55323175504),(1782,20563782562860),(1793,20493045356042),(1795,15829951401609),(1819,130813),(1833,14311925762056),(1834,8174203805159465),(1837,6203878968185385),(1840,16455825725612),(1843,2199347737119679861256),(1848,16040145817797),(1852,66450676),(1855,34289608370),(1858,6697146816691261),(1877,17349179200172),(1879,19662509993503),(1881,24202299088921),(1882,16797136956052),(2003,8390129538383982),(2005,31863166629),(2008,34017217212),(2025,4258096021861596205),(2060,15147331848345),(2112,17556679805063),(2120,3032093892064644228),(2140,14319201853505),(2180,8390120394246725),(2181,10280714513697284),(2182,2003436360548231695),(2183,17209723298955),(2184,16796599294612),(2185,3085761198471752987662),(2186,25543392918),(2187,8319479993639484),(2188,4566173758381447842),(2189,4566173758384342178),(2190,62246545),(2191,10103969626205192),(2192,66976446),(2193,34288008379),(2194,27836912270),(2195,20218434833926),(2196,16383070510219),(2197,213845),(2198,13353362459780),(2199,13833189533832),(2200,8425243860378778),(2201,12674428250394664),(2202,30255718605),(2203,1774244521490580794399),(2204,8847113526539938),(2205,1088250721305268557792410),(2206,2347050046295766572186),(2208,59095200),(2209,25549431977),(2210,15491462938769),(2211,60928199),(2212,211743),(2213,30252831392),(2214,147217),(2215,10351220562611727),(2216,20493313791503),(2217,8600958752098440),(2218,203557),(2219,26486067365),(2220,32805857940),(2221,32805065364),(2222,16934166425254),(2223,8670639496203414),(2224,8989294401258658),(2225,201515),(2227,201523),(2228,8988945819975318),(2229,5047132827281795089),(2230,199467),(2231,64073911),(2232,32928518309),(2233,31317905573),(2234,28506688165),(2235,16455287541928),(2236,17418840553660),(2237,5047132831443332113),(2239,8918926050808482),(2240,27432946341),(2242,15696548432516),(2243,25550483110),(2244,32929829029),(2245,153383),(2246,4439367835568381575),(2247,8354875116201114),(2248,2328567203056293877914),(2249,34291969262),(2250,203559),(2251,199463),(2252,30646816933),(2253,33999107220),(2254,20151466490412),(2255,20574709896),(2256,191253),(2257,1145809835097247196164),(2258,22280833894933),(2260,10351841726713381),(2261,33999107225),(2262,8989020060222626),(2264,5840788570236004868),(2265,34006188185),(2266,26671762928684),(2267,8989225404431522),(2268,60911257),(2269,17349162915493),(2270,14041896522889),(2271,8811378329093786),(2272,3627909143811658884),(2273,66974910),(2274,8809175004832915),(2275,59091664),(2276,125079),(2277,6561611423455139883),(2278,17486886589134),(2279,17419646114492),(2280,8881877515522064),(2281,34022734012),(2282,211791),(2283,11979542804607061),(2284,12673602937704487),(2285,4511425704498662042),(2286,8178677569393288),(2287,8812409389685402),(2288,20079520532996),(2289,16930540704406),(2290,1206513730503195102030862),(2291,151333),(2292,2346092744527199895056),(2293,66971864),(2294,8671259586045078),(2295,21465053548568),(2296,5912387943879447048),(2297,34022746300),(2298,12117353762951),(2299,60928183),(2300,33081627305),(2301,66448600),(2302,16039071025796),(2303,66433207),(2304,1551072688359951),(2305,8918925657080994),(2306,10981861083336728),(2307,19662099985433),(2308,21516454481445),(2309,890966472239684473943793712),(2310,8319001532142788),(2311,14311925774344),(2312,16248049867460),(2313,16042560671909),(2314,49888921),(2315,4402949244878872597),(2316,1750639676395390996),(2317,2273154701721233337481),(2318,5916926727877330952),(2319,13353360106118),(2320,7367300252774537),(2321,11565311005318),(2322,7047339143139972),(2323,30256767177),(2324,34009875618),(2326,4422058708291650722),(2327,10351428197436934),(2328,34291965118),(2329,10315903189158404),(2330,11757088457373198),(2331,59089056),(2332,16383207119558),(2333,16863704746628),(2334,181071),(2336,6836922120737924),(2337,115345),(2338,3418735990021128),(2339,66437840),(2340,17350253728940),(2341,14595962014345),(2342,2337916746663771863202),(2343,14321487286926),(2344,7191378926837897),(2345,115408),(2346,9575657377636872),(2347,2309849960703174189188),(2348,8809175004820619),(2349,8353081678959748),(2350,12391577135651345),(2351,14595961211524),(2353,26749511816),(2354,66974958),(2355,66976494),(2356,520199608483262426000398),(2357,66965720),(2358,1894292686682090179716),(2359,10068167585707025),(2360,32939020485),(2361,7226149638313094),(2362,17002743804564),(2363,28507738309),(2364,33618519730),(2365,27017947281),(2366,22722979975),(2367,16383207118025),(2368,17556546616507),(2369,3608801210791957124),(2370,16864779538629),(2371,3811507764698901149210),(2372,4088820295309897),(2373,16313948932740),(2374,4602202692574348450),(2375,4602590065478170796),(2376,34018282172),(2377,13975077886396932),(2378,8988948915911842),(2379,10068163423644689),(2380,8812267649988250),(2381,11688645606021659),(2382,3500820990655270020),(2383,16038660954152),(2384,33074287273),(2385,4902734448390578702),(2386,25953925289),(2388,4367909821669803170),(2389,4422058708693517474),(2390,34291968193),(2391,4367733621030212258),(2393,129723),(2394,66976449),(2395,4602519352599741602),(2397,34290114241),(2398,8809175004830362),(2400,20486200251919),(2401,6128138514198729236),(2402,14321487285439),(2403,8213862748890262),(2405,4258024811272623653),(2406,8316453904472613),(2407,16730702321836),(2408,30252810385),(2409,13764334263945),(2410,17557085586079),(2411,17552642490527),(2412,13078217176209),(2413,34288015038),(2414,13081982624941),(2415,11759150178277902),(2416,8424486197076111),(2418,15143559839380),(2421,8847524773337796),(2422,8987851014896802),(2423,29584632453),(2424,16314218419850),(2425,8671741968485545),(2426,15212555105962),(2427,32805857988),(2428,8988400770710690),(2429,34021169345),(2430,24202298040395),(2431,3252647643033599254030),(2432,4257037724305607188),(2433,4902735067805395473),(2434,15491466895053),(2436,24268725297672),(2437,4186038427002631731),(2438,20217226874383),(2442,34291964092),(2443,3392910653373043239),(2444,16378902418055),(2445,16655125669525),(2446,4404040798633027236),(2447,11413562613336580),(2448,4185967233640484909),(2449,17416687291012),(2450,25953925273),(2451,31326309001),(2452,66431684),(2453,16937800544425),(2455,7895344989905487),(2456,14389802781321),(2458,64606361),(2459,20149045319178),(2461,978832084474884268047),(2462,16036109831814),(2464,14177456430726),(2465,7258857692533897),(2467,185127),(2469,2327574293319519064103),(2470,29031214216),(2472,4584539098923946000)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35473,get4 s35473 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35473 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ba25d6a3daaa6a3527b14c92791c2cc7e1c25ac32a3a4a9077c1de6b064ff2878ff193ac46e18164df46a9239930d2861c542e70a882e55bed6fa2d48a412edcbb60c064bb03a800d92cc9c62aea4fd91fcf4e3d5a236649647b216a549915c0ea0854a3b43aa29247a921697e8a3990cd01e4088e5a206a3fa0e58bde2f88c8e91e8a3d906cc2a92e564b342a272592640f2f78c8d889c1ba88963c743aa29247a921697f8e5a8f163fb43aa29247a921697f63c721a90296e8c8123cc82ba6e88ff1073c64a07343330cc839d8e0c35a92c80598d7c5527aa634f019a30f34a8425510c09a510541f3578925452c822507435745296750a7c29e0d555eb20c95e98c1c82220c97c58becf3258d62cb1248641229c89a2299ec97c4c89e7c462bb24d8a658a2c412103879589fdf628c2626f0328475894cd4e352964d855d1ee43c838d854cce2391612302d805967ec2c20b395390d5c35667e6093283a4ed821e29a0855c3370c83952c6c33a2c6606f34da3c180ccc4a809c7de0d28385803e21e275490b44a8b45217c90a2175fab2db8c217dec9ca14d8e0151ccad651c5f738ea96f97c3da1e1965da7210a26d1f9c7e60e159376e19af607f9935766c5726ba51df14fa4ad27ccaa647789f16fdcbc26fd5d6b37f89d5742c1b641650ff43f9711733c1ba0845cc72dc901d58dcbb258d5cb72f089362b189a1723c8ee8e05c4b2a68219477c21242b91dd710cf9e1e887ea14d8e49335cbb29778cd570ec17e4a149f32a98e1627c5c338a68211707c63a0db5a1318e9a11705c6260865a53946901d29fcc7629f4b473d6901d29fc9ba06e8a7e694838e2d19bff41a90e16fdcac63265bf326e8109684c45e6845bef41d911d6f9cc0a29a458f1638475586ccfe33d88f25865be3139a311503d50603b940d6f7c09e92f5bc342982156ecc61a7b753c335293c16eae63a1af5ba33158b3a8ad9afa4d05b9b3378cfa3925b97873a142156a015335cbb258da47651a4bdb0d88c2127dccd696749ef27b8bda27d5b8f6e3883e20d97a56e3d7e221097696e0c33a3e287696dec97e8fe5b770d28faa1e85b6f3b68fb551ccace275546751c883e21094656d9c0b604c5b536d49f0d6d6c59a3935b5377e82fe7235b4711a87156cfc56a6ba571b35597191bcc2c294b46ef1bc86ee2e45b2f3d690296c9c5923934b5f2d78c216c2cc82547815e3088fa614e5afb3528d4e2ce5af33358cf2390554b1ec9549655cc76655493f24f89ad6bac15e06a5a5b315a2b669649472518a696b4cf923fe420742a82056b0c1e6016578f24e8d995d8d762515978d6aecb668ae42e70d082e56aac6761e585721ae5a9f94da40d6a5d48606e97d16a3c6761e586ba057808e06a426b0cfa22a0ec815609a56e726a96e62695a8b0f697156a0c4da69cc0be04e5a6f2988a6a24d8af1698c46e8b05a5b8c08b392efc4061ae42af2ef82ad2edc2fe08249132ed89115dcc62a18c944d57ac82a2089771575d5d657a95f9694c9ba06e838e4d18a39692d0a60865a4318a86220a958f7205834a3e798f568ec8728c34b2f3128bb22cb5743574974206e946168adfb6270a085687c87e3ea9a1d689db2a7098e9a70f5a1f0d287e695e5a177719d9a1539da5684c42e13d5a0b682a0ca85587528665a0b682a0b61d0a091682c75e1d1a151063c8ee2bf8b9105ec17a063805940bc5be16d902d0c8cb6a0c85a0316a85a61c559fb1a0827b0b4827967de1067ea856684a59e32d68b760c959d72d9a4e9670c2da03659b3104840a1c45997841a11a2c39e2957ac82257a598326b89a2350a30965ec0b665cc07a04e59632178c562ef82ae355a5de248595f0d084121a38cfe896593b64e99362e454c32a98a9e29e94c1042caf630c9069041c1060008109655c33a943594f2218f5a0b7a3c5651c6ca1ae8ede1a35943077a25164bc53214981a90abc2ae8ac59272048ff9647caca927591b3129919299c1d639e8a65646cbb20ae9d690bacc32961426b0ba826a01655eb207882657a506f2e7906d4f0cdea4f0452b095852947ec82e47e59172a2a65d641c07e84849c3150a595239c8e627059031fe97c951bcc4a51b54433559441629c4da62958eb310a6090ebc2d60eb58e72f1a3d5108c3f610858c32e68c2690c589b312989951acbb251a49d32998a6225189d1627c33e0ef8385626c3e68a243530d48c863e78c5a3084b2f0ae8b2d227dd0a226889e7b158830f0833e96c57cb3c68ff15e5e0d684b854686d46570f886555c8cbba97b485f315885d5b1c8ea23ca419598cbb230f964d595c8f223b8ace0758a5d195c6561fcc7f2237562317188d1484d21273384a212e9f79586cfb6308560b31f9371581c4e611155c73078ff9484dd7281b8486803465372d86524849f7212a9cc54fac63e4b646df03986dd4f9cc1e73c47871e18c214deca9a944537331888f22bf93712c6c83e937485f2efa031194dcb673d9fb2121a025) (ReplayFast.packedGroup 6 0x6075053414883e208981d414d7b220c97d12c6cbe20f6884a4148b2a2c688464d795824159b4d4d7d7da41197b52c6c1ba2f88bd60f6921648aa2922d490ae206935e0ce97122c688220e397860af8f4a1c5845e5a8862e08580de9a6537f39797c1414c1ba2f883da4df884654f95824f586de575885e57a9046414989157ad82640d9829575e5ce40d90525ff558320f88222cc982954fd37e21181ba2f883da212953e2cc97da20c97b554fd3d61b7953e21797da5ed903a5f5553f5f1903697353d70e683962d0a40d4dfcbe20f692162d4935e208a57d4d7d2162d4881a48a90ae2f88bd60f6884a4d782de3d2870e3dc86a60ca80de6b0535f57a9da65f04be32ad8302322838a07c83f295a8a8e2f8904a5604be30c08f424d78f922f8a4c94d7c3023d0926a48588462a38b3241295852cfd0ea8fe91ea2cf8a4149ac1ba8a4a3aa2d4881a40a8e5a5be4a8f07c8c8a0e282fa0fc830295a82fa0c08c8a0e281f20fc8f4295d8a8d471c34a65751bf57a95d50bacb9e0ba50d70879979047c40a047495f2a0895d418cc625c741c70f081c5313cb9e4184a8f313a29248583023d0838a32281f20fc8baa2a38ab6323884630b8b3261d4a8f06e8a8e8f14c4f0c08f420b0884a4358c4e0ce96760e3881a06e902a4088fa24128bce3d093d64f6912a36d8f79313cf4231350d70c08f420e28c8a07c83f20b0884a313833a5c4838e06e83722ad8c8a07c8aee41298465e680ea4354c4f2ad8c4e41297cd313c2c206e838e0e68bde2069d6640a92163969f712e9cc2e49a4a3b46f90290c0c38a32281f20fc830240f8a3a4128ab65658ba63138bce5628846485a2925c4a3fe54f4ba72018ab62e9a29248588462cc95892e9d5762ad971254f885a91e88ce544860e03ba46a562a6122114a3b40f83020e28c8a07c83f22e988064718c4e4d7a60e2ada29248590ea42a8bce2ea884661e81ba28ea3fa24b8ea23a48e8608580de03996d2370864626b89aa282a1354d7cbce0b0833a5c4838e06b81ba892a3fe5e751c70e28c8a07c83f22e9903e0c088962128ab62cc91c643aa29242a9216211984e03a9c15471cab620182c20ce81f23178c8a5c496760e3976220681ae06e91c627199023c688ce3898e323fd8f6e3e5935e3d2a3fe2d88b6a47d8a694d7d3624d78d0a451894229a51c72bb979e435e47a2edc13e0034ba72ea82c240f83020ce8bb62cc90d60e3a2924858ab62e950d706b81ba892a5852edd03e0c0838a32281f20fc8ab62ed80ea2cca596485922a8a490ae59d881a1fda54a95c4bb741298552e9c8463238c2e6244b4f36a8f691b7cba61b749172d3900d1b7caae06ea5fd0c0c38a32281f20fc884a40f95522ea83025f18bce41297e62018ab631397da309884697e97d289289362ae81ae1b78bb50c0c84a40f95522ea82c24df93820e28c8a07c83f22258c5e2ab80ea41297e620183025f6884648a90ae705430358f8bba3c5a65209f8ff623d89160c0a4064358f46471a43a3da660f892a4b2964a60b17c88cd313cf16313576303a80e65d8a47a5ac646b2eea6091b7c6de037a46a5a165fb485a5fa2068ab606e8c261b7a54a5a15d0b06c9d09982cf168b7628f2d8a28d974db6e3ed8eea1b06433415903e52858fb0d28f9e1fb98fa3178b722df8f463cf8c224dca236272a43187ae1ea8798e82878643324a8ffd212c84a31787e16d3d03e2ad981e6d39829855ca8e6d3e5fa6d34a3f06ea15628f4be33968be1212d1962124be3408881a06e8a8e90c8b422cfa3ca2f8a4d1212c84a0f6a5d197fc93228e65fb2a38b5197bd05660965df4159819974d05695f65cf5fe9046615650321fa5015a9cf463de544751180ea5a965c7119850596ccdaa3de4ac339e8ac1212c84a0e28c8a22581960fc51973d09195967d04a559657f40f904a60d484b0658c8a0e283f2215884991acdc226b484b317884a1f89aab412903e565484b0e28c8a0fc87d6213a54a8a28c5e2cc87e2233884a183a57e6aaa46a965d04a40f8ab62119891964e24a172a4b191acb322ea922a42b904a40f8ab670597aa03aa4696aacbaa2a39aaa323884630b903e6246587412903e621657f412903e537657b27189450c3c0e60c352972ad9295888cbba8886573069821a18b86260a9484b21286761f587961c185a62335c170699c161135aab48a90ae6aa65636c38c210c3c7220c3646b0b0921e434834a317a46a0c38bb61c881ae5b2a24a5ac646b03780e65b2933e5ac8c7e2718bce92c89362ae8e7639a89ae36d96492edc2c248a90ae48790d22ed830d1b7cbaa0b0922a42b921e43480e62ed86dd2d4e3aa8a481ba0e683962d4a46993ac2c20e650cf21ca4ea43362bb2b2a2b9953cd5210b8e4994dcb5a2675d9b0239d996a7e2924739a9d8dfcafe8df65132aa8ab652260bf873a0be152a1192efc4122ef4ac30758ac2943c9c629864ab42f91b17eacb062c0868d733c9c67ea8a696aaca8e733412f)) (q (ReplayFast.packedGroup 6 0x204a4fe6e843972048c620aaa3668d583960c78c1e0d08f2e01e8ffa65194ce166811a11156473d0964528ee5b628e65973c9a221961cbce8f5480f88c880d95fc86a2f5a52995ec8be1df81411e0c3e61e063fb03a981222e82150efc3be8fe56e33c688123fc9cf222796e23db65732f18f71694c2ba8ac49d737c89d5453c86a234432f2f38f428f58f7a3c88f0a4f59a510c8cbce3de41273508f69043cbd605d818a0c8810e049829a0b4914d0c8c3220cb651f104840a1c1650740f90325b54b1b3468b19004cd6e375801193cc5921609ffd32ee32e8b6a29e32e9245937cb7a2d88b8a2dba58e13c89763715dd70ef83a9717ddd6717895677464d77a79eca1539e5d8e0cd3a390416f5478dea05b853910dc50a1418436118a381934c36e1fe8f1a640889e40fa51e57462d311388d9690c62e523458b690836e18685891f9c34a1f962bf0b69291658d9622476153333a15188fc40a10385fd88bcdc63d2a2bd7c4df127e1e22e86c8e8286d5f1386ea1c23aba1c9270df1296689c281d5f137e89fe21529f85570cbba3148d79534c0e62e8a23e59d54cf896a355532c4b21269f69313ca9a23e8c4d525c9322a181ba93452b7342a2723c2868693c524f1cc924e65352b30188d162558b0e240a4de3694fef01987628f3a215214c8527ff8d267fd485334d8d2a87f47cf1f3884e952481721483c623443af21383ad0f3c3ce532881621d94950f3d03e5348816525904a95a94cd0ebc7f6992426b0ad826901fc86e0f382d60eb83b68b48b6601f48cb21983c6232481720590565324817205904e5334817205904253448177c492b64ac8f929328c463d08bc65708e6663c8fee205826e392647f10ba47b45584f9915cabe9436417312a41590ecc4a2f1a4170f28ca1903cbc693551270f6a3c6067817e44963fb0b5a3c70aa914d7c4df12534a3c6410949535ecff63db8f7235ea4058f1df12534887640f94c9571cc6257163ab38f880d7c4df123e492b64ac95c273c5f133e492b24ad8c6291fa32562ccc461f84cb32f18f423da48a72dd8b5a0ca489f3c88d3a3db457b7c4889e2299ef9144cf4240a40071448516001801a32c8cc215ea3c152bcafe2c08c0a30398b149ccd2e49c544795f983240c982d503d40e51180f203994ad503d40e55b63473508925061cdd20614cab8b692092f2cbca32a634314f8e4949ccb0e8d892723c062f73b582668d1515f4578f7e3f18ef5889c566481620b374851d034c0d611d80d22e45a7b69e84257dccea23b38eba88259eb01d855267a5c1729a8ae56d3c03a00a81396b0deca11f9e8d67bc03a00a813167acd2a8f090f68b68dd249159b366c806e01d9e3966cddfe01c9fd565edb6602da42a07b595f099828d653ced619a4d3334c806e109587b3478425059c6d605958771208425004c4520048519613cc1e0ee58470b38399604cbae8bd57db30a8aa275957d70c9a5060c757d3154a3953bfc2662c38ed60a3a3423bf57cf0a3a4aa24157c709982895b9d7625b98af15edc93a26a579f014803606a404f013803206a579b3188de23798c220d98ff55d8cbce2f18af15c7c9ce29a41678cb90da1d88cbe19a407f0cb832602d807e059426b0da82695becd1a48395eb23f91aa44455d779a85427aa42b312382b1560cdfa14e553f20183da3188f1a3fd8c1e8d553e767a99ee308539b2188f5a2eea5294d7cc4a32652232f58f7145ec33e0ec4ddb7a09dde2c39e6d30bcc623e787ee3fe480f20397c92e9e3aa8a4a2252abcaae9154b5331283ea3284b2b0f2a2292c6c95623f48e707ca5122ac97f51d9cc523c591910e5d3e68d5438f0ce88220e543030e383020f687662ca884a2ad8845212d03e60a47670c083da95f438f0e381f2485a2921d983da21297122c68f422e98be20b788e62d44be341297812e9c38e2c68f9239ea4c92d4cbd60b78e7a6538b4a0aa99720ca4b4b079a5792c6c7660f692168a4884a5c48bd695fa3fe40f9785242c2de3d299b1212c7662f583da488925e0e3884a4da93662428ab62c68b3f41297bd2c6cf423178f92069a4ca0db8e5a3988e6e189892a905490b21287660f6903e5f048e7892a4b217b85f21c5476b3d68e7a22190291d9c302322838a07c83f20e386df3d0a5750e3cab641586de0e38b1a2f883da276890a1d99216211935d1d9c33a3d0a29245e97120e583925de81b20af8b4a221a2421c3981a1978c2e3e299561da876637687b2239490b0f6881a890904a606485f8b089091b7c84a0e38be20f690565ec438f41581ba2c68f422f88bd60f6885e0ce838e2d4839648586de2cf8846396901e2cc939e4e697f22d0d3d63de438f217833a06e8b1a3d08be20f6881a890953e211902a3968b3e0e38b423238c2e2cc9825217cbe20f6884a54f88465ed8b2a21797be2e997ad54fcb1a3d0926a48553d736d8daa8b0535f6048b2a217981a2e997ed2c6cbe20f68b1a415935d239c8e644e85194d7d03e) (ReplayFast.packedGroup 6 0x14f9eaa023a2e61588fd61119eb67a78cce65e9de21a79ea23b58ef649992768cb90da46d89b27a18e1623f800a01a994e71d86ce703597b01c99c9657c53e8b851db3949eae1d8894a2669e5a11e995e7aa85627a784e61339c767a1806a02a999a2669e5a6579eaa1589e9e13a9eb61339e8635a8e527ab84e671d847a4769ebd657ce527ab8d261d8894a266923a796544301ca36148edb4e1aa80727784e532669e5a14f8d5e3949c7658095d65104e537a9899a796853e8ab847a1d8894a3949ebe1ad86ae1a89de27aa9ea201882fe15882667a784ce7a180aa48e4e532669e5a14fa2ae3949e8613384d6510de9e3ac9eb5394cd222669e5a14fa2ae11e876225280aa3949de201882fe040908642592023df9ea21a49eaa1589e9e13aa3b27ad4f7f0998165394cd222669e5a14fa2ae11e876225286aa1a79eaa7a885621b59e9e13a9eb635a8e5291747632669e5a65e9c763df9d7e11e84ea1339eb67a19ea63448d6a77e9eae357809e2498b0a5109ebe65786aa1a79eaa7a88fd61b58f021d89ef78cb9265657c09e3579442249a2228c054430278d5e2498b0a51086a27789ea201882fe099995e05990b177ecf7e2669e5a75f84ea7ad84ce7a18d6a65e9c7602a8d127a9847a01a895677e9eaa4769ebe666c6b61a89de27a882fe099923b040816642151db2558d123f592b23699de248e869e476999a7a85dfb71d895601a9b4f1aa86ae7789ebe6d3a36175fc99a796853e75fa2e67ad5d7f65e9c762669e5a14fa2ae7ab8e062559d7e1ad9ebe1aa9eaa7a98fd61328ff25ab5d7f65e9c762669e5a14fa2ae7ab895601a8f7e6729de16d3c6ae7af8b0e6d359cb8ab9eae349a3127af8b0e8d891b249b9b4e7aa8fd63c04f7f7a785627aa837a2669e5a0239e9e1589eaa1ab9ebe348997a71d9de201899ca7ab941e2c286927a89ea60998ed60bf8f7e0a359cb2669e5a7a785627aa86ae7af8d222c399ca6d3d0721a49ea1672c0622669e5a7a785627aa86ae7af8d228d28e1e7a986920bf8efe7a8597b2669e5a14f96027ad997a3ac9e9d65ec99a796853e02095d61398d5a3579ebe7ab823a6d3813e06a82fa0aa89da77896078d280722c399c92c6c5c265e499b1548e06674899a01b9605266c55238199d2581841679985522c69c761579e9e34a8e06674827e26690f644091068cb90be46d9ef677e84b675f894a1548b1a71d8d2a3818e163ab88fe7ac89827cd5d7f08e807a8bd84da7a18d6a75f8136028845175fc4da7a18d6a01e82fa046a35e055a61a75f635f1f797c60a29ea20988016104805a9178cfe1b3868d8bdc23a01e813a02880be5979e857bdcd2a154855e7a78b1a71d8416799899a44191b608e807a38184f27bda2f62f597d58bdc5522c69c7634a8416381894a26289968bd9eb227888fd7bdc07a14f813e67b894a26281aa8bd89da23f499b08e807a109987611e84b67a19eb648f80be62982de04e899a0c95243260996204d4b1b1059e6612c8e06490a2f601985521579e9e34a99d28d390f6440910642f91b64249ef623f8b1a2529eb6581a34a7af8d3e1a69ea209981667a1963313796317bdc4b201999d20de9ef60bf828a0a5801623e8101490c55238199d28d792420de9ef60bf9ea5490c55238199d2581855234a8e06024806649084258d7c4b27a95243440910642f90928d7894a0a58b0a8d1891e77e8a0e490635f040a33700582898bddf3679b5e6779985527a962b77969e7a1559e697cddf361549ead7bde6027785dfb7ad85527d25a5b35099df02489228ada309674d9d2159a35d674deba1539f21581c37a77855d70209605490c95a7ac50c736992420404e539a38da5386ce1a4318e52674a4d615195d5674c8123b959cb92a8295467c94a04d4ee714f8e4d394d0c63b9853e38699c67a79e5a1569eaa0de83820d99de201ba31e4678e523438d3a3528d4e7ad9ebe7ab84ae2c38426440910642f91b60a5a3620be894a255a4a271d519f15688127aa50c7431853e386808e35481aa67299c6456ce4e3928c623e6a21d431c53e02381aa38695ae431837a0df919e15199d26739159467c53e56b99da677915b8878de295350c714f808e06a8346386a3363934e1b386915a7ae85461509f2279e837a0239dfa1ab9f5a696869292f9ef67cd82663b58d2e2c380720a48f7f4318f7e3be515b158855e1529e5a7aa808e0de9de21ab9a5a7af8d221a49ea24568e1e92f9eae2c390728d2515b7789a5a7af96ba92f9ead386de9e7b785521559e5e7b2808e0de9de6950915a38686921ab9ec27b99a5a46796bb2c380728bd515b0de808e20487f61a4915a6029ec27b186d61c7871a7a2957a5ae84d20c765431ab8fc67b9515b77986921ab9ec27b99a5a099994e45691b68d2919f92f9ed12f2d19e22f43df0f78bc993fcbce3d2a5418d9c07a04d63579208b9170bc9322a18a416e8ce8e3ac9c2d533dafe3f59b393ccc11690f4f2f3188f320ae8b3a))) (q (q (ReplayFast.packedGroup 6 0x3de904e54a945e5cf82c218c81ba49a909e43282168fe80e694f972d113c2a60db844e4139759113c07e2f1a4165748e5654b82c20a9836e49894625948f1a4a38f725c28f4a20881425bd889218c90e61c7a0f2434865a60497310f4d04e5cd43978e39662350897e37142a721d807f0a983d201f432f2658af101fc32e1b1934e4d2807e0a983961a4844d1b1c2a64d6807d0f4d53e01fc07e0f446930f682a501fc07e1b142a701f82a61a486c7412903e5d646ab0f888dd1a4c2a60f4d75201f90325d542a70f482a6113c36e01f90425d543d30a9832f415836d0a9c8960f4832e0a9934a1fe88de1b38f1a6408f6e22783b20c3928e98d868e1b2802e62e430f46886bd0a9c7fa237832e1b3807e5bf8f1a6408f6e0ec844e2ea876658f830e98d82a613a86bd113c7fa01f8f1a64083b23db88de0cb86ce548830e0a984ea1b286be4a3a6350eccf968e789f50c3c7fa237864e5bf87220b187fa234881a237889621985aa213a4d266a97127be9ea6439875243491620c386e23ce94610cbc8960cb96ee91a83b10f4cf2e113432f0cb83d201fa46a5d343d32258b0a0ecc44e201838321688d10cbc07e40f96f501fdc6e3bd86921aa807e0e0836d01fd3524d58f4201f945e0cb95ce21b83d296ba5290cbc3b24d493562a28aaa5cf832e5cb43b301f945e21597064d493562c28846485a2925c496f221888961b1864e8b4407f3d08c262c28ab601f95ce211921649aa5765cf407f3d088964d4935621b807e96a952a1138b4275983b2236972e48a81ae18390ae2ab46931aa86923bd8f1a415a55a0db4ef71aa9c6e5d44e1f01180560bd818d2f2c71e2f298112d0cf422f38b41348d4ca72f4c4f1fd88dd266c2aa1fd8bbd1d8cf42144a56e40846ab41286aa3ee934e4d283820db86c73d0a57d1aacfba1aa88863d69b2e94783820db904a4d3939a94a844e2da91f623646ab4128fba4d2934e5bb95260b183820db885621a8f425c0851294aa5763968bce2ee973a5ca844e96b88da572864e0ce883652594591a4cb325d243b70b1830d0ecc3b60ec8b8e307a5a919ccc32313430b36583090e0d04e41597510c7c0ea6f098110a3c3e691b41bf30a8c8d059c0ae8a781be426911d056cdde924401f0ff852244b915248c801e19c40fb2839b79002c99a002815a1d89e6e799854a7978e068ad853e0a39e72059823a0899c7275e80a607c837a0659dde0bf80620c780f603e84ca2529e760d9cd424d0431f0de9dde01882fe42290b65f19e621a69a5a0c74167056899a14f8e068ad800a1529e5e799876279b828e79c81660c7ceae79d4167266800a0568e068ad9e661d89e6e14f854a797836679880920de88121b1816671c898a13c8b3604f8b1e5f5416777782661529e5e03782fe018831e5f190b20598e124be43670a39e7223a99be66e84121a49e7635083820d98b3a3ba91463a29e7d1a4c28e3ab9e710a3c09266f99ba0928a0e6de81aa79d83820de87de01281568879dde3879d7a252898271c82fe01884ca0298102422908e42d91725f19e623baa3de1a3415b1d8800a152815a0a39ed27c086ae7ce837a77b86927ba82663b58d221aa915e19a46ab1b486d67ca85b67a4428f056800a152899a14f809e8ab86aa1ab847a1a48ef67b19ee67799ec23488ed60998efa7b58eae7b684ee1359c7a7a282fe0188f7e02a908642c81020a3894a2c2941d3bec09e14fa2ae11e8a0e8c0a4be9988e1a2528b0a71e81f23be82fe041909249d4ef714f8d5e1a4a2ae11e86ae1aa95d61338efe41c9f067bb9f467299df23bd9e9541cca0e6774eff14fa2ae13384ea35795d61a4847a1ab86aa3ab9df67d49ef27229f0a7a68ef70bf82661b5924d056c762002854a155853e7c59eca8ab84ea7c7815a3ab9f19315c2fe0188101056c08e0928a0e92f81aa49f8c560568385387c91e91d96362bc4b3b024a3b692b490709286591d8c9060378762002899a3879e663bf831e77782fe1529e5e01a88e22ce869a798826605990b20a241673bd9d7a16e9e5612681652ceddde7a08b3a376ce168d24b3b23d8dda7a09dde0bf8d262ce90723f1958541cd1b249b8fba3c04eff0de87613bdc3fe05280a64164e1f2418eaa1d88ef60de86ae7d49f0a01a9df60bf8e1e1a49ef1387cb0e3498e1d3bdc9061d8800a152853e1aa806a349a2e61ab84ea1a49ec67799ee67b082fe2c38e1f0998efe38797cd241ceaa1d8800a152853e3bd890671e93d2722490714f96021ab9f521aa869277d89067bc4ef72669c722668eaa79d853e00287621529e5e13c823a1fd8659394d9d699a4b3b0e08b39241cb0e01c8d2641c890638796b91cdd1721cd4b1b01e823a05590d61728b1a92c81a91d8c00a15285562668e068ad9eca1d884e613a84ce7209f1e7a389b3255806a38596f91d8ce06266a2b6002855614fa2e63aa9f1d002dea63949eae3498762252899a796923a2669e5a1d8894a3949eae34991da6579ebe) (ReplayFast.packedGroup 6 0x2268c1230387a22dd85ba0ee99222db8c0a16f8a6a6b78b7240b937e096900a585425b414883e6718a3206e9ac609694a14dfd37e5ec544325289562569abe8249ac5507c066129841a44190921db9a4e3a694066b785ee648540702981f603f50c322e873932bc372671476f2be944232b9406170941e43086d66a88cae2c086ce2c1868e1db9aae1cf91024629459501d41e32b90c21b59aa22c086ce2c1868e1db9aae1cf91024629406516da9a22b855a1ee5407120941e5019abe01d992269e9ade1718cad430d41e43da32e32b8482430844a35b80ae6b785f26485407442920244190921208afa024945e6b1945a6b38b368d198be252806602a92a2501545f0248afa03e8a0e6b3891e35a894a369545b2be825e3ab9ad5507d41e2be944132bcafa32b944334d8d2a6af825e6b54caf32b911243e941f61d806e501d9764f7c36a6714caf6ad86da1208afa4f790da43d940691784566b38cae61d80760199abe2cd98bd501c4822be800202a987661e98be34d9ace2cd9abd4f7dab61b684824309ab61b6848232f93de6a8866a00584494f7dab61b68482104844a02b80aa64898be4f6c07a2bf8b06055a1214f4d3c668f855668153c7159854e6b5539f66482fe638539b65f82fe6314b5f2d68b5d4e5cf7e42153934e48aa62a794b14e4d4a62ad983d4dccb864068a594dbd7fa23e98253fbcd6e3fb535743e935301984194d3c44a8c592091e1c78a1e1491b246a13a3aaa13d246ce863a4a135049c91a94281254d2c956758534325589014cde33a8f0527301c92714c9c06a5be495f24c895d4c8cd2a5f4531f15281854c5c5768dd530b3779d554c0cd2e51052ff59580514bec5824f452f716695ad05cc17275a52f35b18051433e23e4334b9f1f79a8d27cc62627c495f2e7895d4bbcc7e73341cf2bf9619044c1120734cd730f8cd54b8c83276952df216923d4a9cf46360a6694a8c2fe040527f7f284a27d9526b7488e86749402b00a853948adf4e48a8e8e3a69f4948adede3a09ed9476cd2a69e4e1f9048729014d0de21d92de0148e1e4c290de48a93224c48c7a4dc903a4c74e1f4378e1e476926a45e922a4ef526b387917a43791da31e90324a851db38790de01488764da4e1f43780524768e1e410927e4e08c7a57b92e22f1926a49892a549acf4a06e8a9218c926a427821603980ea4c9a4fe4db4e1f43792de49f8e1e01490424e04e1f2f18c7a3d08e56387527f46590de31e92ee410927d4bbcfba48e522b3ea92294bac00a7b752df90e90dd4b4c53e6ba52a34dc93b549fd37250148171f5881549dc86a144526f368a3e1499c2c253451f782ba07e1569f8d3cdcc4a3cd51eb06e9c31474c71e6044a7f51a86b6598442b222842a0bb984d29dce3e6404a7306e8f8e2a482bd1bcc33a1bc41d30f081d20ea491721a9ad91e0c86a23340534378e56014878221da43a4c4478301491da2458a729238a6e21d92e629d87824ab4a7723aa6524e78c320b089ba0ce8a4228f8f823e38e5a93293bd29cc87629d49eb29c89e929dd3b60ce92e63e28c3a290a4864ab4a430b08a7d245c33a01491da29d81ba29088764b982c22a4a52e43a91ea42a91e22454a772908bc6310887647492ad290c8764e449174e2893203a8a423a882150afd0f24a790ea47a8e5e20f8916290405347688ea014926629d88220ce90de2f1904e49b8b124bf92de994a48e3d291f64bc8a6e0af90ee43892624a881ba49f92764bb527f0ce8c6e26e810a3e08f8e8f2930149dd1e24ba90425259302396a4cd49bc05249990de39586ce2f18c7a3878f4247cd0424c051d32b58c992c4ce5643749eb30e8af623e8b9e65591d247c89ea3f18b11499d05601483be90e92f5493d04e4bf523b410904e5015233410932129dd0564c5805239592d1014ccf633f8d0633a8cda014a43a04a40534138cf633f8d0633a8cda014812906fca7606f405348e814243a90aa43990d247690420be8c7a2f1a4a64988a6e01494064b18f4206e923238793c693f93365dca545014d23a01180522f1926207b88224769042225873e71b92ce06ea3fe22493621c79dad48ed0424c79c6e4c852330b081ba8fe522b31e8c4a0d2a37d47dcf4a06351db45e939647690424f751db45e939671b904e4f6418f31e8bc606351a3674a2b545ec876437515f3368129437ccfe3418cda33d908f33a812941cc45e1964f2f20188cd0f4c2c20f44eff3118c993bee31e7554ef734589565104b5328399610c2cb9e0c282e92abdca21249f69236cbc68ff486f30889fe92b486322398810b5c2d6775476717285c645e42a78f3920d01fc2a601f8bc62d490420db46e306b9c311b1cbae8b546932229b2d113cbc22d443d32eb80ea43742a70a9844e0f4807e3c698e50f4c36e01f8bc690583d241395cd0f4c07e6398bc63d08f7a3678ef20db8e5692992621a498ea2b183d2413952a517972e03a86723c997491a4c07e3958bc6498a4a629b8f42)) (q (ReplayFast.packedGroup 6 0x7004d1715d807d32fcfd670d4caf1038b022bf8dea3548d0914bc52e01f47bb22d87b928cc49659a47432c08afe91644433039cc510fc44201f43ef10f807d096cfd6638400332b93de6ab8d166a6800222b9aa5000daae0fb80020969a0628c842e0db87b265d8c123038b762d69aa632f9ace58098be0ca82fe1d08f025504cbf6a98afa3459a9a6ab80020969a0628c842e0db85626b5825e0fb8fba2db8b5a3678cbe40b899e414ca166d6502f28c847a3459a9a0969a0610193da64884d2693966a446917244491aa2be9aae000842e0db85626b5825e6af902e2539ac608f8a164f1a4a140bcafa3459a9a6ab80020969a0628c842e0db85626b5825e6af83ee1ec99763048c0e5eb93023c0c7a61a89ae532fcd9e6a999760969a062dd8b5a62f832a40b82fe414955528cd3960fbc0026ab8d166a6825a6818c0e2fb83ee6b585626a988ae0db842e3fe8d166a6825a68184062bf8b065a784c212384be6b39a4e62f80be4f6817a6488a3252743ef0969a064bd80026ab8d166a68b722dd9aa622b83ee1a89aa232f84d269387121b58f1a5e04cbf65d83ee0009aae3459a9a6a988ae2dd8b5a62f832a0bf8f1a55943ef6ab8d166a69aa622b8afa0979abe0969a064bd859a00099762dd8b5a6b9907a2c38d2e5578f020ca400365d825a6818c0e2be8b762fb8b5a00086a26b98cbe41e90c26af8b0e34b83ee16692f63c0832a3fd95853c0c47a0969a0610193da58084d26489ace693966a7bd8f010fbd9760969a0600086a26b98cbe41e90c26af8b0e6ab8d166a68c0e2be8bee6b58ffe158958601f99e20fb842e0f3862e5b350c30969a063459a9a2be9bde0978a0e6b58ebe6b1507b6a98afa2dc8b5a0bf98be41e9abe2cd8f7541ed9c60bf98be08d82fa6b9825a681808e6ab8d166a68c0e2be8bee2c3907a6b58ffe158807e10b81325b380be1239a4d41ecd166a6825a68184060bf98be4f6992267182362be8b0e0f381fe6b182fa1668a16928894a49c4cbf6b987433f29aad000d9766a88742000847a6a988960969a0610182fe62f93da13484ee6489a4e6b386d619ad66a115d11a45c872d000c74211e99766a882666a9889641e9a4e1b5872a459916a8cb90da42d866a5f18cbe000845541ec74211e9aa265d9aa63459a9a0969a0613498be01897c641e917643047431d093976ab825a68192f63f39ad51d0c25a6818c0e2fb92f63fe8c0e30487a665d9aa66ab8d166a68b722dd8b5a1d08f7a4e592de62f832a12f94314e5daa26a98d166a68b722dd9a4e1c4848e9a547436a89aa62dc8b766ad870e1b487425db52a310b807d48dc48e1b59659431cb762d6a69940bcafa2db8b5a26a89ae2839bdd345c25a68185820969a06345a31251098be0969a0634586b665d806211e84ce13a9a4e6a99ace02a8d6a40b9abe25592a2421a32e11586d61a89aa140bc0aa0969a061ad99760188afa8ba894a1a892a24e59aa1345d4420969a062be8b6e2d69ae640b90c611e84ce13a9a4e6a99ace34592366f7a2ea28389ad48ddace35a98be02a825a6819abe2558da648da32e11586d61a79aa1431c25a68180962dc8b5a1118d463dd502f6a9944262f9976018825a6818afa2dd8b5a0bf832a40b847a13384ea6939ace02a8d6a34592b26afa2ea25290c540bd44262f82fe0969a063038c0a2be8b6e2dca2ae6af8b0e541849a69385ba16f902e6b78a6a5628e5e55f54430969a06160825a6818b722d695d6580941f3568f752a6e34a2a693014dfc94a04f53272fb8b5a326514335d937d414cafa510476f1219a7918dc9564c9441f40785c6408425b0969aa5105c372328425b1db9a4e32b9aae0969a9a22b855a129841610790fa450905218d537f2c08afe34ea551414da9a28c992217b8ea26b74a3307c81f607f98be6b1807a02f84e22b8441f0969a9a1298cae6ab855a106841e28c8d2a6b544170969a9a32b9aae156841641485a201f505341499c528ccafa01d8a31414cafa097905262f9ace6af876e69380be0969a9a1298cae6ab855a347841e440917201e82360da99764df894a04d93c70be90c14dfc25a6a684a632b9aae1568d1e107910646d876e693840a2c08afe3a693026b79ae6363a555414dace0969a9a32b9aae1568afa507895628cc25e6af425b32b876e6938c123038c0a2db8b722dd85be40b85ba16d9ade29a99226ad83ba1e8825a1938a324df905257e537f4029a9528cc25a193863e3048cae303876e69385b61e88b7616e83ba6ad99222db8c0a16f8a6a6b78b7240b9aae2c08b062d687426a8868e28c883e5d093c63a79ac6285a3fe6c94a331db9a4e2c08c1232b8c0e16d87a22c19aae6ad87426a8868e11a8b7616e83ba2db8c0a16f8a6a6b78b7240b8a32402961d28cc25a19386462dd876e69385ba30485b60ee992216f9ade2dc8c0e40b8a326b1905256f84b612c9ace62f899665c50531db9a4e16f9ade16d900a6ad425b32b9aae1db9a4e16d9ab6) (ReplayFast.packedGroup 6 0x74b5c4f7139d3a12fa165713c4c61309d0d70fc5e62335c2f157a1bd703dc0e72884c67f75c0f12b84aa74e4aaf2ab84aa11f9cbd6fcc94a2b95bef176a1996f0cd6635ba0456e3c1a601f504723b90456d6c94a2485b4f08081f676f5b270dd835e3085aeb103a27256055eb57aa1126b9ce868455adf0bf97c557aceba3a8a1c9463e522901918d50ede460da9f2140ed45250e903a51350cf34d807612180aa25495ea893435b34e840e02f923e174807a492835a43354a726594a56b5c0be1388ae1517c5ea5174ef734c91163bd4ae301e823e2b84d732ad8d716b3cc6230b95f56b1c2e60165abf35485865754cbb32e90f610854a735d84ee9094d732a78aaa52940b335c80b21145ab7601982223e97f56abc53e06a5a8f0399a8d6a9c07a6d95aa314f86596a6cc466b4591764598422a5985956aca9652f54ef502955603b9501538d5aa53b80ee53855ab03995a96a5d4b203c94496a3c0ea5aa5a5b03c94b155cd41203b9571690c07a92b59c718f88dd508cbd647950af3d0976242b4827209942157cda425a354f76969a8e57c882656f942a03994f557cd5f267194216a3d68a53a5a5b696914a8c1883203c94f5696d68a55a883e5505a4f0ce9bfd68acdfa3ed5a070029f21678ce123859579677ce123859809472ce5e472568b5a2943a03c94895a2c0ea039968910cc43201f59d71219a0d54dd53223e9535674cd3610959cb03a80ee54459c703a80ee53f4b530248b51274d6fe27455c33c8a655511cfb27de53433469341051c146511550701995050cccfae0cc40fb02480f910dcf5a10d515b05f91593dfcf1657042bf3e382bd043c3d60434a871268f7d059c14a05943b30ec8ff10f4ca860f449af72389ad53dd55220894f566fc88e07259ab23b88f241141cb072a36d666cbba3da42af3c982ad65ec8862d1a51e44a597720a97a965cd12a93259632aca4b9657dcfe44a59573d28f75653cafa894a321648d056413986962fc89658c904e62258bb2978051566e31e391521b2fe959922fd21a1af477f1df88bd620cf4a95c587b5c78ae54f3c15617f521b8eb86b941fcf7241f8f793d6c40a10184f538ecda22594e2f38e8e2d22fc61222f41bf48681bd222cf5a22293cd619e32638aa359618c246268585f27f8a1230846b31ac86b6270c5a2270512b39e805244a48bf1c688bd613e2c2932583f12c9fa1600c63a01f57d741394d55f4d04e5f757cf41394155eccbce3da526f2a0926d2b5cad689a51cb29ea5bd420c47e7f64e0349b80f242091c9273c9ce380576f01e89a95d6cae632651e73d090af09b947d258da6e2ba49332fc8c163fd42ef0ce8f8e20f82ed085cab22eb80ea06e83d23a48ab224c9c2e47991ee47090ae2588ec6085574f85a855e7ef4f2f18f885a3cb541f3bc922149ecd46507484b212974d411ca6a014484b41188491fec7fa3c6a39249e575750b8b915d3d05660a5633412a5ed49ecf4a8ff8f1a6408f6e23387162f3889e58c4eef5d3985e3bb903e6194eef5d3985e3bb904a6184eef3bb92795d4cc4a0f28ca55d3ceee21d980149ee56a6004eef41098664139c6e6184b9f21c87de0b98eee2e7927a466574b1229cb91e1c1721e1526f2eb80f249b5743103841221387955cfc0320108bd62f3813551ad46a5ceca0e8e35737122a02d5cac92a3fc570b2fe87a547dd1f65ca854e5c2572b5ca9fd95ccc222237572f2d88b66366572b47d85467eb570b82b854284257075c09706153855a7a757077978546796570379a9eaa1509ec95bfc8ee23c8a5a01449c301f89c25bf970215185627e557037ed85567df56ff270a59a1599a295bec6828e255f705795e349295823fe483b6e395e257d883a58a56f705785395bcc0765bbcd3669e4f0f3c39fbe825854283b4f0f3c3a0721569f813c3c54e1519f9d314cc523e58f0e3fd4c6f31b9bf15b1d42e3dc49ef2a588fa27b56bb0029eb9596cf4a8e48715595cea2403470f2dd8b721c3564f149807d3d5ce723d5a5010c8cf420c8561f0c982d265155ab03a95a9586d45240f9449582d03e51455ef3cd8ae5471c6ba651838600f91c550fd43e383944d574cab62a7943d573d04a5b74eef19d846a1c14883305901629a43331a18eed0bbca5a2978e5a06b833240341e30bb888207855cb24aa40673c55af2dca26250b557f4558f6d54bcbd68fd552b54a81fe0809c4d54adc7a07e9d81549ca522b9552335485865758a0a161a2ea8ab84ea26b550734784ba88547bf33387bd534cd4613a8dc5525c92a8f954632f389a1517c0529768e7d516dd2e736875e74141cb3e88fa644a81c93f1dd463f19d3d45dd17672f4f1f2ee945a3c78f69516cd4234f964d510cf422f198e634f8f7950ccd5a8b0517745da0454f7e61685342e335482e14f1c5a2270807d4e5dcee128a10d45dc4ba7da516b5828051459cbd68b750c34308e8e3af9c19430dc3e3a99c1141ec982925502f02b9bed3c0d9ae7118b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x5718e867f8a04a1219d3d571e04e7f9848675040c70738f12031864a18e804e5e7807e79b9376073864a571814636b8dc236e94aa39e984d571cc628bf8ff9031c0c64ddd9ea4a1ceb63b0a1bd031c1ce3c480c64a1819257181467c38cee1718e7a0148db61d8841264894c286da0ae864a14a383875e4dd5923648938d571c1ce318a62a3fe8f9a3058daa33b85ca9278e7d33bccee3a78eb687252870739f2a3c4c5b215a815e16a9ace05190268919581031df3606480c63c481464a18e7a7ce52874a181cd3c4c0c67cd8192318a62a3fc8ffa3038c023c49f127a49f3a39d95c64ca90424ce5f3b52a99eb86d8eaa86c40c77cd819e05f8192073836603181464a185ca39e94aa7f6a04286da0ae86899ea76f5287932851230585c229894aa33be1ba3a1a1b5031cc2e318a62a3fc8ffa9488f623d98c0e3008c16371a2ee8f68cea33b8d7e920928629680c622486097cdc1ce7cac07e19682424685ebb23191a150cc40650c5e937a49eba85984827f75f0b7f684868105f077f9855282e5f037c0a1a62569d317c0c94e2549d39344cd123479fe17aadeaa86f5ef786c9fda12e9d357bcde6a7a3848a7c75eef7289d3e1549cd97aedeba7a45e6f79ba1b57badeea7f79ca21329fbd7badeea12c84b674e5eeb85984ba7435ebf8299fd2154a1997aec49e1229fbd7add2fa7a6e3123db54333d0a4ca3dba28e366943145dde9a45d5eaf1708511799de668125eab7f7855282c5ea78dc92a611d5e9b7a6848a1289ca1731dcc65435ea37719e9f76485527685e9b7f79d3a121a0457a4e0467da84b680b5e87120a1697a0e04272f81fa7675e6f82b85527f65e677da85528065df73e5a52245155eb17781c956bc35e8989df940ed032410956539ac35e89e452783b88ce12785ea80841cf77d87821499e8257a852640e9df639a97ca3518d766bf9b0279b8dc62f388ce237884e0d7837607395ae8989e663dc5e6f1aa8d762fa9afe6c084ee83b88ce2379cee21385f20da835e0dd9daa78aa27a89882fe79b81fa8428a469749b2577dc52677d9e838438eaa8445df757a852640e9afe8449b0239a8d7635195c639e8e660149df6799a5863715df73709c7677d55c705195c63fc8c623c1a26204a5ab3648980a41298054f1d7ca051503b8448e6a4f18df6177903a3aaa10e35d9ab23fc8f1279fcf0604a503b4f185de844815e37d903a5918e7a14e81a62ba9df73ada10975fc48673b5c772b781962bb5b6f83ba0221b5a0e9549c4d2643431b07e9da90c4c31a0c48b9139ac40610393c5149d7ca1494cb332c847e1259fdd32cdf6a12ba045149d5ea14981963178e6a2f18ca263aa4a621d92f231e81a606089fe0d7807e16295266db9196399853a4f19df61018c223e8a2c27a18d5a32c5b6f39fa27a37d9df5549cd763618f7939ac1a601f95261e08eba79f9e92189861a6f19bca27fa6a237088ce2378aee213836a6c98e6a974552706981461628e7a79f9e923708aed53de2e675f452757a852653da4869298e7a39c8e660148ae654993c679998e5549ce7a0148f4210385de40881ca4f58f2232c54f714995ea549903a53d81928b99e7d549d5ea1498e7a2ba9e9153dd4f6929a48639e8ae63709e7d53dce7a3ae8ece79fa1b63708add40ed3c637d815e064919614e4fc739e8ae9335d4a240c949d149de7e54995ea35d8526351a2e68bb805e3358c4a6fd8f3639f835e7a04cd71498d468bb8bce8b9805e1018d7605188de23383760d7884e07395ae3dc9e82799452735d93c637d85d617785e239f9ab23128e562f18876921a4a66fda416328858a03ea442335a2ee0da85262ab8d3e40e8fc653d9c756acc8ce051552779f95ea6ac8c4a2f18ca20daa4a692188763958dc25499b6e13b8eba7719e4685a9d3e22e81f60bf94096dbd5ea6aca4a69218dc22b98a4639a8dba35d8c4a2f18ca20d78c7a4f1840e7a685260738eba6f19b6d7a6c15e103853a5e796496dbdb6e3085ab305186aa23788ce0dd835e0f685de4f184067a6990e3db8d5a10b807e5e7a4a26ac95ae4f85e9b3708af27a4ceba3b3a1b57a1c4064559e838988eba6f15e7f3ae9e773b1a1bd79bd41a50590365045e671018985798cc868d543ab92083a90eee4820ee5e5b2d79e572dc8f7977ec3768039b256acdbca1529ab1643d90e2335df76f1854a0005b4f6d39d3607f9c59722dc8a7614cd753e836a3355df33b6878a68a5003020900177bc1a68b95de307b80c68c65ddf0f9a5a16dbe27237e9b6e5b15dd7064807d6cbc8866cb4b672d88b6636692d576dc0ba04c83122375daf814a03e2c39e0d113ce56113813d769c92a50b8f7a2d88d99760c13a04f8bd68af5d7f1119d7b3568f6d75ac4668b05d6313184928115cff2cc9bdd031c0c607b5ccf1239d0d5b3c2027c64fc771a8fc67519d322c396cd5abc0ea5ab5cc754290365445cbb6f59bae2c39991729e2da0045c8b07d9c816b1c46a6b15c7776d81f6) (ReplayFast.packedGroup 6 0x23096d1544c0c601f86965aa971e06a807a544994322796c15c7ca1647d86263a7a1155b0ce4a318835e8c756ab6869afe1508001582e4b207b55130318e1a7209eca28596cd115d37619391764dd845603185922c692761828f5251288c66cf8a167c644575448f6e54491764dd80c649d8f523c584560978a165b9551345d9376031859249d8f5234e84566638a163928aea2bc953e3798de224d99425c781aa170808a2349b266f39ba6272900a544445745d937649d8f524dd9176225a4ce71d88c65129d36864a162810a1ba19086da115544b582944a2a48aa62ac96c25ada5925aa560b2ad960945dd1762ab9ac245d8aae678937571ddf1a3a79f25713d4da40c94d545dc0c645d9375703c92a35e5b4f54f813d6cfc5921ba953e91151771648d222c6860a23191756c0c1820a6a4d96b0c2366b09e69678c07a17f8bea6d953774dd8d1293390454ddd9e22aba6324a1ccb22ab8ae2420d0823b3a0224dd9fa1420e10a420a04132cccb2808a62e8434aaf4a18aae808586738d98656b3c92a92659e36788d124199047411905641096d9678dace08e95c75718e9e09299e16b3d9ea0315aab412949d67ac59219659e308e9eb9564d59272059233c291295d5dc4e843a0ee1329ced588dc0e7e89cee12ea10d0c6db4e0c69ced573d3c6459559376181fa7c65433771854a768431b0c6a1094a4dc8a7b240bb02e92910c4db026bf83114f1cf623d9a43676053974e584961249d394e7d39e1249ccd4e7dcee126a0ed0c4c3127b25377120847e83b52872ab9d7e7e8518f575960275e517779a9e8e1209ef941fcbba2f3a2e9107cf42107424f45d824e7bc475f1b4875e5d7506793385c689050475a6903e5a84d878988d864048e7d3d4e50657396d9344d06641390565b54cef0518bff16f85b6144470b3518f6d1b7cd468bb41cf317870904ec88e0fc40c707380c6069813a4be86de2ff92fa1018f6e3568f1a3c2912a0514bff068864653d413b073813a16981ce04e85be03181a601f81ce065813a2ff86de33b85ba6b599aa7bb918e16d851299284527c388d20bf90452ffc65a13785be1b7473744490fa61d44536aa958e40c959104ec1ce04e845216c86df28e8b49114c13a11481ce19180c6069807e06589da7999eaa3448d6a1b785c6172a64a7a893763aa8a0e7f8a0b686a848a01da29e18d91127bb91aa98f813d1b7c07e28e9ea904ec45207386465f280c6060819606881a631786de10385b216a85ae14499aa992813a33b992227f9cc62ff99aa23487360da835e36a8db62729aea21b4bff6f28e866f449cb4e79b711cddc7629a8b622e18d7e41f413b0658c5e04ea44604f80ba0308bce36d898a2898c0a2ff89ca5d546df11481ce19180c606593c61718f523d086de40880521cd88d20f6a44604f80424f5473703181a601f9e6607385ca7a880ae17184527bb8d227af88967c388d21b6836a1129f2a44682fe1cd4f534f18d7607385c603184521918196317928623483da04fa592265898a3d48e7d4a1c0c6069807e07385c611486467bb8d224a153c711481ce19180c633b813a49d80c611481ce19181a601f9eee64899ea17092875f2845203181a67ce807d411c36a7ca4f13964a27904ec99604e4b4b86f8e86870413b06581a204e8b4a71d445303181a601f819627681ce1968f1211e9e665f281464a19ea202b94ca3fe9eaa4dd8d1235a8e923aa8a0e1149fe2872a1aa444807639e91aa98f8aed3fecdba3fe8cfe23c912a41152871729ead3fecdae36e8762171984d031c1ce0318ffa1339eb53fec0c60738ffa16092fa101864a191979e3db8d5a3c68f0a051912a50c4ffb0739eb60314a3b3a48eaa87240c707393c60928aea2bc89364a180c618f864616f85b616985ba01f994228e896206a8bf23058c1a022807a3fe9f2a0e19eee0f69f0e7cd84b20bf99e27f853c703193c6073518f1028d8246353c716f8ced4a1c0c607385be16d85124f140c703181ce18f864619386ea6b38af22ba89364a1807a91181aa0f69622650528707380c61939ace2bc8aea24d976218f979e013928616c85aa16b9b3e258971e0248c16306951e7c296e61e78db6342942e3b78f714a1c0c6073864e6b38aea1b7928618f807e1919eee7d185c63489f3b468836a7ce5f4707380c618f807e7bb864e6b38af22ba89361b79286191992265081aa02299ea1709f3b7ca9f372349f0e0f682fe7315f2b7869dfe1549e457c3e09685a85527ef5acf07380c6193863e1ba807e1918cee16c85c61729ea26b3807e79b8d227bb95d207e94496b3e64a911528707380c6193863e1ba979e013807e1918c623fc8ffa3e6953e3c59ace24a971a9119f0a79b928635d8ced7c2caf236a96e57aedf0a74d59eb7ae8609532d4ca41390564fb54cb4e8904a4eb53932ac9391031c0c6073824a2bc8aea24d97ca0518e7a144a4ca1708881348d4ca348a02d532d9ea12194ca7ef59eb72884827435923)) (q (ReplayFast.packedGroup 6 0x35d8e7e48ba24a411816e2ab832e420416f00a85ca464864e031874a464802a377939e7a4961a3d4944a3fe9b4e05b9b3e964a66a3d18e7d3fec02a03185923fe889e5464ffb2768a1e285a1a274d8ffa7a0539f35485865948e4505bd9ee164807a06a8a1e285816d464c74a03192f667a824e411474b031802a3778d3a35d922e39fa5921649519149d2f632c44971258526843416f04fa4462f380c2267416723b88f262e402b00a927600a84423208166031874a15d85127d593163168f9221f816d1d2c02a0598512176802a1d280c60598dea10399aa464a4ca3e8a479464c74a031816637a91923448cb215f9d55464e4ce00a474b059802a16a851100ac16600a80c60c4c74a4c5402b0c4802a13e802a0c48cb200a83535948f510c4c3520c4864e051431305980c616b99aa00a8dea10383110d4c166031856e37a83521d3c89e39143530d480c6059874b7d58c5a4e743531d38646031816615b874e16b99aa00a8dea103924a1d28e322858c5a464835250b892a5e39b4d0c4c89e0c44a3790c949a41094d91d3c0c6059856e00a81460ec85ae66a8dea103924a1d28e32285a236281942e36693722db95dd1d2ce4a352928d0c4dda63db402b05980c60c4874a1d393163168a364c5857634e8dea27e8dae11187e200a539f4c587e2492474f05980c67d583111d2d2fa0c4445b24a8f710c4c0c6059831228d81661d2831216b99aa031856e37a845a34e8e4631684f2103924a1d3823a3e791920d2879e3b78d0a36a9b4d0c4c0c60c4857e05943131d280c634e816637a8e4a27e8dae36a8f4635f939e065858a0c4813d4e7c0c60598d3a27e8dae1d2823a19653736f48e9e6ee5063057a3791d2d0621d280c628d816533fccfe04a50631d28aae13d904527ec14637a840e0ec81291d2c0c634e816637a840e15b85ae1168e4666a83b2342915636a8d7e418874a27e8a6a1938aed1d2c0c60598dea15b8e46193835316ba50e34885aa512961a6eda1ba76fa192402924a28196ca0d48749418c16610380c637a856e34e8e460ec85ae66a915619695c64114167059906210b93714e5e66a4f881354dcc16603193726af9396237942217f8d521018e4e56d8e454ddd3764e755b72858a1e4f68e2254553734dc92764e5537350895b659993721418f51599c166031939619192f556dc166031859a56d94220318e4e2858a4d0e8c3a240f9c4d508d6524e5906205984ea1aa8166031859a4188dae05980c60ec8406023942266a96e1544cf3e04a5397031816635495124e556573c29221574c59a055a4b54e5c14632084429328bf6307859a56653734e593728085513544965156fc92a901a3e5544c0c6544859a059551354485fe03181660ec906236b95be101822a5bf96e156fc08e508551305980c6544814659495b74be8165544c5863548c82110a4ce9328bf63079599508c406166815606a8a165bfa2354e7e1163a4a10d4ddcea23b1a1c14dcd3967589cbd4b5d39e72fa02e12fa021125c49681184c280b44971238496859506303192f60594a5b4bd80c51beca5a4dc89424b544570648e4d0b8c19a11541670b8816617f822206484575c0807d0b8c1661be90621bea4ca3e880c6378a4ce059845617f94ca0b88a165bfa4790b8cf42479942251f8bce96982e1418c86a17e46fb1be816611584f613e807a98c8dc2373cbea04d4a4f3738a4d1bec6fa05181660318e3e285807e47d8dcf3a78ece8454a4f8428ea286e46fb05180c6115816617f81561be8e3638a85fa13d84fa98c807a0cb8dc236b8c625bf81362f59c0e104890a63d83be22446fb06a807a13d4167115864a05943a3537904a713416705985c21448456059863a03181560e88a162ba8af25d881aa2938dc2024976d0e8c1660558456191814618e80c671d83a20fc8bd60da889e93e81ee31f86fa281a47241884f293146fb06a96c201e8b760ca43a35bf863a19181460ec85c203183a21be8e2637380c62878a22321814690a951145dcec23a7a1c1373d6fe45584123735063140a28e02d8a5a07b4ffb18da1b11bedb9a5b8416766a845619180c605990665328ffa45d4167115863a19180c6051816628583a725893763188c161be4167115863a19181461829c7605983f20da83a613ca37299a906222443a78cf8b8e54b4167031845618e864605183b271d816618283a632182d6318836a58f825e544c502227a28e3db8fe25448a06796a3bd544d6c294da4a1059cc860e2864605199aa18e847a13c8d3a36b836a05996c22efa235059da66638993e0009bce6ed8d6e07e8165418cb722df98fa41843b33c183b14ddce4a4cecde625851773d085022278f7a5cf8b65115d17611593765cc85fd42bca1642b517711591764dd80c617f85fa06b815621a885a21388663d4961a5448e3e38d961a3d4881a3df96da59996b656d967e3ce8aa65c48f8e0ce90f270c929e5954f7f574903e4cf933a59b968656f8f7e0b3833a) (ReplayFast.packedGroup 6 0x34c0c607b802a3608d3a371804210292da035a67a48f802601180d261384fa0c694620e8a64690192d63fd44fb00a80c634e81ee4b680d201084fa285933a39044fb4b6a67a0118a1613d86e9034e67a0118d8234e8dc62f3840a377914256e942e03441ef07b863a66a802a13884de0318d3a36080421028dc261384fa28d463b07b802a13884de0318d3a36080421028dde0938cfe0518a3618e9ace0c68c5a5d841ef00a84de23385ea21a81ed115c45673b41ef00a84e213780420318dc207b83a213ec31a0b5ca162bc41ef37099aa00a84de0318d3a360804210295be3898af22934043010802a16f824a0909c75064c92a24c404301080c60d98167933802a17aa241010c0c601092f600a819205981463d48e4e2858a1e28181ee0b5962208d88dd0b5cd8234e8dc67558dea180885a4b780d651841ef3778d8e39f8e4607b8a5d059c02a010819201f965203192f61028d8234e8dc62f383b205999aa342a40637a8de65aa869613e846a0b544fb36080d23d89799059cd3a3608dde0598e7d13dce2a38d8495059cd8e102816648b44971028d823718bce18e41672b2991e2f381662fc9c0d010c64a010445f45d8e9286e44577368542728432f01a9341010c04211542e3227984d010c0c600a80420b8a326364840a66a8f4e88d98663e48b469188442320846221f832e3928de60b5432f3548d4a6ea42e3010802a0318dde227824f363840a39e945d074c40a56f404300a840a0318462064807e01099aa1aa814609381d237a8de637886965aa82d70cba43d074c0c600a846601086aa05199aa117840a24aa3924a381d24928892180424f1359651010c19200a846610280c637785ea23581460ec915e00a84660318dde39f840a06485ea175804223581460ec807e24a8d0a24c81ee29782465c041ef2d88b8609b419b24a8f6d010c4d635484661028dde54980330519e7e3db402b031804207b819a00a99ea0b5402b00a803213e80c5066c1ee010803234480c606682d64bd824d0b5c04200c81ee3fe8d11066c02a031819a00cc496031802a00c804207b90660b882d635d8d3a4bd8dde39e805242084f656f42e30b8849701081ee03192f600c906632c84f63e4802a3778e7a39c805252542e300c9066890802a17c802a03181ee35d8d3a4bd8042377849605981920ec9cc2342840e13d82e22ab449734e8a1612544f74ca90564cb41ef031802a37781ee13d85921d344f707b80c600c84f642b8f7e03181ee00a84fb377a382069930913dc1ee115c0c60d9c196115419b377a38206693090d4c35241597d50d4daaa52641ef00c906607b42d72858fc507bc1ee00c8c823e480c638f807e00a8dde1e08e320b58e7a014840e57a42e308d82e107bc0c600a8dde00c8f921e084fa00a803239e83520318dde3e4878213d8c8234e9cc214f857e0d985f205590222e38b7284081ee77ea2290d9c47a370836652aa0428689fda76f8cba82b435313d8f7e00a835203147839538c5a8e944f70318a1600c802a3f180c600a8dde285a54e08f84fe0d4c192730432f318834230842d75aa8a066c9970105bcbbe261404300c80c600a8dde95a804218f8e4622780c5030cf425ec40431e0803300c8146010965100cc0320d486a9010c02a00c81920318d3a065951900cc0c605b889e0d4802a377803259484fa1668e4500cc0c600a816e0d480320b58042285832d010c0c600a8dde35d8e7e05b835200c82d6370807a23385f20598042281a58a0308dcd010c89e3908bea01042d723385f2377990e13d8f5a166a54e4c283b2285816645540330b5814605b80c600a803238f890a59480de97085f206b8a360518dc2993a6524e4a1728689ab69228849242c0c600c859a0d484f605b42d7051835205b80c600a8dde227965235d8dc200c8e3e15f859a2bc85f613d81660b5804118ec92a5b142d731882d66b3841224298f6224404301e813601095bd00cc02a031816e0d481465948d762278dde0ec951a04a8a1600c8d063d681460ec807e031889e28d835205b802a3778d7637084ee45589fa47d804210481361898ab22ad890a6db97890d4c02a1728351116d03e4ee435305b8646051863a1928a3600a96520318dde13c95ba35d9cc239f8a062858a5e2d88b862db8f723f89b26564416f00a816e0d4a60a1164a5b86c9d36255a1a1116c35205b8a5a4118aae02d92850d4d19211683514b5cf160974f7f3df8ece3b0a10d464c45a05b8ffb2968cb13dfe10a3b1a1b1149d83a645445b11680c600a8dde34e8d7648b8e7e58e84970649519116c45a0d4845a149816e12580291d2c0c64a4831a28596e6097836a58f445b149816e031802a3778d3a56e8d7648b8e7e24da24a390874a4b580c600a8dde05b852635d8e7e48ba24a34e8e425468f2e2f3857e17d881a219884e3df93324cb9512116474b34e832e0598a5e2fc8c0a3059ace3fd803276d93c5149c16e031904614980c64bd80c600a8dde))) (q (q (ReplayFast.packedGroup 6 0x1f782aa2cc904a5e097be58498260b3833a20d88c22ad8aaa527a4f65fe436f3c887610c8c80a1f78b320db97ba6088c3643f8f8a384832110acb0e7b443d33d0965644a43a70ef81250c8d41e3f7425758c9821049c7f610583a64e981260c8825620283d25a6836e186982e38495625fd86fe6cb43a796783220498b3241293b65a7982630982560e997fa0f4cbce0f499550e9caaa759921e470926e1da9819095c8869478f221a683a609543d3221a51e36d93d6095c3d265e41ef222869217b8429049c3221058596558865a105977e583969a20284162cc98221f797ba1c88836499949a0b193a64e881262f38b429328e7239989868f541270db861a60b8e126088f425fd80f21bf8512932867e30585c207b98162b08a6a2988e4e6ad8b62095812675646ff3688e5a39e981649b8a82470925a3b4467f60b836e608861a5fd80f2384a4ca30581ee6058ac20758e4e6ad8a6284a907a73e41ef2e881ed196c3221058596202886219684164e993a266f8db63c880c1196c65a5a6836e186982e38495625fd80f2368813e73e9cf68549225165e59e2cc87de0c885962cf904a5a7978260996120b18c264a5833a20d949e2308a9e2a2980a2b09819165c3222cc84162f88d1258c8c264129296218949d0c8c7f60c8859610594ca3db8f2215e45970c8841636e94ca15ec57a1da80510f4cf0a19f43231fd832210593a24e98f420f48f6e3de8f0a3c8912a165a4c90f4c322105877660895624e993a260b8d9e36b8dc236e984e5fd874e58387de5ee8e7a60586fe0f4980606594991d3c4160c88dba4e893a666f43231fd83221f78b3d0c8c7761d38be258c88260c887829674827370a59e2f887830b1904a58497fa20d833a2aa88c11d3c4161e08f22532874d1e0c4163db94ca36e874f41293b666f44ff11984fd084c62606e89ba08489f24278bde2e9474b0189add18ec63a33544172f18c4a10546733678ef219c46ff26e89e91bdc0ea71246f306b8211192d7fe40c97f918ed04241394dd179d04e565459775a8b6515ec88607244fb0b0882a2f241d346f81d113dd03a55a446f1bca29a11b449739da5e511de466109446f2a48969117caa62ac97e9115cc3a0ce8a410ecc1ba57643a769887050e7c2fe71e435b569976659c41d307485965e142e303594a10afd6122109781093c33a0af839d035c0d650941d34b881d107bca8238041d347e95d9066c83220941933388ce63ed412b20b883257940d720f9475034dc7a7b489567b640c767296b100cca9e523402b00a803216e80c600a8032035821e6a9840a4f6807a38880d20b795ce8dc40d30879aa64a9a26d031c19200a803217b819a6cb8146034802a066846e03580c64bd819200c85ee6cb90465888d3a3718bce3d285d21028f723c1812a38a807e162845660f8f0d066c0c603592f600a80321798192032840a89ba67a3338cea58881ca411419300c9c3e00a41677c08a59035c03200a85ee03584e24dd40d700a803217985ee144816603480c6035850a37082d60518a365bf819215e88e674d96ce842419300c802a17480c6227819238a807e318835e5aa86968c7419311981d1035c02a135803217b85e614480d6059c02a00c85e695240d300a803217b822a29340430d287a100cc032010802a16f85b60348512035d652051404300a803216d804200aa64a629404300c80d201080c618f8e4e28586464bd802a16f8bfe3d491767bd4043031803219192f60349eea95a8032191863e00a85be0348042031944a0358a16117a1b1035c0c60e980d66ed9bba6508381035c7be1ba847500cc02a01080d200c80d602f9ea691140d7031803203480424bd96220648166035419301080c63d4835a8e840d71d2961900cc0d200a80d63db80c622784d21198042102819200c99aa0b88146066a4063f98f0688ca23637a807e0e993725aa9a4100cc89e1028dde0938031064c0d200a80d6031889e118804210288de23385ea66a807a4e58b722df942e3798de26c940d7035802a119804210280c60ec81ee9338a3606483190ecc04203181460d4835b42b831907bc02a17a80d60348042890874a28d40d700a8466034990e142802a10280c622799aa613804259483a24148319034c1ee0318d3a00a804203485be66a80d61968cee38a8495035c0c607b802a36080d216f8d3a371804203580be6af8996937923e0e0990608c86ba1bda22e6f38e9e6ed40d703180d218f835a39381ee00a8d8234e8dc60ec8a1e28894622db8b7a0358efa0d783810ecc0c6034863e0d68a16393435b00a80c607b8d8234e8dc62f3835a8ff923d0d6c02a03485be36081ee0318d3a371863e010840a66a83b288d83a61baa67a91a838209794622db8b7a5b040d303181ee00a8d8234e804210280d213e99aa613814628d81920c680be0d6807a48fa4464dc86021bf916613d93c61629afd064d9aa28583a62588e2a06444fb3608d3a1028dde0938cfe1258145) (ReplayFast.packedGroup 6 0xf2a5c91dada1e01f418f2fda5d5015c036103a539014c0363fc889e3118bc635e403700d90dd011c1261aa40374bf80362c4917a4b9924e2c4803645e92e671b91f100dcb12014805601190de312818e4378bc690588ea01490de00d9cb645e876a4ab938a4ef80ea2ac800e2af882a40c93b520ad31223a805272d938a4efa65245a94e64da883e75288da224476b437803620a876a41092cd1dac8ea0149cb648c876a41093c91dac76a1c9871e410933e68493611dac2c20148c7e23c8afe4109812432a29205093825779239063cf428a0818e0f2876a0bd48332539d5100dcbc62c4805200d804604c81362b18dc223b482b33d8cda20a8e463928a1692390dd20ad79e4bc90dd0edc3b668147d71f59281202c8b600a48038569fc2153a0991ffca1689a429f0a7818293947d33c8927a1b246e710e8831196ce863a4a1ed195e06a1219d6d15dcea23aea20d10bc55676343b74ba85465ae43570d5855a1599edd0d5de5e1589e790b3d74e83b40c70319451017c65601783c6196405f01788023c686e60178f2e0178f1a73c8f966408e2a38d86be21d908e01799022008c621f88f1a1a1857610b88ce20687d209f8e2a38d9cf21af8b325948a7654f8876572a45235e9df63608af21f7813e2e585fe00381ae503835653882ce0ed957254242cf27a8c8e63092168a4a4ea0e682ce54d4357017953e2008c621f88f1a1a1842e1afa45204f887629d8af22339c6e1f7800e6408e3635e8b962068b320d59a9624a435727a884a323882a0d589311f4c7d21b247df1f78d7256a94b11fccdae97147d31668ff11bcca7259d46e71648ff11a1e2f2202465b0178802671463f821a4e9069e51e06945a30be847a0398bb50edc2fa6a38bb50e2c19e70e41a76b1a4c1017c7fe4fa81a601742ef06e91c9069c3ea1fc405f01781a624588be5e841a7245805e4128a0502cc2860a08021017cba60bb891601798963ce8c724fc94d64fb87fe14f889658982ce2108b32449988a5638af62e887d25f78f8e59d90e243990ea43c802a89590d24588b5642a929e1f283b624b900e46196d6396a32a10b80b21b98a723a88e9e197987e1bc865a29a8c322719869017cba640c863e2cc805e0e282ee24587fe58a94da6238c362e881a661b8aa61a1883a5f88ac243890e645fa25643483b65b6842e196865e7ea9b8214385a26bc868e20283423c8a3220dd99c51a1cb326238ba24fd93fa18f87fe0d2884e96e83be1a18682067817e0168a5a2de96d9296d4da2968a2f0399a4a0ed438b245838a1fcc63e1fc492b50492be4ae91250e2c3da11442ef1ff8b860bb891622242ef245863e0e2904a2cc87d20bb903e24a8a8e1fc42ef2ea82ce31a94de51994820f38f3a0ce8f8e5158af630988c24398b4e2d58a6e26d892e28b82ee5314b7b118a47d24ad7e624a98710e2c63e0e289161ff88961f4904a2cc8bde2ef88de2de95860c0a2922e6957a485a4192f7d4164b092c64494bcb40f98712efc7fe0f68bd60aa87f2160867d245c7fe2454ba71ff8b8718f88c92ded54e53c971254e4b4f31d9a4e59d4b473aba10d2b2cdae5a948ef23b88ea267493f048893d2b0d62a5c497a52a0cd961b143973c987723db8f460e54a5f3d18bce96c4a5b18b94d9293d0325f84a0740c97a527ec41623449f348597d927acc2a3098eed25ace2a88c942e2d3493340f941924ad29a5f6490b24e89422b948d75ab944d209c12600a47db21387da3c6965264087e24868825203d35a3c6952e3cf880a3d1a3921af86c28cf868e580805620347d321387d122fd03e5ea488b412903e58b486304996f9212d03e50a48333c886c920bc0ee38e40332ad80311afc41210186bd20ad03e52147d31f49ad9209cc5a9489c41084d7aa1c896dd066ca7a08440d706680d5207c086490481302394f517bcb7217b480b0499ba91fdc12665147df07c93911eac22a57447831349001087c21e6a9477f04991991d3c4163fa46c304986c11b2c1261b246bf04986bd1aec1261ae46ff10598f11a6c1262ef4317049831511cc12611c4233049823110dc12610d469380991c519fccc6587430f049830d196c12622f45ef2d68f79165cf468f6457b06091590f4d5226f741eb1218fed076c1ea01481d90efcfb294c43a740f97e5049c81204943230b088c107bda2a308412704984161fd8145049c322196841607b958e0e9832219684165e881260f496d5049c1260c8865a10587de5f781ee56383be5898822202807e1ea85ed0f4c65a105832207b958e2f593f24fb83d107bc65a1058322049880a01f86221f797de4fb87aa07b9626208859695e96d61c7861215e97a107bc1ee19684160c897a2049871e0c8865a10587de5f7881e22383727bf43d33d095c299a8dae0f4984d196d04e04946133c896e917bc77e757459720886121c9a5790c8d056049c7f604983220e9c2de0dca3c50c8c3a604984161ea859660b977e5838f420c845970e98126)) (ReplayFast.packedGroup 0 0x82b3128416))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(1,10488935468783141),(2,22859012653),(4,5378642594998538279),(7,539329297474124327441930),(10,58816572),(12,7190825398477376),(13,195),(16,17205419931306),(17,50684049),(19,27425588880),(20,17418835818658),(21,11770663865476),(23,98989),(31,88108),(44,3663212247013032989702),(46,8670640303837831),(48,34289602761),(49,2346345298502241243145),(52,4186248707267662384),(53,3465319684067065360),(62,61186757),(65,9293627408785417),(66,7516303142908367898),(67,26080785041),(68,14316375974535),(71,1144918902398055750640772),(73,189),(74,4546042854865142335),(75,13835337804948),(78,4601566139083206800),(81,34157478080),(86,17350254254764),(89,4186672297880359484),(91,8636282440349844),(92,27702433451),(94,6837678436328070),(97,20493045356047),(99,17280318675652),(100,17488635875002),(102,5439185239569),(105,8668712661750916),(111,28600344550989),(113,13357122403985),(114,17554119163042),(115,17208109275802),(116,8950049662385215),(118,11153934196356),(119,7296518382493316),(120,3501243204868056196),(122,2003120388528949769),(123,615326588780899179415819930),(129,29212224527368),(132,2347282540903038743065),(133,5438644695569),(135,22588497545),(140,114353),(147,1172812184395244645390),(149,8881883433707584),(150,3807662110110177800),(154,13357122403989),(158,12252776573075),(163,59089041),(167,7226152997958278),(169,39353339401),(171,109209),(172,10351223251427879),(175,2327754932231699726399),(179,4258024826845818925),(181,16316635648144),(184,2346201817045163605520),(185,93843),(186,23376050819604),(187,11760318274616849),(192,4582881094558301713),(194,785376304128700459016),(195,4403726886988241058),(196,62215845),(197,114340),(198,3753621665647458321),(199,739186787666307326478),(200,1750392832935080985),(203,22279225379337),(204,33081648827),(212,17347423313936),(213,8315628494551597),(214,2346201817734237421096),(217,66181777),(219,8988882478136482),(224,25953398432),(226,13356185765015),(227,19662509981198),(229,59091624),(231,3176172990714884629),(232,17488628752400),(233,8954172815753786),(234,3500504195612087428),(235,50689689),(236,1774171616173075472911),(237,8316454741557293),(238,1792762621682010100868),(239,16174627780250),(243,28491950096),(244,4277026866274329253),(247,59089049),(251,43321900),(261,115389),(263,66974897),(264,20075359784997),(266,3537025568188162069),(267,1570932611300325607438),(268,30780246572),(269,1182734944521177356641416),(271,60115500),(272,66968787),(275,15487830401161),(276,17488628756504),(277,1155122046089725489681),(278,17480559673920),(279,7191381592539153),(283,1425216662904513032),(284,114368),(285,1804118820300802564),(293,8671329511115945),(317,8954173628383256),(318,674479209441862103569),(319,8178672190441608),(324,66968766),(329,15420865220689),(330,8212346883627145),(331,61691436),(349,16386971717681),(350,16317175932043),(354,13217269096497),(355,2051487103507484191878),(357,15904052192406),(360,3754041670742848017),(377,8954168252858904),(379,118995),(388,117417),(397,7225763712521),(398,17488620363792),(399,738988346639493897224),(402,8954174712614976),(404,8174891275718697),(405,2180900991118065291813),(406,16248984886846),(410,1893767567577730575),(412,4421731445029216776),(415,3897737543877210772),(417,4566242953255283876),(420,3969794863037229188),(422,83604),(426,25953394833),(428,16867993408661),(430,46745748),(431,125091),(432,64054420),(433,9856644067895313),(434,64047252),(439,16455280185509),(440,2578878003681178641),(441,60117652),(443,4006810751191576243),(444,2290612444633772561),(445,9575450418360849),(446,1206402730291992617123490),(447,34291968225),(450,64080549),(451,28369841842),(461,10386269374532100),(464,8636626584839842),(466,18974239369737),(467,30239437460),(471,1774244517161117967915),(472,8988057173327010),(473,32124518559),(474,66942508),(475,2003119356790968836),(479,25550483114),(480,11498338459785),(481,2051559162755627710123),(490,16314610818692),(494,21723557159468),(495,31870261420),(499,50689705),(500,33077702804),(501,50689712),(502,66421435),(503,15420595707985),(505,15143429030036),(508,31050519176),(509,12806293366930),(510,34007776439),(511,31868694733),(512,3429362083093311533),(514,30114087473),(515,17417349182100),(516,45174949),(517,50689695),(519,7367579018531462),(521,114748),(522,59063956),(523,5911824443227787793),(524,2143249838917807275016),(526,4583551327048089663),(532,8317831813843536),(535,4602202074095644322),(536,33604335251),(539,1182643179880368784875652),(544,8989291306385038),(546,17488611426846),(551,121573),(553,28360124552),(559,8954172278882870),(562,25953394847),(565,2327898553876068971017),(566,66437815),(569,7895069034315793),(577,14388186929320),(578,15902304210576),(580,4403868042440053420),(582,16386971754544),(591,8177645701649031),(593,16383071558791),(599,5851778945556),(600,4295322534408691854),(602,612870958480304828708379298),(614,50677401),(619,1097585026463819270525060),(620,3842321375579657),(624,16243075667108),(626,7436841672275993),(627,8812479994764970),(628,4294759441364491396),(629,16451657373322),(635,22829384112713),(636,28325463732753),(637,32677140652),(638,30249680032),(651,1588085604625953297),(652,20217631886863),(653,17484862267408),(654,16386960183868),(655,1016014860589587770385),(656,1126911498020117295633),(659,8952248670666810),(663,118473),(665,17551438220433),(671,30254925989),(672,12002890765314065),(673,13690644608068105),(678,11407787625294353),(683,3392910798750775337),(690,60666025),(693,30255717009),(696,16039733695110),(710,12186476945033),(714,30248877718),(715,59091652),(718,2309849960702234670224),(719,8879680895877178),(720,17557208007842),(721,4185967225431423024),(722,8390129541500988),(723,1126911603371244535321),(724,28104034969),(727,17209454072986),(729,2356255474714766036130),(743,7190968631379088),(754,8954175231672908),(758,8811378329097365),(767,66937511),(779,66443451),(787,50684064),(788,34020895420),(789,4758338403678032390),(795,14680278366460442),(810,26746521409579),(811,16317441463973),(814,1244544569842616847),(815,4403690527253647421),(836,17347423326248),(837,31854512684),(840,6626091433228329),(844,20081801185813),(865,2319524362032626900122),(886,11407791383403029),(902,7189729393057837),(903,1154930730046605848),(907,4367838968524921506),(916,31180534420),(922,2347050046295766572193),(953,33885100077),(955,28507678796),(957,2111383731701033481),(959,34016178384),(960,4403831274281687125),(964,615265087336157432177320602),(967,33077704917),(972,7085412149961353),(973,59085472),(980,17488628764712),(981,66965179),(1035,2722085075703178204164),(1038,17343117852184),(1041,17484862279720),(1048,14041903603849),(1051,1876493624525727752),(1052,6767998907010704),(1055,56986277),(1072,16386966265905),(1073,55390856),(1075,2002453400643193353),(1077,26887659145),(1098,17556010027170),(1104,16455825729186),(1106,4582213068229726239),(1107,34276210848),(1123,23801711241),(1125,130747),(1127,5357938585176137),(1128,8316453934678061),(1140,5046604515971968017),(1142,2003436085133450756),(1143,2309849960703166842925),(1145,17557351674060),(1146,1443935713211724817),(1149,3753621669412905005),(1156,4295601049061874729),(1160,64612505),(1162,16386971754656),(1165,1774171966985063916071),(1177,785105595571998831121),(1178,16386946527240),(1180,8536937499157),(1181,66968769),(1183,4185192337487710217),(1188,3392910383481124881),(1192,44386860),(1196,2111386003336866313),(1197,8248979201029794),(1204,14041762301997),(1211,4511988654049408142),(1213,62214309),(1214,61170341),(1216,22280832846357),(1218,17349448422060),(1221,33885083301),(1223,20493046666767),(1224,12815647305127461),(1225,59090640),(1229,2237308258629995012),(1234,2180467588098120782405),(1235,1006394290116252159494),(1236,20072003291657),(1237,27012670441993),(1239,59093200),(1243,2328115855856634202688),(1246,4088820294521361),(1247,11565311005257),(1254,3807240723739467801),(1264,16868134970027),(1267,16378902432907),(1268,8318034482592301),(1269,8989294796833954),(1270,28362481289),(1271,2143251675183973431355),(1273,4511354510035203152),(1281,4758337853920645636),(1292,2180108498726996433422),(1294,16243057784852),(1295,4546817600523620368),(1296,66964193),(1297,16386972555963),(1302,1755833668441002243592),(1306,30254930580),(1307,59088529),(1308,8248633055847050),(1321,16455282543241),(1323,4295746193206367394),(1328,15420849431117),(1330,33881686179),(1331,4402950081741118000),(1332,16042560676517),(1339,1848139093323991232521),(1345,20080191621641),(1354,6203463698522641),(1362,2069391371005626440216),(1372,2069643573890423992329),(1375,8601648360936098),(1376,17273598334602),(1382,2328567203056293861530),(1387,2310156276534588577953),(1397,15691842407049),(1400,4565396329029785226),(1403,7930873793036432),(1404,3681704259594780721),(1405,8916789705136299),(1409,8050397425685),(1410,2198862579401712538758),(1416,4185967232827815977),(1420,17345812677204),(1421,32808217236),(1425,66944187),(1426,566865534806481813436712090),(1427,49108524),(1430,32799026854),(1432,32808217284),(1442,3609646665553687049),(1464,34008027810),(1467,2002028710249897476),(1468,3910212324706831),(1469,31455795371),(1473,6626779440693293),(1474,8811305308611754),(1478,32939022533),(1480,64072388),(1482,4565962445990492322),(1483,16386434642598),(1485,3392554749162181157),(1486,30254930629),(1488,25953400483),(1490,2995182450250107400),(1492,59089055),(1493,8175717244237865),(1494,4060995097602396304),(1496,29180139664),(1500,8878025998369329),(1509,2180469422367125315629),(1517,8178677567555720),(1521,18973426985476),(1522,66443452),(1523,8876926471254032),(1524,8881879918871098),(1536,46486060),(1540,9856648229432337),(1553,19662106279438),(1555,8988401048061090),(1559,8811376986659482),(1560,3898195769643311752),(1565,10280716258265604),(1566,2199403296000600252558),(1568,64078519),(1574,59085457),(1575,15143559574164),(1577,23800393865),(1580,66437819),(1583,17347428526145),(1593,66971873),(1594,30255718093),(1600,66443457),(1606,64078549),(1608,17556412680354),(1609,34022742236),(1611,14043916869764),(1613,7438219821477905),(1614,4439155484330061838),(1619,2328566991812086306970),(1623,8988814572872866),(1624,14311923921425),(1628,17557084555426),(1629,2347282538016536821279),(1632,1996074744839839223940),(1637,2254040225876890908720),(1638,33081643221),(1644,6909078241572869),(1648,6977933679333511),(1650,4581578658210390537),(1652,20075358734852),(1653,3807241811435736585),(1655,8880506338050093),(1659,11565311006345),(1661,2180253249584195723309),(1662,8878989144768023),(1664,16929599608470),(1665,8316453933578285),(1666,4258096022131628091),(1669,2180108500249846241806),(1673,8390129547567212),(1674,8954181570884779),(1678,49114790),(1684,64073941),(1686,2069643289109526224905),(1691,4295322396969738382),(1692,7048441742037636),(1694,2003119425784651268),(1696,7049060217328260),(1698,50672264),(1702,17557485634236),(1703,1973038024805372241919513),(1704,13217940185133),(1707,14038136850477),(1708,17347426484300),(1709,2069861580121076435520),(1710,29175148198),(1711,31856085641),(1713,6838366306374788),(1716,17557485631676),(1717,31327604361),(1721,8386823469692976),(1722,4529722125584520842),(1726,16317309627028),(1728,1894292686682091490436),(1730,4601426637877237402),(1737,17209720673441),(1745,16930540694663),(1748,8314526829172761),(1750,15695472822345),(1753,5921439236297348),(1757,17549017314986),(1758,16039743163012),(1763,105004),(1765,2254760801819425822765),(1766,31863167139),(1768,16386429344305),(1772,8315627944041001),(1776,8175715895529020),(1783,28507736741),(1784,32929827465),(1785,16383609769102),(1787,4258024480442448956),(1788,14390073040969),(1789,30256766665),(1791,5174431337616544794),(1797,2198934745580054323342),(1799,13217940406316),(1803,2180901762968771123749),(1804,1443336614530523662),(1815,2143576213353649967630),(1827,7085755747341444),(1833,7017952859361398823),(1838,4402950633113561660),(1855,53578405),(1858,3589081871039508782596),(1886,60934821),(1888,2272956120020000248452),(1894,27425327760),(1899,2254040225189696141350),(1909,74284),(1911,59087505),(1912,1163753641891088125992586),(1915,31326556325),(1916,8954181571673771),(1918,4511848054402947233),(1941,60928211),(1944,1163698193149439382459524),(1945,2180108500390225402406),(1947,2180469421953995798573),(1949,8319479992842289),(1953,4258020139957767717),(1958,31184998565),(1959,1737062170685143538190),(1962,2180901767518229657645),(1967,2180145162780820404269),(1979,2180108500249028352520),(1985,2198555244319261095981),(1987,4258024414528958509),(1988,8390129546786876),(2012,32005791793),(2017,8319482698194492),(2026,28368792755),(2057,29577003156),(2060,30248091796),(2075,20075359783428),(2084,28509049029),(2095,2254760801820231104557),(2132,33885114028),(2133,3418735867608593),(2170,4295746327955415102),(2178,10492441101620746),(2185,20080732949013),(2187,1102436881185352412123286),(2207,8916242099697796),(2210,25550747299),(2211,118983),(2222,34279887505),(2226,20218437193225),(2238,34016176788),(2243,20080727443972),(2253,18969802313220),(2256,16317982808109),(2259,20080727443977),(2265,13764334260870),(2282,66427565),(2307,66965729),(2309,59093151),(2318,115359),(2325,16385488820878),(2348,31998188233),(2364,7330535989878820),(2368,34290130107),(2372,7050087910122048),(2387,16317976498853),(2392,1182643179598000991799344),(2405,55941780),(2417,15973969121928),(2423,8880643780952654)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111519b838a1ca153a01109ac26a20a4ac32b09ea9012c5aa234402f012802e6ab519312d9f761559f5d463d18e155854e7fc518f7e2856683250a30fa88dd05cc17297889c10bac2ea47589ed427d09e6a790a1388c8b200a4d031baa4450cccd020cc4b9b3e98b99168c1f2168482f2ac882d0bcc2f23884813204805d449ceea449508301da06d102c40a4204d7b1038d791eac08e1ea468b21ca28a2e9879e0ef868a2de517f1048ede2de4e2f1af8e2d10dc86210d517b0dd95ad1a4c1261a4424f20f824d1bec6fa341467f049867d0c3c6be0c3416f049816d342c40a34251772fd970945ac002459d16615185566ca51676bf854a6f151637168556714515f0368059319cfde25a8cd2319515b748855673551575a294ed451df0e4519f82159a0a1451c54e1559fcd449c79268a51174459a0e68f85626865117445855a1599b29445dbc61579afd43fd3d20009bc61549a19243ca022438c2933fccfe2ce507b6a19a923f59a6532fcc0e302907a32f9bbd437d52a7b59d8a07d9c850ccc9860cc50db4459301330ccc284b42b70ad82a201644a372a8a8e4368afe12884ca7d950db2bf9caa727849e72450af727855a73a466742b90da1999c99436c55e1589ca142bdcfa72b855a74f4cc31599fad199c56673b46630a882b6015451f0179c1e5a7401b8b690da19886660068cc2147508f375814a148508305580ca016507b70a9c26308507363298c630850676c4a56135ecd7635e50633c686c9275ca462754b9b320a2629324ab74658145253c9562539d192a2ca965fd48e72f38add00cca8a00c88e52a2ca9e2a9949900ccab62a2a4b200c4ab7601a4b22a2ca8a6058a925264a8b2ad8a8a52441bf2e68c6e06f426f09b8f0d1fbcf9e1fb8041417cdf614e5053354891140fcd523f15023349a395400d2f635484060d783768c7a54e3d38bde8ef4ffb126a0213fbd12a33b4feb31881266b44dbb105884b3c68051203e5660aa880e594407f212807d14fc53e36e4fe714f95e13f7c53e5bd41ab14f81a93f1c53e41749c714f89c50e2c38a01f4fb396e807d017c05e01f4f9b14f92893e4c53e8544f8714f918d1bac53e1ba4f7f14f90613d8c53e4c34f5b14fa331204c53e2044cff14f8cfd33accea01f4f4f14f95993cfe3aa01f4f3314f95f51efc53e1ef4f2f14f9d55162c53e1624f2b14f907121bc53e21b4f1714f93093c3c53e5464f0714f95d52c6c53e2c6490714f8905056c53e0564b3b14f8b390c3c53e0c34efb93c807d1f9c7e601f4e4f14f9581013c53e0134e4b14fa49127dc53e27d4e4714f9b9938ac53e6c2417b05e807d314c53e580452b14f852930fc53e8b9411f047807d2ecc53e9284a0b14fa2ad25ac53e54747eb1fa807d166c59a01f4587161807d15cc57201f4583160807d164c59201f457f15f807d067c19e01f456f15b807d15ac56a01f444714f844514ec53e14e491314f8e45212cf963f88e29026e38e30f8bb2105963e3c5a6523148e4a2128ff20268f9a282a51625a8911392c4167d88f2a5984e3f10484060aa86b938ec84e0104e371918da138bc89e3c68bde73c4383049838138ace3625a4e2707683a9388c8726d14d730688d71150c00238885461509a19388dafe1539a0d380c82a0744dcf80e9d2e863a19626ca19936ec08a0d8a3be92b4da3017a2e24bda5f5364cda2364a135368c546158a0d9365e1ee83185568654d93155a08106ac23e67b81a91e3e32e729427709d878e1fd4bdb0df8bd9363e1b67f6855e8424cb70bf84b232d81010d5c3567c89e6a1579ec935ecdf62de429f3e18f8e5f7403700d829d0e2c0360e241a700d81a525ac03625a41df00d81dd217c036217436f00d836d1bec0361be416f00d816d35cc0366c04d0b00d9ac52d9c0362d94d0700da5f133fc0366ba4cf700d9e610eac0360ea43bb00d83b933bc0366134ceb00d8e2d336c0365ca4b9f00d8b9d335c03650b4cc700d957d078c03607841cb00d81c92d0c0362d0476300d876132cc0365b8443700d8435323c0363cc410f00d810d31cc0364ad4c6b00d93d530dc03690f4c2b00d964909ac03609a417b00d8179309c0364514bf300d9155071c0360714beb00da55d2f8c0369464bdf00da4052efc036914498700d89850a6c0360a64bb700da3592eac0368964ba700da2712e1c03689d4b7b00d8d09016c0360164b137259f5e1269f812bfc5662bf9d221209cc92bfc4b2121a0352b0cac2802854e8364ac315985567e44a8f2a384b65cd4a8f7da849e7ef4a7729d9fde70ba10d29dca76156856684d4a7780285627ec4a73155a079296dfea80585627ee48e794488e65264a4f6c3a42e65f492b00da48288a43a724a904a0e94a070499fbd27ac582133a331271c0368548e4633e8dde6134933552958d24aca4e5f7491701b829523cce16384979123bda3268d8c2123ad4c223a8a8a2a494bd23ad4c252e8ab6616484b1059641210c12682c417f05f807d) (ReplayFast.packedGroup 6 0x1669b910a4db3a6bf9aee1d4801a652411f005869e0498096045811e1669bc508fcb722d68f75047c6ce047859a6da411f22b8752006a369025c22a045843e4a8805e005869e1ad81261018c12303809600087a61669bc66ca9b926da88ae1d4875e1d397be5d79bea7098daa1b594ae17a9079025c22a045843e4a8805e005869e02581263459bc66ca9b926da88ae04792366a1411f2c08b06047422b045858105ecd460c34117005809604985ee1018b6e2d6811605e916a766815e44e822a08f915e26a81ab1358c3d05ec01602585ee2db8b5a4be89aa26784e60aa81a9045c0162db8b5a46f811613a9abe26a411700585ee2db8b5a04589aa267836a08f9d9a386411700591be17b84062db8b5a314914213589a27d587aa17f40172db8b5a0058d5a0fb89aa0458dc23d64117045812605e92a201780162dd83ee89781161a881263048c0e323a31200087a66bd997e6bb98c64e6875255094fe1c682921d243ef0fb859a00583ee6af8d5a17b84062db8b723d88c521348f0e3668cae4f685fd0fbc01635681260fb8f0632391690fbc3ee32380010fbc12600581164a8817a02086a21018b060ffa3124f6997e6c39aee6ca992a09980722388752052a20a44b802202888b90a4c01a42c417b1609afd045c0161a8812625284063048c0e2c1860e05e8c8e00087a64f6829245992a204583ee2658a326649bae64f9bc66ed8072349931e278a52644b4a330498002183916601786a217b8a321d49b566da99326d79b4227881fe22b948d28cc126000860e45992a20178c0e30486a21e985ee28c88ae6df9b8664d9b92278947928cd67218b94750fbc60e0a4916601783ee28c99a666299861d4874d28cc4064f68a4e28c9b623ac9b6928cc05e2db8b722dd8b5a1d48a32654874e64e4a331d4805e960912e454a32a100902e1d38a32697502f6e286d669f4a4f10180822c180be22ec17e016474f22b84c259c43ef6ef8eb26f1429310193da0ff859a4bd854631484d26649bae6ef9b4a64f9a6601c88e2099814a40b8a3105ecc8e0058b5a2db89a226a860e3568126101817a0a4916a3d691421ea84d617f429304998e26dc84be2728b76897805e4a888ba540417b00085460fb92a20178c0e30480161a881261e98b7689785ee1018b061669dd605e8156102805a028874e0a484be22b8a4e54082fe66b4293151805e6979b4212487520a49435293c8ae57c8f1a38390211d3c54663398fe63598b61d4848e1b5934d05ec0162d68b6e26a80021518406356859a0fb8b0205f915e3608b7a372817a3ae98fd05ec5463ae995a6e481f612f88ae99d412f3048bee0e1401704b801632380026ce81266f585464a8805e66d8b7605e990a8979b9e12f82fe22b95010a4c63259c417b04b80167028c8e0009b3a0499bd6151859a7118d2666d807225284064f699664c7912e46b88fe2789c222658eb270d412f3238002023812617b894a3048b6e2d692fa16089aa2679abe13981aa1d3802a1559281005cc8e252812e293997e6c3930201c91a646ca32e42f817a65f812645a92f611e82960a480166bd939a31484d26c8965e695417b65f81266bf859a6ca8fd649c412f323800204985ee1018c0e2fb812e6eb8546017859a4a88ffe7008fd605e9226408d7724a2862e5a7412f049894a408999272e930201c91ba425812e44e8246676513b1018b062db8b5a268899e314811504bcafa0f38c8e023812617b894a2dd913a45a8f9a1858d524bd8f0e64f940604b85fe1e098e144ecafa01792a24a150233238002023812617b84063038bee151805e16692a205e8ffe3c08b0e3f592264a393da644931e44e925240889e23ac999e26599a54a3cb06628928a07d9912102996e12497725a7528b50f862a52752272c18b6e2d6811626882464894c8f04985ee1018c122c18b6e2fb8b5a7668386323986105ed2a24a2411704581794a2c05e2be928677583cd4a1c62e18c969517bdb8e49e85ed3a3dbc66bf8e8e6f352837009c4666b8fca49c527b3708c3d49bc4ea3de51c747199d9496c5d61944a872a190b21d251f76b89b361519bd13b0d1f63b0a641493d6d61ec967d48ec1265c1500301790020498ee6318923a1af87be3fd8bde3548c624a3885a1a1500348e805e3b98c621ef81263fd88d23038c020da90021b2523b3c69239490d2428c79b1e1519ac9490c0021519b1948ecee60174f4f3d38fc66cc51fb06891f948cc52647c51fb060805935ccaea47e499b2668d7148bd62e1ec95f9456d15a743494f256894e85d400b0029b51489d9e665a8b0e67f521b02e8131464ce4e308515f2dd8b6e2c1915d036cb622da80d92c4e16286085667f14a8f4518b1204f89962b08a8e1279191463d18e7af442f6859e9e159842d2c4d1463488afe4758b1212685567dd51fb23a91f379b91f215585667e351f3835854e7ff418f2bb818d475dc961559cad10bc42e68551cb468805d471c54e66e51bf3548096)) (q (ReplayFast.packedGroup 6 0x3b5801d127dcaa12d849d2a2ca9e2a24b9b59e95a10f3cb0e0f34b5b5298d760f48e7d2b0c15e25a8e4e6c94a4f3a18e9280245f702d80be17d905e181407f3fc807e3fd4a3718986221d0462b18a862e1d04a33101840e27049fb2858ee50dec37a4689801251cd8e33085621569ffd212ca922ac97ed077c1de2518059031c0c621294b60399575278ddc62789db927ac1de27441e30cf81e121fc87e6dd49cb0238f990b8d19a20185561599f99035c0d68f482e1268c1a20608d09267cf9e393493f0dda31e8ef9df9246deee47585661539ce5212c0c667288491c3cf4a1c342bf0af9835242c37621b48b77709d9e45889b276e48af7db856681848a75a887b65b7484b03c823d201df0646647ff0498e2107bc96a07b47fb1698d991e9cc6230b8fe51d7c13e455800d1d3da464029a211d0c1da528471b0498ac10dcdca20dc9c71127c49e1329c911c4c40610e81c918de1be18da1a91b5c15e16a90268918e4d10fc3ea4008c422858ca5105c40635681c90ecc416428430f0fa89f906bc87606b425b0ec977906bc1ae639825a10f86d6261a4a62f181ae9218aca2979aa20c346d73e9841d10fe4a62f181ae92198e60968f4263a843e40aa4ca1708fa6220890a261443f639825a0fbce6239b898506bcc4a639825a06b8f0a3c8912906bc43e10581ae270815e2f18c9a3d0902a940a4ca39385da6e383ed15dc91a3b185750fbe4ca305a4860968f422f194423de8b4233b8d7e70541af2f18f423de98e6356825a1d887122f18c9a8a0a4863c2871a2de8bf23328d7635f8a5e30581ae1768a6a77b8ae506bd8e63c9825a3568f0a2f1a48621d843e8a08c9a1c4871a2de8a5e8ba876235d888e320a58e3608bf22068a6e1b58f420238f5a76082da6e385fe06b83ee1d0915657c874e3838ea275d474f57c9156408936e756474310f86d6921904e5dc43ef10587421d383ee455474f73e8fce73b47430fb9156559961218f949d0fbc4160fb88b284488b26b943ef0fb8e8683e42db0b682d24f380591c6cc823e98b9a3069b251c4c43e639825a1058b02110a40e34f874235e83d245a92a200586dd1c3cbc63de46d71059a9910fd8e62f187fe10f46af73b8ffa83b45ef8419cee8438636808443f3c691e50fbe0fe22da16d0f4cdf637789c10c3db8e2b9425b312a2820da869908fc25a502823e5f3425b0968876504425b08f904a505423f0769c6e506422b02d8059076d0060478a360479006105863a41092aa212411f0258806318811e3688f1a959868621687f904bcf1a1af8cb1047c0960478dae6408f1a38b411f594809721d90060e8401b2dc8b5a4be801a6f88f75006c11e0dc90c604785824be808e101836a04b801a1558002169815e16b915d006c11e0da92fa025801a2be80168ba9c026e49c2663f99ae25582fe55b412f0068afa005a2ea6eb98e22729bbe255956d047c23e049812d025c5860058b722d68f7a3dc94d23c68f91006c12600692f60478646025411f1618d520058c0a2db8a1609287aa3c39c15025c0963048bee04793260e1801a35489ea0239abe02588a616182421018b060fc81da45781823c68ee5025c01a16191be1ad8b722d684ea3dd401b00686a2047401b1018c12303808e025801a08a81261e9879e169815e170915d006c37a0064097025823f1ad811f2dc8b5a4be8f75025c11e00092fa2be80168ba822a229823e7009b9266b9b6a3c09c2663f86ae25582fe0258752551423f1608126155809508adbe21b0411f160808e10185a6057925616b8cd23c1915d025d2fa2be80168ba8b722dd9b7272e9bae6d29bbe3569be227a88a663889ca1c49a6625586d654c401b3048c0e5af40170498afa0059bde0479b8e0058a0a08a84ea025801a6ca422b2db8afa2d680160f48a0a08a8db232b422b2be825e45a411f005809e2be9bde101811e2828b062d68182283893e016411f2be80166e39bdd045cafa09740970058a0a183809e2be9bde35784062c08b062d6916a283815e016893e35e90c1006c0162828e060278afa6f78d5e1018b022c18b5a45a8a0e0579b1a016893e35e8e8a6cc40173048c0e04980161ad869e045805e4a8822a04780960fb823e6bf9aee533857200087a61d497be5a087c61c6801a460423f04980161ad869e045811e02583ee381843e1018c122c08bee08f830e13084be1238cbe41e8d822de825a17b852e52b425b096990917bd23e17a870d0c3c23e047809604592a201785ee0c38e0e5a3430f04980161ad869e045811e025874e0fb423f17b812600586b61a781164a8811e02583ee0178572000823e1d3969d08fc05e13084be1d3980a08f830e6d59b6263389e22659b5d08fdbae08f98e227889966ed474f22b836a67643ef6dc9b9e6d08fd60c38572000430f1d482931f18caa460411f04580161ad81263038bee1668ffd025c0161a78b722dd80961c3871204785ce000411f005869e02586ce08a81161ad81260a4811e) (ReplayFast.packedGroup 6 0x13689c20578a322989bc66f280be69ca446016899225c82d21638f4a2e444db0499dc67f88a622c29d3e01e84da15aa0b68a8912e8aaa32a3a7a1b614aa04a6b59a8286f898285a8d1e86a84b601da21514ac1267a1859d136c1263968b0a74f844e2cf84da13c9f11113c12611384f228ea1bd136c1262c29d3e7719fe2298852a2cfa1be11e84da347a04a35086ea2078d2d350c12611e9dc68129fe22838d2f86a807669e4b0b03781267718cc67f89d3e34b81fa86d8b0a15aa0b68a8912e8aa950686f80fa420a1a92c2c12674f9dc63318d2e07ea1b67f880662989aa22c2812611e84de03ea04a5bba1a92c2c1267f89dc674f8cc634b81fa7c88a626a8847a0da9e4686d8066029a1be347a16a0bf842632d9102252895642fa1aa2458b0a8244d2f0498a6200a81ae26b840218e4cc70498c8f00a83ea7c8444f0498a6211380292c0cc3e15c4a2b28a8e7d2a1cd3e45f4a6304989ae0f9802926bc1267c84923049894a255892286a422f02d822e8d948ff088a34114fc1261a5854214f48f70498b02150840e37a8b791eadb2648e470b0499a1a6eb993e6f396f269944030da90610f3cb6e37787aa00598790e7dde60e79ec5088c126378959d041c12650c9da903fc126100a10e01a80de23d80fe09182220599dc2501908a46a93021c240ff0498d2e3bc840284388f602389ae82c854a86f80fe3e6836a5c89dc279081f60f340ff049806a03788f61018a16276a1b2059820223f91ba425810650180fe0bf9dc20289e4205582b526bc12602392d20da89da26b9e41100c4021339e99100c126298836a049a0462a1a1c61009dc202a806a7908b0e0a590b28cb859e112a1c21b685c68654a8704986b61a89e422a1a14d100c12602a824202385c23e6a196276836a1b685ae79082fe581844a87191121a8a2ce85393de1004a630bf870b0da9e410edc1267c740c303081263fc81463d081c640785de0498ff20518f424078c8200a8a62270916a323808e3f28cc635f8d420d4870a3db92228fc84ee55997fa0ed99620d789091c2c126270808e1c24cc70498ff22ad4a630498ff21078145030c1263fc81c653281462fd8c0e3058c1e03090163ea8fa63e88e2a3318d8e6a8812606281960928226298870a48c4d8f04989c230f857535fc12600a87ae1dd470b1c28445350c1263fc814635081c535cc1260ed4d43049901632085de1718e6639e916a0659dfa0ed410f38f810d0d5c1260d54cdf04991a12ffcac20d548d7235950d127c49e72a8bfe5d29c9d2ffc4ba49f422b01e815608a4b3f08e9aa1275c9fe2754aab3378cfa3908a311dbc126159806676f876e810495b86e8566800483778e9e0e79089b2791476328380924b446df3528435144d97658b450b03a846d119de0a789854e792443737a89110dbc506119850a10e8ba610d41cb13a8f6d071c0f205140c331a80c106fcd3e30940f303ca2421c481ae5328f2207240f33dba2421c4836e06b94ca1d89632049802a415904a071a3863e8851237b96463678c2631a8bf21b78d0e35097fa344818e2aa81be5849b8e90a9ab2559936e03c906e0a19dd64cd8af27fd41bf412905606b97be3e081be6e39ab11d8e3862fd8f423c7876266641bf0ce81be39e98191c4c12601781c60638416101a3863e8851237b87110dbc1c68e18fa21448dee0db805e049818e10184161c4ccc6204436f04981ae89094ca8e1851220d87126e39dd66ac83522a9895a0db86de1b2495b89081ae0d49ab200a8b32532895a2bc8f6e85c8ef260b98225fd8fce4de495b2d0a3851c4c1c6063808e1c485128e181ae89094ca071818e1b79d7a11146df3e88dee31a8bf21b7483706ba24253281c68e18fa21448dee20d818e1ad8cc63db8b421b7483706ba24200a94ca0718f428e19b8e775836a6ac83522a988365d88af231a8f7920ddf3e7cb8fce228982d1ddd0565f441c7071859a06ba242071805e8e1851237b895a2278e41071e24235f418f8e1851237b96463f781ae00aa24259189c246388a2063877607188362cf97b920dd64689087761ec961220d97820728bfe3c89659071c1c66a8861207247774d987b24eb418f8e18fa2144818e27081ae23482420da804e1b28f222f88d71063c1968e18fa206b85121dd88d20da869a1b28b423c8a4e22f8818d35fc89e271495b6e3812605196464928a161448dde2448f1606586126a88ec120cc832753a1d6255a1e120cc832752895a8764833254883125ac96a464499b6899ba26c88e826cc411b0468999349ccd23d64d1763f85626384ccb81f85568424cab15885567854c8f32a8c8d330c5467394cbf788854678c4cb32d18d9215885563aba07d2d1ccb23af8b4532ce1b23aca10932be11286f8e9a8724c8f82f8c8e8504cab82f8562151a0e5323c55682249af0bf9605048c09e41fa5968ba812237089ad310ceae3b2a111302d5720399a59157c55e6e54a5b3ea8e4d157ca5a159855e846401f))) (q (q (ReplayFast.packedGroup 6 0x6f2873e0d2a26217185f217a85de8449dc6812a0b6188a58202b814a44b91368ca909a98681c23588a29020c1260208825015c1262098032004a1ca298805601781ae18aa112171a19a02580d60f28765025c126004a1ca209803206b8a62015805e18aa11216c85c601bc7ee18e4057049847a2098a62186a11221d9aa100cc12600a81260258032844806e7719f220d7805632581f674f807a39580128728a626f19bca02780ca04d8ae602e901261740cb049806e771805600ca11207d9d3e2659e75027c12600ca11207d9d3e01580128728b5a79d409704980128729bc66f28c4a00ca11201b9dc67c8835e898805632581f674f807a3958a322988a462af9bf639e8e76308a4422ec813602e8ee22de8432270992e3369a2901bc12601b80830f29f2101bc12601580128728a523128a626f19bca05589d67c88c960d79b263619de1015c12600ca112004a1ca86d81fe0809dc674f8826395821e17889c213b8c4286f40330498c8e049803281280128728a6216ca0b626b805674f80aa85a849a01b9aa202584ea023a1be0208d6a3e69dc60daa29e791911e01882fe4248102252895605a40970498a620159d3e01b9aa200ca04a85a849a004a1ca7f8850201985c6172a19a77186da07e930686d911203e90fa86a8d3661d406f0498032812a16a12680aa004a1ca16ca0b61609fe201ba1be0259dc6170a19a1b6844a4d59111025c12632e81fa86a80fa86d4083049805674f8032812801287289da1729dc618d81fa283a1b501bc2a65414057049801287280328128a620159aa217185ca11e84f2866a16a771a1be22a86da19a4057049801287285b282d8582049801287280561729dc5015c1267f8a16a120a40100cc12600485be87240130498a62004811a015806e00c84ce3239aa101bc0560468012298806e133809501bc1260274057049806e86da04a01580c900cc126844811a01ba1b60048e5a29881fe080861e0239dc674f9f2205589ca02d808200c83de0f2960a91240970259aa1015c12608b9d3e01ba1b60159f220da9e46018a16a08fc2fe03d422f04680123968a6211384e66a8416b8c0a1a9046c12601ba1b60048582032cea6844406f049806e027cea2844408301780821018156272809e92ca68621983c624a409f04990d691283da046406f0498056004806e13984ea133a16a74fa1be8129bc202a864244791224249202032809e86a8d1a2558da5027c12601580120278d5e2488c5679186b6899a1cd032c126004806e1399d3e133a04a13a89da283863502fc2fe1cc409704980560048a62368802a02581ae5144057015847a01bc01229885823319aa1015c12685a8126004808e844805611e8e5a2989bc66f284c212f848e86f9d3e8128b021e0923e69c86022f482de25d87022e4405704980120159d3e049847a298806e844858205a9aa101bc126023847a131849286fa04a032a67a0b98409015c47a0048a620209b660498e5600a40130499fe202f801201b805674f80b6049847a2b8a1be12da169015c12612a8486015406f0499bca6f18a6202f801201b89c205589ae08f9d3e28c822a08b80b6176a19a0b4a04a35ba1127f89b8e207a1aa10890f68cb82b285a422f01e836a3df835e2b0890a1e4834e09ea6862ae822d08fc1260b4a04a02f806e84480127f88a62019a2ca08f911202190fa16343276c987922b042d304980be01b85d2270423f049806e84480127f8a2ca8f384e105ac12611f406f0499fe201b9d3e019801202f8a6216ea04a190911243e84e2163808728380923e6406f04980be02d801201ba1be13c8ae101bc1263968a39004c12602f9fe285a80121298482015e11216ea049004c12602f823e74fa16a02d9fe22989bc66f2837a791806e004816a14a859e34c841a109a1ce3438d3686a898a2cd80863248b222c780560b4a58e0c9835e33f459f04980be174a04a7f890f68cba3526fb452b0499f85004c1267f8837a791806e08f9d3e3969f120498e5a270844e298801213c90f66a88419004c1268b6a32e02f8e5a298a0b6270844e16e84f28129aa2004437b04980be08f9d3e04980b60da82aa198821e0de89c1106c1261069fe1136c0661e390f6106423f049823e844a1b60499fe202f85ba8128486019852a03d447f21d802903dc642447909202a81022ac80f502fc4da02f8126844823f049847d02fc12677184da84480be74f81f67f884aa01980a62708a6208f82fa03d908a43e84e21d8858f674a1a908fc12677184da84480be74f81f6298823e14ae16a04982fe50e44e30499506108a1be03ea1a902fc126136a11202f847f3a9a1b502fc1261368e5a02f847e1388cad11fc12602f847a13689c27719fe2298a04a02ba24e44490fa14a8126844842286a80fa79d40bf04984da8449dc67f88a6202fa04a02b847e893911243e858e108a1aa2608b5204f458f0499fe2136a112812847e77189c2298852b1d896f286a40bf049807a) (ReplayFast.packedGroup 6 0x230c12669a48bf0499bbd225c126811488b0499fdd21dc12676e486b049a15d219c12674c485b049a0a920ec126841481f049a145200c1267c547eb049a1a51e8c12680f479f049a1a11e5c1266eb478f0499dbd1e0c12686b4767049a1b91d0c12684547330499d411c8c1268744717049a1c11c4c1267724703049a19d1aac12685b46930499f251a1c126813467f0499dfd19ac12668646630499fe518dc1267f5461f0499fd1186c12679a45f304989c117ac12678e459f0499de9163c12678a45430499afd14ac12671a44ef0499d05138c12678f44c704999d9130c1266384387049838512dc1261e8449b049879d125c12664f4493049a0e9123c12674b44870499d39120c126843447f049a1c5113c1268594433049a119108c126751441b0499fe9105c12680844030499fa10f8c12684243df049a0410f6c1267f643c70499e410e9c1267674393049a0290e0c1267a3437b049a02d0d6c12672f434f0499ec90c1c12678343030499c810b7c12685842d30499ef90acc12673b429f0499d9108cc1261e541ef049a0ad063c12681d417b0499cd9056c126716411f0499d8502bc12683b404b0499d0d00ac126270911619e8bfd002c02a191804a4bd800900ac04a00a812e368402b049800a0128c4e0d79002285924a00a8d52317805e40f905249081263b38e9e47d8f4d012c126047804a017800a400854202780ae313411f4928009012c00a492804902bca1628783160da951639286c9012c646049800a40080ae012818e07b827e234815a05e811e0e084523d483a622f88661c8830622241ef4008c5e06883821a4418f049804a453417b05e812600a805e1ec800a40080ae0e9411f049802a002900202b805e04787b20e9817b21a8711047c04a047815b0aa8bd619f411f049802a01295b2193800a40080ae2cc988a017893220697de49394d6219962649987220e082d1012c12600a800a40080ae01788c60f683c60128932493811e1ec96261c4989620f88021c8818206882d23d281a5047c7120e9404b04983c60f888c600a800a40080ae017889601287b240d871248b8302521404b0f888c6002900202b805e225804a0da869a1b28d4a0568d060c0811e537404b0f188c6002900202b805e4c6836a1b28d4a0568d06222400b049805e012990205e823200288c60f1829e063888a049805e00a88c6463864606382b20f883da22583a620f94de0c08d02565891a03981ed0acc1260f183e20f6805e22587b240d94865a195fa55480e60c08d02246429f05e8646204400b04988d205e829e4be8232640805e0ac886a00242b34be82aa394400b1148f863db86b6002429f0a98233049817a16a88d20178fde33485aa5d18f5a16982320da8ac21ae8b762dc87167ea422f049822e0049e1a1529e2905ec12631383c605e80290a6c126825854a83b417b0499902012916e1aa88de2cc83da206805e225886a21683a60e8888a0c087b205e8aa22f2427709d8cc273e42771558562734422f32a8cbd07bd6861ec96dd05ec7b20ce99fa0e488c28a48eee27c958503cc74a44f8c55012c0f201281263188f32017404b049804a237812601280f2017817a0c582b105ec1260f8804a0178b3203c8fde76682de0d783760238df637e88ce17692ee15d8dc22bb8c65012c05e03c823205e801a2b0804905ec0f205e81ee1b2417b03c817a1ae81ef0da804b049804905ec1263c2823203c86a605e8f4a012805e2b08b76680417b049805e16c82767ea85aa49d81ee0dd88d103cc05e03c8cde04980f201799020a78f8600a9a8a24c800a1ad869e05e8f6d03cc05e640829e23183c603c822e072881108bc126017829e64088c60f180f21a8841608b92fa0e98d963aa9a0908bc22e20440f3049918e03c802a0e987b20a6429f049805e23286aa23788ce00a83da0da881a216886a08799020e889320b483a618987b2589989659d829e3ce90ea43c90aa4a7900e3a18e9e9818cbd0b7cd263f7421f0878556151a0f90b4d7a21ec97690acd1162b042a704991c90a6d89620f962508be28620e421f81c856282840af38d809f100812602b822e02788d206883166e38c5a21686921a183623f8821e8ef409f3e7809d08bdb8e0658f1a1b2812e0da9aa248e421f471800102bc12602b41ff04997c9070e0d21539ff905ac35a4528b9904dc1267c6411b06081a238940d70498a1627040cb250849502bd1a26e3409f0498e39025dfc6827a18676c9e36886a181020ca9247a406f0498aad015c12679940330a68279004c126298808220981ae00c8876015a19a0358012872809628da11216c806d025c126298808220981ae00c8876015a19a035834a1fa8639015c1260208a62209887600c81ae1d08bc601580128729bc66f2809622486ce3d285c617c85ea1778a328449dc6812a0b618880ae052838a1128b92444911e362a2c642692460708dca28a40970498a62209887600c81ae1d08c4a01580128729bc6)) (q (ReplayFast.packedGroup 6 0x2597e109bcf42933826e3fa407f0758256410810e0208c6271b8bce4fd807d095d056075c08271b81d6020810e2ef800a11641d7002810e4e88bbe020407f3c6807d04fcc82110901e8c78bb5043c10e71b8081043c08204387de2bc812e203800a411800a04f81d5043c10e77541d71d7800e4158c09043c08207f8f1a39187be73c889e2f7409795980830029ab20208a9e00280966ac80822a983520518a7a2a5904e61fa2ba61440970029ab20208aa60d481462a28a7a2a7a2ba6054083002814609591e6071808220287fe07582aa04383160e8a0f610785c26a8901616a858202541d70028146071888e0c3800a0209ab2051905641383ae58982c2532877643b833a2cc90e262f82ae3c28f22075987e31b8f8265c41d70028f223c2825605194ca0ec8be207583150abc00a05182568f5408300282ae0c397be60b808205181c62068b3258c888e002956660b96120ce83210abc00a412814609591e63d094ca8f58f7a34f830e1dc82ae9328cee2d08dae7389ab60bda1fe3a1a2010e8c00a05182563d094ca0e8a4ca3e98fa22fc8f790e8c00a051825647983be0e88b0a60085f10f0c5de17c43bf0028146071901609591e63d08c82532926e0ef83a202383c20f58eba7048e7a45e43d7002837684b9b1a2e19b2645ea21e7758a5633d83f10f0c00a05182564799f3e3ae9ed50efc08220287fe83d43a300285de07142570028146465800a2f38b6205183a209587de29985250eccf223c28be29328c161be42570028bce2eea4ee0e881463d09ab2071882609583be51f8d5234e8f221848d120f083b23f2a00688184ae122a13216da0650f0dff687e84ae122a12616da059095c00a2f38bba93b83a26ac88263f383b209587fe85d42570028bce2eea4ee0e89ab22098fce0ec9f322f58b960f082550efc00a2f38bba93b83a26ac882687fa18222c83bd0ecc00a2ee8bce4db98be23e83b10f0c00a071881a3aa8e0e60b97be55997fa2119216487a2924709676259961203a83c20d443bf0029ab6412936d0e8d7620e881d50ecd05661443af415958d0e8c00a0518bce39e8add075c00a05181c693283a22d888e607588810e8c00a051a4ca3078bf64798176775824a09180c229686b20e1431700281465328aea2bc83162d0a4c90bdc00a05191e607194ca0bd8aea2bc89360c5a4ca31a888217085750c5c00a0518f425328e6239b89863dc42f70028d1205191e6092800a77582466779bb10abc00a05181c6223800a051882641297ba1ec91e60208fce3f28fd23ef9ab2583833a775800a583956205194ca0d483f22909f5a0fb9815020c00a0518f425328bd602082aa1f499228f5408300281469328c1e2fd82ae095830e2f591e6071881a0bd82aa24883860f583522ba9f720c5904a5ee960e605833a020431700281c6206982e977a15658442f700281462f591e607194ca0aaa4ca3078c162fd83860f59a6e17085da15d85f231a8d460bd430f0028ab50bdcaf21be40472c0a025002c00a193804600242a71b686d20e4400b00283ea0bd86460a983b216a830d0bdc43e002405f7658566776400b01787ce002405f00287d600287da0bd860a017800a21383ae56c834a0ef8812191885612d836a16985b20c586ca05b8a5e2098f5204f8afe0e884521d380e66179cb23a785a10bdc00a0eb805e21395b20d2860a12683be204864621584b60da85a626b8d021ba802e205882619d82f63d483a211484a22bf80e60c586ca3d98d3e31c98ae963460b017800a21383ae56c834a191885612d836a1e486b912dc3be23484b63038c023e788123d483a211480e62468b1a629813e340860a2978f11204c89e24443af0eb80091d3c13e1d380c662b44cb298821e36484ca09d46472049746213800a19183b11fcd73a29f433328e8b49059cbf21fc8cd60cc412704981652ecc12632c4b470498b45256c126256483704988352e6c126345446704984652e1c1263324aab0498aa9278c12627848b704988b52d2c1262d24a3b0498a39201c1262014b770498e8d157c1261574a330498a311e9c1261e94b5b049911517bc12617b4b53049a27d1abc1261ab407f049807d0f4c1260f4487f049887d2a3c1262a34b3f04990fd2cdc12645a491b0498919128c126128468b04986890b8c1260b84b2304991452c4c1262c4417304981712c7c126456431b0498319199c1261994b0b04991f12c0c12645d4aef049918d2b9c1263654ae30498f312aec12637349470498945010c1260104aaf0499459202c1262024a770498a75014c12601442cf04982cd2a8c1263484a930498fb10efc1260ef4a630499755294c1265884a47049929128ac12666549f30499a05270c12676b49af0499741264c12666c498b0499f1125dc1268a249430499a0910bc12610b493304999f51a5c1261a5492b0499795248c126627467b0498679242c12699048df0499fa5234c12697a48cf049a171232c1262e148c70499f69) (ReplayFast.packedGroup 6 0x1d881da0c6910244190be46d84a60c884925f180ea0b3432336081da2a18dfe0c98321129c58e20e8012376855d0d3c1da0da83231748a450b3c402019858e0c6910242f80121008d2a01982ce043a33632d431b004a30e100420300485f201b85d61d08e8229d406f005828e17c8762080809a0488666105806e07680120c6836a29185e2129431b076809a03a858e100806617c80128d390f6440a32e42f82965f18a2a1248d3e3b78d7a1908741080c66610580aa004840234a80660a385f2057894a0809aae022858e32d82cd080c01603dcad220940170a381da0c684e20d3836a004801619985f208085e216384021d085d20188d2a01b841602bc66e19040170a381da138834e0d783760da86ae252801228c801611c83221e5822e08080621858c3e135825602b829a10580aa03d80f231587421a8908a898843246a8bea2a683162ce8839185c28e07684e20d384720c88bb2004434f0c082020d343231ab828e076831a27285e20d785d2317801628c80a214d927a049832224344e31ab894a0a381da0c680120f8a41e04d8616152836a07b84e2178876617483de02aa2ca447909231582dd1abc28e076809a1898ab20f8428f1ab828e209429b004879608b82fe0a647bf62688251e5c2b215281791abc826091910d043c10e02b453b3118825130c4c21e5895622f44bf0f9882512cddde20944a73a1874103cc58e12480f202b40a3057896a2b080a10edc3020ed895620041230ac812212044632f0935d0e7c39e11882b212c8401118c4be12983710e7c04a28184aa02b43470f187ea2c3847d0b4e2961de9725095c6ae4be8aa1048c95620e411377588fe0d940a30238a322fe8c123018c1e0d183420d28baa14e8cd23d6880e028836203e811204891dd028c3620d1834a14e8cd23d6808e28c8baa118847a028905e0b4839e7a29ed27799c7a7b8a24e01a911242d97c60a59ec21a88255167c4161d0a24e44490b65f1829612486a228a42d30b4809a18981da626807d0b4c3460d2853a3348f5a023971628c8baa306834241781de25282d21678196044a4862b7459f40187bd0b4c83e158881620482d216782fe0c0483f6d48812205c626076481325281960448ade18881ae110480f0d1808e0d2853a3348f5a28c8baa1188505202c7321e089561c547ff0d687a225588951f8c83a29ca129049c9a60498099131d9ce131856267c441f11187b2107463b2558099076c1da71b8639076c07e07692ca36e863b1f686391f7c87a09a47db06b807d1f5cbc202647d322382691f3c94e85f42bf0b982d9002c00a0af462b00286291efc00a28d479300288a513dc00a13d425b00282591ddc00a45547730028e01162c00a16241470028145074c00a074416b002816918ec00a18e475f00290391d3c00a67746fb0028f291b8c00a241447300284711afc00a4eb46b300293b119dc00a4ea464f0029aa10fcc00a0fc464b0029785191c00a5e0460b002980d176c00a4e345a3002981d14cc00a5564527002969112dc00a60a44af002955d128c00a606449b0029825122c00a602445f00295a5116c00a5a7445300296a1111c00a5594443002956910fc00a540442b0029671107c00a55043ef00293b90fac00a60d43d700296110efc00a58543bb00294e90ecc00a22443af00298310e8c00a5f0435300297bd0c8d72e8ee40ef312807d031c09a03180ee07643173b68eea1b0430f26980990abcf46366417305f8171026c07e06b82ae01f809a0149855026d04e02641a721c89760699a3a2688b9d0abd04202640533c686be014409b026807d069cf4a21c877e14c818a069409b0028bc60269262522409b02682ae07c8bc63129759026c00a06b864a00281ae5ff809a3ce88da5dd409b002a43a57f98b25eb833a0ab97ea395955606b97fe51590e231d8f8e4e1883e02697f204289b62e88af651b948a11790f24a790e60b0900e2d58e5a3a8892e1b88a690abc1ae002864a0ab8abe92342af00282ae06b97fd0abc00a90e95fe777948a39595560ab884a0b081ba09397ae31290321f897f90bdc7b200442db06788b90abc00a5fb82aa61081ae41098490aacc8a01f426f0b191d1095dee610a9de5075c57e43585fd071c33e0ee413b0d288c904bd2a21b2410f0bf834e0da858d030c58e28a82661a88491025c0f61e840830b0981101fc00a025813a01f8f2234e80c101fc00a020813a025814627180c23d98c82532807e04b810e1108cee36b8d829638d12065800a9328b423078c161108b323179aa2068a4e238a8f5a0b68a8e289410f00280820258146271810e030413b00281d601f80820518f4299a81c60658139075c00a02081460258f6e01f94ca060812e3c889c63c281d63388fed075cf223d0853a2618cde35c8f5a49b84ce39c8b6504bc00a0208ab5043d4ca64840976e3807d020c07e3cf807e07fa56604b8e3231681a21118ae2027407f209808204381d609590422f3807e1eb826e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7911a20d917202f4057005801e03892fa049824a10e864d013c86a26c837900bc9b20cb83921a789c1007c01600785be005801e16c8062021891a01580aa00b8b0a09286e2076804e11e85c636f8b222bb809a1b680ea112911a45ca40900bc01600785b2018808624680e2004802e254809a27c82421938dbe013c01600785b2021891a2cf801235d80e207685ca10b85c62c881fa2bb8b0a27c804e284882631ea42206b8e69013c086013837602288aa1d3408b35d8bde649408734e809d018c01603880a100bc6361548859007c016038802e049801e057833227e8a1614e899e4f08799016ca1227f83260e1402f00780e2005802e193847a137805a21983721cc835a01d8d3616b8095016c01600b864e137847a00780e216a85ae016808601886621e0871288486aa1a1870201980a61b6866e1124063193847a13785aa0188a06231861e19086da186911a0da917202f867d018c64e11e84de16b805a02180120188382190911243ea34d018c64e11e84de16b805a021801234a8066018870a69e864e11e8086004a34e44090be0da84de23083060de82fe2b0874a24585360e489c236b8a85018c06621d80f60e9405b076811e0da80620048dea34ea342276808a07e829e0168711022c9921e783da0f787665bb878d018ce0601883da214876e1d9406307e829e1c489e2016c87643383a500bc016090824a063401f0388016040811200787321e0802e01682421a4405b34e8d36019864e01b847a2768a1602b876500bc0e200787821cc811204080160498716202824a28584ba026806e0168d4a11981561c8401f04481020388016018886605e8d36375808a049848627e824a2858d6600b89f601b8d4a10881061be85b616e804a12387ee056868e05284ee2ab86d200741070188016038810202280a3049824a140864d025da7a056408b038886601d8d36005808a193847a137804a0d69a7a109815a43d85c28cba352123408b00582420c0406304481020388016022812601880a234e8066193847a137806e2768106025879e0f78d3602a8736893409701981060bf80960198d3602bc95211d406304480e20228126040801606a8d36028864e11e84de02b895202680e20498d3a01b8a2201840af01980ae0f7418f91b8825022c1120388a1601b8d4a022818e06ac5ea0da8801063c27e1b2408b0408112005824a2858086193847a01b8d4a022827e06381563a4847d063c016285806e27e853a6be8d4a09281da02180e225280ea25582d60d18e561bf84ae4109589022c086038808a02689560f1836a0ed408b0388a1601b8d4a02188262f0a2a5016ca1600b86ea391836a022805a3e681623cd8961055d0da34c4113044880504dc46202641031988102044ce86004410303886360dc80160408126222824a2858d66193806e11e8d4a106861a0da92b219f410304080860f6410334e806a044829e08985ba193847a1868a060da8101044c1fa03081d9041c2de21a86aa433837903dc64234d866d027cf0e0278fc5028c8262f180a1038c136026815600581060448a0e193847a07680f6004818e16c85a616b81aa256a41e0f683de1e380e247641ab0268ab2076418f0768ab22c241370448a0e2868061047c13607e811d05dc01a6c941570448826048d1e21fca2e9044dcfe02481064b480f6076891a3e6842e07e8b0a0049b7a3aa8719043c01226285b22c28eae1c6410702481061ef84b22474107005824a12f877a209410319f823e23140639138825005c01601880f73538a1e01b40f326a8099018c82600580620308d3a0498d4a3548366088a23a05d8c7a62694721bf8ace0268e7e130812220295de3a6924a24240c30658111028cad63bf8ee5018c0629298825018c1da00580620218626048883a005808612084020ac8a522858ee6088a34235284320289aae0228ef616340a30058a163b982228d08d4a10c8fba0768156291836a49c858d021ca1634e806f8d082223b940630058a160238d526ab84728d083ce15e40170a3801601b8472028806206a8202021812202680f203080f676640f3080806e11c80a201881aa021812202680160a380f627240c3080818e041814a0ac80a60a381da29183fe021806e11c80a201881aa0da80c213282020ac80a6021883a01a806e11c80a201881aa048810e04040c30ac883a01a88e21209086422905a46a80c20cb408708082b201b80160a381da0218a0e1d88a0a29181068c09bde11e836a029894a25ea2b21a880f1028c28e07685422e68b3607d84961788b75018c0a235c80a201b808e005828e0da83760d7886e0808062095850628242571208416004879626c8839018c0121e5820210580aa08b806201b801628c80fa35182560a68316309859d080c28e20540a301b808e005828e0768a321d89d9a2768c5e02885360d2886e3eb82022fc8c3d080c62617b406f0a381da189839e0a38b5a19e85f201b834e163820219984020198016) (ReplayFast.packedGroup 6 0x6ab425307c937d092c1f20fc424707c864d076cace076419706581d9090c242076423f09281d908ec252076410f0f981d9035c10e03542371f3830d08cc35e24f422b717830d017c05e1e3422714483e9088c8ae0f7420316c86d507fc03a17d41fb42b801507dc0ae10741eb09d8015079c0ae1e440bf02f8569029c09202941e302b86dd06fceda06f41df02b8435075c0ae27e41d302b903d06ac0ae1d3418f02b8f2d062c0ae3b9417f02b8f1505ec94a2494177252891d026c97e026416b2608099056cdaa026415736d8099051c96e026413f265809904ec97a026412724e8099047cbc68fb867262041130ae9469041c0e618f410344ba2aa42040ff2db9be503dcdc202640ef0268ada07640e32b48099027cb8e2e2809d035cb4600440cf3648012120854a21040c7395807d030c89a1b6825902fc23a3df40af014807d029ca0e8c240a31eb8015027c5b21fe40972e18929022cac6026400f14b800d01bcbae2a08b1500fc81a074a28605a403377581d9003c5f23788de60f48cfa022800e98c806e0b68b0611c80ee308400f0229dd633e8ce233c85f233a822233480960d8837e00380322c1803e321a32100cc032025836a0df8cfa3388cf217c808a33a9dd60d8819e05f8de237983d207788ea2ba93e500cc5f23798de2025837e0d88b5e0da8ca1003ccf200c800e025836a33e8ce217c808a33a9dd6067817e37983d218083aa0ec81ae0768962437409703b808a0678cfa17c80320038de237983d233480960d7807e31e882a6c98b06028840a02785f9028c602027c13e0ec403f00f8b069a08c7e8c840970e183420cf807e022819e00c800e0f4809e102809617e409f00c800e0f48602025c1ae0ec408b17c8de23798ce2334809501bc07a98c8ba900cc06e00c923901bc0ee3388cfa17c80320d28cd204e873e3788de60f48dca1f98b5e1a982720b68472694a6322f6825e000851644ba2aa62a808a66e403311c834a0dd806e33e85f23798de22d780321cf82220f48dca6c9994e2c1800209782da145a63244b91328aa918a027908202298ed027da0e1ee8669022d35242084aa419406f17c8de23798ce233488f61a58c2100cc5f23788ce23348c5e6e38a1e035819614f838623d8696545400f3388cd2003834a1a2400f17c822233c8ce23348cfa2178de237980320038c5e6e388f61a581466c98ca5003ccd217c83d201b817e067808a33e800e0b98229003ccd217c806e03080320888cfa1b38de237983d2027800e00f8b066c98c8631fa681003c35e0dd8b5e06782da27a840a033800e52a88ea6608c7a653400f0d7837600388ee11c835e0dd8b5e6c9994e69d9c1a09781ea34d9bf9027ccd217c806e06780c200c8cfa0f482e60b689ea10280ce027800e7ac9ed67d09e727a584aa136409f52a88ea2f082d1025c8f61a587a900cc5f22858cd23788de60f480c266380326c9809617f809e07995ee2ba409f33e822227e82bd025c5f208889fa067817e342403333e85f208889fa067817e33480c207680322858cf2338885e1b38de237983d22c18afa0b681e2077825e11aa6322ba8e56027846a17e881a98c86328fa8095027cc122fb9a566839b326c3907234d81e9025c42a10f852611786f2114403317c8cf23388cd233e885e030862a11e85f208883d233e8cd203089fa663817e067838a0258d0a17e809e075a63291193da08a89722f48baa1bb8031027c47a3388cd21948dc63d2898e69599d66314097067808b34285fd013c07e0d585f205787a60da86ca06b808a199801611c85f22d68ac214d8e560138a322618f0a025809e36a877603187b6235409f29d8bc619985f2929876216289325ed8639025cbf213f408b11c85f22d68ac214d8e560138a3201e8bc60158f222618f0a335921a021cbf266840570da86c9013c02a28c804e30d85f205782b61a086b9013c18a065803e0d58236091801619989462cc8056026a4ee2548932158804d015c5f20578a327238bce660404f24c855a7fe402f4d2a1fd007c8320c34017013802e005801e4be8331013c016038801e4be81263548a1601b402f038801600792fa049802e3548a163c3402f00580e200792fa049824a17185ca16c864e133847a00488b600b886605e835a1218dd2052966a444a2c646a85222ab86a21a78422376852900bc01600780e24be8126092864e13385b200485c62ae806200689f211c804e05d8bf6307802e3398f963ba8fa289e88261c182a690888f100bc01600780e24be812616c89f20158472018817637b85c6101912a00b86a208c81fe3ed406305889d500bc0e200780164be8126092864e11e85b2133801227c804e01880e2005801e4be8126092864e133801216c85ca22d89f202985c62ae802e197836a1b0402f038801600792fa049824a19384ce004804e11e802e46991ba8cb909648387fe0e48c561a78305013c04e113402f00b80631fa80fe11f402f004802e1e8881e48386da)) (q (ReplayFast.packedGroup 6 0x36400b002812a08940db0cc80da03e8eaa75d84ba80440fb883a1f275ca0de3f388a21d180e61118c2e0ad40db3a48e861969d6e83688a2402874603982b61da8441035d2123a48e861958a4d030c0be16f849d02fc57649685f1021c08601e806a01f808a0388c7a026813a0108c4a32880be003857617c9dfa024836a0d7964e03081ae064a27902fc06a01f813a3128ca2024836a02f40c358f8b5102fd80201a807e03881ae02aa2fa2d440ab027851e029d032114409f410904e5b7408701f806a04e809a2be8b72038971a3da407b01a807e0388116312808a31e813a09794fa097836a0d782328ac8fe2653406b01f8a0e0249b5a05d8d56646404b022807d011c1f208e404301f80424a883966f74043048807d001c04201a8582010806a001856a73540070119d220279d263a29d1a3a09d1e0019d2a0128fd6727804201a860e02198d263680fa745908243d910201ea2da46289e6277a2a21f1820e1d6875642a91fd027c06a02785c6744409f0119d220019d2a0128fd6010806a16c85ca7359c561d19bda0614047010859201a404301a801a71f400701a8086012804674880067358042091856672784ea16c9d1e3a09d25010c006735856a01a40070119d2201280be7278042355800644ba2aa8899c662c980a63ad9d19001c0060119d220128556027910206180a9027c04674880be727804a889809d02adc56012806a030874602a40c34628046748804a155806a183808663498da882814e05487c63f08fda08191fd001c04674880be727804a1559d021d48005010c04602f9c9e748804a1559d16030804274780463aa9d21010c412011806a49a81be1718041030dd021d4908243da2da00140bf0119d2201285561608069011c0ae01a804a02f85861ad9316735801a1a89d021d480460ad40bf352806a02f9cd6077856d02fdc9e01a804a1538591010c50e012804274440ab1709d11027c6a6719406b027806a7498ea273a409f7478ec673a408700c8086735804a02b809e73a81fa1589316748409f0278086735823e16c9d1a7498e8a7488dea063409f747808673580aa16c809e74940ab103804a73a81fa1589d2249292f60db85ce141409f08f8e967464087012850e00c8b1e151854e73a9c9e08f92fa0749d1a7478e96749407b012854e44292521649d223f5932101adc7e01e806a01898de6359b260da869a06f86c901adcea01a8eba748407b73a8ece746406b05f8599010c0420b440670198b6a905807d019cb2a01f405f038807d016d8024a8800e04b8f0a021816d00fd8b20ad402759382b5006c07e9298242091801a0da835e0dd83ca00981d62f1869a31e86123c28aca2de803e2cfa2620b88e863a4871a13c806500fcbc62b2861206b847a13a86a21c388ca0ec82b600f89423aa8ae5009c36a090824607286c9007c07a07c803a095401b02b8242091836a00686ba08091261b28ede169801e140807e31e85aa16b85b2103835e09a80260168bf203da4a637f825a03f8069016c15e10381a247e915e2188ac1009cc7a057840e00980da095915e016935d007c07e31e801a09082460da85aa16b85a616c840e02b80be13c835e0dd826a08082762ac86ca1ae81e2449801e6178c96795401f915a26a6ae80d62c4a1ea01780c2088401b0908246057836a16a85ae169840e00684e613a808e09581c60d7801e3008c160c9809e092a4c609e99c247e409f16985aa0908246057808e00685b216b836a13984ea0078e4e0dd82560c4840e02a8c960278d5a072409f0578e4e300801a1038ba6027859502acc162898d5e0448ba605e81260ab401f057808e0d7840e071825600581ce01a89fe280830e0078ab21f0823608a80ea226807e395853206e83b901ac3760d78b5e6c98b8231e832a0924067090824611e801613780fa0b5806a80d9f76817854e019a01e67485aa440836a8159172784889a0bf873901ac242091847a13780fa0b580160b781c2090824600580fa11e84de0b582de2c880aa0fe88e201a82da17185c20b8842e8939112446911e43ea2c645c814a6749f95052c016153814a42390761cf80a2098836a1fd9e061b382fe1ca42db01a824209182de2c880aa11e8aee1b682da11242df090824611e85b216a836a0b782e601a82d90b9c0aa190844a86286da87d42df8779ffa85e9e521b6889a0bf8e1d0b6d11243e8242091847a0b699d27f342db090911a45c911243e824611e99d27fc86da226872d0b5c91a72b9d5a73285ae16c8d3601d9c6269e9d750b4c7460ad42cf31287d632742c791b807d0afd10e01f42bb043807d0a7cc4a043829d0adc07e06b82b6413904202b97e502cc71e0b180ea0c784fa0c281b206d80b21f142b706b83a240c80ae0d442b306e82ee4d198450a7c7d60a740b302c91850a9c10e3128bc60768c9d0a7c0ee327429b1f7887a25d428f1f5a41509dc7d60388c9909ccf8a11541f307c919d096c1f26fc413307c8131095c1f2) (ReplayFast.packedGroup 6 0xce9c3202380460078aa67ff80760fd88e20b1801a42090f674282ca43b90ea49790aa8b68632086856a037809200ba2a23b4408f007882202385aa011801e27989de06c833a2088aa60b1801a31d836a0249c061d6912e8aa90ba4209a2e7808be62d3807243c828a0b290ed024c0460078aa60b1836a006819e208808e2389f8e78783f601d908243d9d0a0988266823841201e89d1023c0462a982c60069dce7fba1e606c908243da2da15a9c06830408b00780462a985c2233406f0118aa63be856a4829f8d016c13a251403f413801f007807e06b803e2cc84b500fc046007807e06b80ae0fa8c3a383910e0438e56110a4a601685a202280ea90e83be0b0803e23e806e09f811e19280d25c390e247389ed016c04601f81ae0078e56110a43a0ef803e443810e09c80ae0fa40530118aa6041403f1f68046016801e00f83ea383813a00482aa0eb8e561108b3212d8ba201480fe0ef80e219280a2079819a16880961898c4a0fb8472024808e02d86e600680a60449b2a308809e37c89cd023c04609f836a0ba808d014c01e0a98052168405b0af836a0aa801e0eb80322cc84b639584422e883ee038864a028805a11440a30118aa618b8a2d00fc2aa0079c6e00f83ad00bcd9e00b830d017c06a2cb4053011805e0a7827e257402b15087526bb401f031801e40180ae13d401f01f80460af90060f2810e01480a22f1903292983d6007808a04f84a28fb864600282b1007c2be04380a20f2805240c86be0be825203b847a025836a007851e00a800e261812d028c0460af810e02880c203a8bae0b080520f2900640c86be03580ca51590e647090d21b1827e2cc805a126815211640d704e813618980fa73e40cb01186b219d8bc63128c9a03a82c22a9806a00980e20028b321268c3223e806e2199cde0a182821f291828b69d0a482909e08240c301180a20b080520af810e2a98c4a0f290061f59032326808a12889ba39782ee06e819a28f91ee093806a0cd90f202e839a0568156035800902ee28e03c40a301482be0f290320f540973d18dae032408f02282cd011c07e011808e046812236e408f410807e02b804606b8115018cc7a312810e00c813a1888ca6076823e1318d7202f9ecd011d04e011405f0438c4a00c838604e80da02440471f69032049403b352812900ac016443810e3128e5600a8c9a01787d500ad10e005810e395805e4438c96005859a022813e15d806279580161668576443810e0d7808e3128e5631e9b2636180ba4a88131005d10e04380ce0d7808e20a8c4a3958c7a04e802a189803a05781622cd809608b9b2632580160118c5202285763618f79005c10e189813a033808e00a815e0258b3605880ae395801607a80a2030804e0bf821d028c13a02b80da02883d6111811a06680ea02284a1054c8fa20b402b00a8255053c02a05c414b00a8aa904ec02a062413700a81a902fc02a02f412b00a8e41049c02a182412300a85d9046c02a122411700a9871033c07e2ac8a6e04d406701980cd007c02a00740071c980e6001402b00aa4a601f40c303082b5044cc720ad40ff0a682b5038c1a60ad40d71a282b5034c73e1dc40cf2a482b502fc7860ad40b780c82b5029cba60ad409f14d82b5024c34a0ad406721c82b500ac02a6e3405f4a88251013c4f61d785e500dc09e029845900ac07e00d80fa2858a3206580e22af8e56189802a03f882a0f282a2046402b39580e2068818203e8a1628c819607c80b600a83ca0ea402b00d80fa395819606880e207c81fe28581822af805e31e8a122f183b200a8c5201380ba3d7857639a8ca1017c6263958a321f480fe07c805e00a81fe314901a15d405f3958c7a07c802a314804e02e8c9648a905e35c404f2cd905e266403706880fa2858a3227f8a12065834a00d804e314807e31e80e22af8e5609481f2134805e019887e3d5853610e8c29019c29a3958c7a2f18065017c0b628480fa2dc805e361a6321e28605019c62607c82f202480ae2cd899a6ca85de384800a6c1405f2dc80bd013c0fa285804d00dca1603e804e00d887a0194037034811228580fa0458cce334857601781a206080fa2858a3227f85e2175915e0308e7e0658abe292824a6708035017ca1628380fa07a80ce03587e2255805d045c472044834a03e8a1628c89fe2848f5a048a5c6045412303e8a1615d41130d280fa2858a3227f8a123519dee11c811228c8d76045cc2a37d8b3689840d30d280fa2858a3228483861ad80d23519dee1a7807e2af81166578d768e68df6232411728c81135118165034c07e28380fa06580e218980d103fc01602b82b602887b20f581f614284a103ec01a0af40ef12883d60858445036ce120bd40d71898195030cc823ea9b2502fcb7e617409b1df82b5024c0ba07c40876e3807e024806a0269b5a05d8d560218779026c07e1f5806a4d740870da963501ec5c60f0406b01e80c601a807e03b809a05a804202180be03080d616d85a6))) (q (q (ReplayFast.packedGroup 5 0x1b804602180d200f90ca8a480b5001c07e017a4a5000c00a01f800e00887da000804a01c400300687da01f829e00080de02780ce005804a06e846e18f8026206809a032400301f80160009802006800606b80a9006c07e39581ae013400701f80060a7400f01281ae00b400b0a3807d000c016052807e0a7809e1f58c4a31e8c9a01a800a00085420e28f4a2e4814602e400301f87d63128002328800a022808e0158022005814e003807e0a7809e3128c7a00e835e6bda0f217c8c222219df1002c07e06b804a005807e1f58c4a326806a905829e0278e56008800a013802e01c80ba06e80f60148059000c07e0a7809e1f58e56005804200681ae02e80f6000802a73a804e039803500ac07e395804a031804d000c07e1f58c4a326814605680f63518016101829e0278c7a62086a201989860e2852e88b802a000401b160801701f802231287d6005801a32840173128c7a04e807a00480960249ede6ca836a023801623780be17c401f018801d001c0060074047047804500fc01e011803e02c40d309b801d002c03e00240cb00f8225031c03e08440c31bd804502dc14200740a700f9401028c03e4ff409f18c801d025c7ae0074093188801d023c8a2007408b22c801d021c03e5ea407b385804501dca96011407300f988501bc03e624405b00f96dd012d042007402f00f962d008c04a01fa48e01f9752007803e008807e06b904258b402300882ba0b140230b1836a01b802e0b180220068581008c01e011803e2a986320f89b1684b9e2e385804284988e227789e601c857281f8292011801e0ff8e1631d833a1d6805a41a81b606c90e270190ee44b82ca008406f00b813a166405b0078c760ce838e1d69bfd00bc2c6016801a021802d016c04600b8aa6016808500bc03e00780462a982c618c8c7600b83e28499fae01688e234d83f601d806e01ea07e0da9e2e42090f644091068b690be46291b61f188220ce875a70c81b2742851a0b289be43b90e243a810a42a89021bd829501ec0462a9805a15f406f011803e0078aa618c802e8499fae01d83f6238805a0f882c684b8a32067836a78ba22643d910246287c6208833a8479c3201e9d0a09889e900bc2c6006808a16480462a982c6006802e1e783da1e3801206c8e0a15a81ee040851900bc0462a982c6006802e7fd9dd287f81b20118e0a0da856a793a0ce99b920500bc2c6006802e00f87c646191828aaa2da420806d00bc01e0118aa618c8822) (ReplayFast.packedGroup 1 0x6800604e807a0048096024807e000808e02280fe003801e02090a60304007000803200680ea012809e01f807606ba43a00b80a60288006)) (ReplayFast.packedGroup 0 0xae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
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
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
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
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  intro h16 h56 h64 h70 h78 h87 h90 h92 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35473 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zl 61 1 [63,57,53,45,29] (by decide)) u128 128),(zp false [17,39,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [61,62] [32] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1560,(zp true [31,37,41] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨bk109.2.1.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z165,(zb 17 3 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z165⟩,⟨(R Z1039 u92 92),(zp true [11,19,31] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1755,(zp false [3,53] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z372,(zb 44 0 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),Z372⟩,⟨(R u87 Z1198 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u70 Z1976 70),(zp false [17,18] [46] 0 1 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,(zp false [9,17,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,62] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,(zp true [21,28,47] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [23,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u90 Z927 90),(zp true [7,19,38] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1591,(zp true [35,38,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.2.1.2.2.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z193,(zb 23 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z193⟩,⟨Z1096,(zp true [11,28,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,29] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u70 Z393 70),(zb 51 4 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u87 Z1230 87),(zp true [19,21,38] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2021,(zp false [17,53] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R Z2781 u120 120),(zp false [9,29,51] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [21,31] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(zp true [21,38,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 11 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z991,(zp true [7,28,61] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u87 Z1615 87),(zp true [38,47,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 29 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1133 70),(zp true [11,38,61] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1876,(zp false [9,23] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z463,(m.conC 8 (by decide)),Z463,Z463⟩,⟨(R u90 Z1286 90),(zp true [19,28,61] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u56 Z2055 56),(zp false [18,51] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2841 56),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [28,62] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1503,(zp true [26,31,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3105,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 9 4 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1007,(zp true [7,38,47] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1653,(zp false [3,20] [46] 0 1 (by decide)),Z1653,Z1653⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 35 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨(R u87 Z1182 87),(zp true [14,21,31] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1913,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1913,Z1913⟩,⟨(R u124 Z2674 124),(zp false [6,29,51] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,61] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R u90 Z1356 90) u92 92),(zp true [19,38,47] [] 0 0 (by decide)),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2079,(zp false [20,33] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u78 Z805 78),(zp true [35,47] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [28,31,62] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3167,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 62 1 [60,58,54] (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,11,47] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u90 (R u78 Z1564 78) 90),(zp true [31,38,41] [] 0 0 (by decide)),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨bk109.1.2.1.2.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z173,(zb 18 1 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z173⟩,⟨(R Z1063 u23 23),(zp true [11,19,62] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1771,(zp false [6,9] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(m.conC 4 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1212,(zp true [14,31,61] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R u70 Z1984 70),(zp false [17,23] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2749 56),(zp false [9,18,53] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z596,(zp true [14,31] [32] 0 1 (by decide)),Z596,Z596⟩,⟨(R Z1410 u92 92),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2176,(zp false [23,33] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R u124 Z2983 124),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(zp false [18,29,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z959 u23 23),(zp true [7,19,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1601,(zp true [35,47,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 24 2 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1102,(zp true [11,28,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1850,(zp false [6,51] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z397,(zb 53 5 (by decide)),Z397,Z397⟩,⟨Z1238,(zp true [19,21,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2032,(zp false [18,20] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2785,(zp false [9,33,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [21,61] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1471,(zp true [21,47,61] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.1.2.1.2.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 3 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z995,(zp true [7,31,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1621,(zp true [41,61,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨Z2476,(zp false [3,17,18] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 30 2 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1137 70),(zp true [11,47,62] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1881,(zp false [9,29] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(m.conC 7 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1338 90),(zp true [19,31,38] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u56 Z2059 56),(zp false [18,57] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [31,37] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,(zp true [26,37,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u107 Z2241 107),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 11 2 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1018,(zp true [7,41,62] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 37 0 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨(R u87 Z1186 87),(zp true [14,21,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1361,(zp true [19,41,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2086,(zp false [20,51] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R u56 Z2863 56),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z811,(zp true [37,62] [32] 0 1 (by decide)),Z811,Z811⟩,⟨Z1547,(zp true [28,38,62] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3174 64),(zp false [17,29,30] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),(zp false [18,23,29] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z906,(zp true [7,14,28] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1575,(zp true [31,41,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u109 Z2328 109),(zp false [39,57] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z177,(zb 18 5 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z177⟩,⟨(R Z1068 u23 23),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1780,(zp false [6,20] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z381 70),(zb 47 3 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u56 Z1216 56),(zp true [14,41,62] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u70 Z1989 70),(zp false [17,30] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2759,(zp false [9,20,53] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z613,(zp true [14,62] [32] 0 1 (by decide)),Z613,Z613⟩,⟨Z1421,(zp true [21,31,61] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2198,(zp false [23,51] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨(R u124 (R u90 Z2987 90) 124),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 0 1 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u87 Z968 87),(zp true [7,21,62] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1605,(zp true [37,41,61] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,6,53] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 26 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1110,(zp true [11,31,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1862,(zp false [6,54] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2575,(zp false [3,39,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z406,(m.conC 9 (by decide)),Z406,Z406⟩,⟨(R Z1275 u26 26),(zp true [19,26,38] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2046,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2046,Z2046⟩,⟨Z2827,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [26,62] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1481,(zp true [26,28,35] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk107.1.2.2.2.1.2,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 Z3080 124),(zp false [17,18,23] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,(zb 7 1 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z88⟩,⟨Z999,(zp true [7,31,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u64 Z1629 64),(zp false [3,9] [40] 1 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2484 u128 128),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(m.conC 11 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1143,(zp true [14,19,28] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1885,(zp false [9,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2647 56),(zp false [6,20,29] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [7,11] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1342 90),(zp true [19,31,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2064,(zp false [20,24] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z752,(zp true [31,47] [16] 1 0 (by decide)),Z752,Z752⟩,⟨Z1516,(zp true [26,47,61] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,23,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z154,(zb 14 1 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z154⟩,⟨Z1025,(zp true [11,14,19] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,29] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u87 Z343 87),(zb 38 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1955,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1383,(zp true [21,26,28] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2097,(zp false [20,54] [46] 0 1 (by decide)),Z2097,Z2097⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z817 78),(zp true [41,47] [32] 0 1 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u90 Z1552 90),(zp true [28,47,62] [] 0 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk45.1.2.1.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3189,(zp false [17,29,53] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 64),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Z922,(zp true [7,19,26] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1582,(zp true [31,47,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.2.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z188,(zb 20 3 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),Z188⟩,⟨(R u87 Z1082 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,24] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z386,(zb 48 2 (by decide)),Z386,Z386⟩,⟨(R u56 Z1221 56),(zp true [19,21,26] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2006,(zp false [17,39] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2777,(zp false [9,23,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R Z617 u92 92),(zp true [19,47] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1437 u26 26) u60 60),(zp true [21,35,62] [] 0 0 (by decide)),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2204,(zp false [23,54] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R u90 Z2991 90),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 3 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z981 87),(zp true [7,26,62] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1609 87),(zp true [37,61,62] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 27 3 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨(R u70 Z1127 70),(zp true [11,35,47] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1870,(zp false [9,18] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk49.2.1.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1280,(zp true [19,28,31] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2050,(zp false [18,33] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u87 Z2831 87),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1494,(zp true [26,28,62] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(zp false [17,18,51] [] 0 0 (by decide)),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 9 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1003,(zp true [7,35,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u64 Z1638 64),(zp false [3,17] [46] 0 1 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z302,(zb 33 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z302⟩,⟨(R u87 Z1178 87),(zp true [14,19,38] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1889,(zp false [9,53] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2664,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,41] [16] 1 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1352 90),(zp true [19,35,62] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u56 Z2068 56),(zp false [20,29] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2853 56),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z774,(zp true [31,61] [32] 0 0 (by decide)),Z774,Z774⟩,⟨Z1528,(zp true [28,31,38] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk107.2.1.2.1.2.2,(zp false [29,33] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z161,(zb 14 5 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z161⟩,⟨Z1034,(zp true [11,14,61] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z353,(zb 41 0 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),Z353⟩,⟨(R u87 Z1194 87),(zp true [14,28,35] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1967 u6 6),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1399,(zp true [21,26,61] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R Z2101 u120 120),(zp false [23,24] [46] 0 1 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2946,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨Z828,(zp true [47,61] [32] 0 1 (by decide)),Z828,Z828⟩,⟨(R u90 Z1556 90),(zp true [31,35,41] [] 0 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk109.1.2.2.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3206 u128 128),(zp false [17,30,53] [] 0 0 (by decide)),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.sepC 62 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [61,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u78 Z1561 78),(zp true [31,37,47] [] 0 0 (by decide)),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨bk109.2.1.1.1.2,(zp false [33,53] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z166,(zb 17 4 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z166⟩,⟨(R Z1040 u92 92),(zp true [11,19,41] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1756,(zp false [3,54] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.1.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(zb 44 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),(R (R Z374 u6 6) u16 16)⟩,⟨(R u87 Z1199 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u70 Z1979 70),(zp false [17,20] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,(zp false [9,17,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z588 u16 16),(zp true [14,19] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1407 u92 92),(zp true [21,28,61] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [23,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z2973 124),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z932,(zp true [7,19,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R Z1594 u23 23),(zp true [35,38,61] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk109.2.2.1.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩⟩,⟨⟨Z194,(zb 23 2 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),Z194⟩,⟨Z1097,(zp true [11,28,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z394 70),(zb 51 5 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u87 Z1232 87),(zp true [19,21,41] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2025,(zp false [17,54] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2782 u120 120),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [21,31] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(zp true [21,41,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 3 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z992,(zp true [7,28,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u87 Z1616 87),(zp true [38,61,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R u70 Z283 70),(zb 29 2 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R u70 Z283 70)⟩,⟨Z1134,(zp true [11,41,61] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1877,(zp false [9,24] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z474,(m.conC 0 (by decide)),Z474,Z474⟩,⟨(R u90 Z1287 90),(zp true [19,28,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2056,(zp false [18,53] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u78 Z720 78),(zp true [31,35] [16] 1 0 (by decide)),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1506,(zp true [26,31,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 9 5 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1008,(zp true [7,38,61] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1659,(zp false [3,23] [40] 1 0 (by decide)),Z1659,Z1659⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 35 3 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z328⟩,⟨(R u87 Z1183 87),(zp true [14,21,38] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2677 u120 120),(zp false [6,29,53] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [19,38,61] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2080,(zp false [20,39] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u78 Z806 78),(zp true [35,61] [32] 0 1 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [29,53] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u64 Z3169 64),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 62 1 [60,54,30] (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z883,(zp true [7,11,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u78 Z1565 78),(zp true [31,38,47] [] 0 0 (by decide)),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨bk109.1.2.1.2.1,(zp false [39,53] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z174,(zb 18 2 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z174⟩,⟨(R Z1064 u23 23),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1774,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1774,Z1774⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 47 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1213,(zp true [14,31,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R u70 Z1985 70),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2750 56),(zp false [9,20,23] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z602,(zp true [14,47] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R Z1411 u92 92),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2177,(zp false [23,39] [40] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u124 Z2984 124),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(zp false [18,30,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z960,(zp true [7,21,31] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1602,(zp true [35,61,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 24 3 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1104,(zp true [11,31,35] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1853,(zp false [6,51] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z398,(m.conC 3 (by decide)),Z398,Z398⟩,⟨Z1241,(zp true [19,26,28] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2034,(zp false [18,23] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨(R Z2786 u120 120),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1474,(zp true [21,47,62] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨(R u43 Z2225 43),(zp false [24,33] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 3 5 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z996,(zp true [7,31,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1625,(zp true [47,61,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2479,(zp false [3,17,20] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(m.conC 5 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1138 70),(zp true [11,61,62] [] 0 0 (by decide)),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1882,(zp false [9,30] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 6 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1339 90),(zp true [19,31,41] [] 0 0 (by decide)),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u56 Z2061 56),(zp false [18,57] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2846 56),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [31,38] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(zp true [26,38,47] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨Z2242,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2242,Z2242⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 11 3 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1019,(zp true [7,47,61] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1675 u128 128),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 37 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),(zp true [14,26,28] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1939,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,21] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1362,(zp true [19,47,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2090,(zp false [20,53] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z814 78),(zp true [38,61] [16] 1 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u78 Z1548 78),(zp true [28,41,61] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [29,57] [40] 1 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3176,(zp false [17,29,33] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z907 u26 26),(zp true [7,14,31] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1576,(zp true [31,41,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.2.1.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z178,(zb 20 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z178⟩,⟨(R u87 Z1070 87),(zp true [11,21,47] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1781,(zp false [6,20] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 Z382 70),(m.conC 10 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u56 Z1217 56),(zp true [14,47,61] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1990,(zp false [17,30] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2768,(zp false [9,20,54] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R Z614 u92 92),(zp true [19,28] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1430,(zp true [21,31,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2201,(zp false [23,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 1 (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u87 Z969 87),(zp true [7,26,28] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1606 87),(zp true [37,41,62] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2382,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2382,Z2382⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 27 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.2.1⟩,⟨Z1113,(zp true [11,31,61] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1863,(zp false [6,57] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1276 u26 26),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2047,(zp false [18,29] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [28,31] [16] 1 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1489,(zp true [26,28,38] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.1.1,(zp false [24,51] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u124 Z3092 124),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 7 2 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1000,(zp true [7,35,37] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1630,(zp false [3,9] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨(R Z2485 u128 128),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 33 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1175 87),(zp true [14,19,31] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1886,(zp false [9,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2652 u60 60),(zp false [6,20,53] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,28] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1343 90),(zp true [19,35,41] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2065 56),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2850 56),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z753,(zp true [31,47] [32] 0 1 (by decide)),Z753,Z753⟩,⟨Z1517,(zp true [26,47,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk43.2.1.2.2.2.1,(zp false [29,30] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z158,(zb 14 2 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z158⟩,⟨Z1027,(zp true [11,14,28] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [3,29] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z345 87),(zb 38 2 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),(zp true [14,26,61] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1960,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1960,Z1960⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1386,(zp true [21,26,31] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R Z2098 u120 120),(zp false [20,57] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z818 78),(zp true [41,61] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u78 Z1553 78),(zp true [28,61,62] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2312 45),(zp false [30,51] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3201,(zp false [17,29,54] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨(R u90 Z923 90),(zp true [7,19,28] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1584,(zp true [31,61,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z189,(zb 20 4 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z189⟩,⟨(R u87 Z1083 87),(zp true [11,26,37] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z390 70),(zb 51 0 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1222 u23 23),(zp true [19,21,28] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2012,(zp false [17,39] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨Z2778,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z618,(zp true [19,61] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1438 u60 60),(zp true [21,37,61] [] 0 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2205,(zp false [23,54] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2999,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 0 4 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z986,(zp true [7,28,31] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1611,(zp true [38,41,61] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 27 4 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1128,(zp true [11,35,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1873,(zp false [9,20] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 57 4 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1281 90),(zp true [19,28,37] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,(zp false [18,39] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R u87 Z2832 87),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [28,61] [16] 1 0 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1497,(zp true [26,31,35] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.1.2.2.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 (R Z3102 u92 92) 124),(zp false [17,18,53] [] 0 0 (by decide)),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1004,(zp true [7,35,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u64 Z1640 64),(zp false [3,18] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z305,(zb 33 4 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z305⟩,⟨(R u87 Z1179 87),(zp true [14,19,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1890,(zp false [9,57] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u124 Z2668 124),(zp false [6,29,30] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [7,41] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1353 90),(zp true [19,37,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u56 Z2069 56),(zp false [20,30] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z775,(zp true [31,61] [32] 0 1 (by decide)),Z775,Z775⟩,⟨Z1534,(zp true [28,31,41] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk107.2.1.2.1.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3153,(zp false [17,23,53] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z162,(zb 17 0 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z162⟩,⟨(R Z1036 u92 92),(zp true [11,14,62] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1731,(zp false [3,39] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z359,(zb 41 1 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z359⟩,⟨(R u87 Z1195 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1969 u6 6),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z559,(zp true [11,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1400,(zp true [21,26,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R Z2968 u26 26) u60 60),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [47,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u90 (R u78 Z1557 78) 90),(zp true [31,35,47] [] 0 0 (by decide)),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk109.2.1.1.1.1,(zp false [30,57] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3207 u128 128),(zp false [17,33,39] [] 0 0 (by decide)),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u90 (R u78 Z1562 78) 90),(zp true [31,37,61] [] 0 0 (by decide)),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨bk109.1.2.1.2.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z167,(zb 17 5 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z167⟩,⟨(R Z1041 u92 92),(zp true [11,19,47] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1768,(zp false [3,57] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(zp false [3,24,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 44 3 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1200 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1981,(zp false [17,20] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2737 56),(zp false [9,17,54] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z589,(zp true [14,28] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R Z1408 u92 92),(zp true [21,28,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2155,(zp false [23,30] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 64),(zp false [18,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z957 u23 23),(zp true [7,19,47] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1599,(zp true [35,38,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [53,57] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 24 0 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1099,(zp true [11,28,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1837,(zp false [6,33] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 Z395 70),(zb 53 0 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u87 Z1233 87),(zp true [19,21,47] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2028,(zp false [17,54] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨(R Z2783 u120 120),(zp false [9,29,54] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [21,47] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1469,(zp true [21,41,61] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨bk43.1.2.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 3 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z993,(zp true [7,31,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1617,(zp true [41,47,61] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2435,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 29 3 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1135 70),(zp true [11,41,62] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1879,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(m.conC 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1293,(zp true [19,31,35] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u56 Z2057 56),(zp false [18,53] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2843 56),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z724,(zp true [31,35] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1507,(zp true [26,35,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1009,(zp true [7,41,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z1672 u92 92),(zp false [3,23] [46] 0 1 (by decide)),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2505 49),(zp false [3,18,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,(zb 35 5 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z331⟩,⟨(R u87 Z1184 87),(zp true [14,21,47] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2681,(zp false [6,29,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [7,62] [16] 1 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R (R u90 Z1359 90) u92 92),(zp true [19,38,62] [] 0 0 (by decide)),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨Z2082,(zp false [20,39] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R u56 Z2859 56),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z807 78),(zp true [35,62] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [28,38,47] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3171 64),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 62 1 [58,54,30] (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z904 u26 26),(zp true [7,11,62] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1572,(zp true [31,38,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(zp false [39,54] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z175,(zb 18 3 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z175⟩,⟨(R Z1065 u23 23),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1778,(zp false [6,17] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zb 47 1 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u56 Z1214 56),(zp true [14,38,47] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u70 Z1987 70),(zp false [17,29] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2753,(zp false [9,20,29] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨Z609,(zp true [14,61] [16] 1 0 (by decide)),Z609,Z609⟩,⟨Z1418,(zp true [21,31,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2178,(zp false [23,39] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u124 (R u90 Z2985 90) 124),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 0 (by decide)),(zp false [18,33,39] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z962 u23 23),(zp true [7,21,47] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1603 87),(zp true [37,38,47] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.2.1.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 24 4 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1106,(zp true [11,31,38] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1856,(zp false [6,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z399,(zb 55 2 (by decide)),Z399,Z399⟩,⟨(R Z1253 u120 120),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2043,(zp false [18,23] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2787,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1475,(zp true [21,61,62] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.1.2.2.2.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 6 4 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z997,(zp true [7,31,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1626,(zp false [20] [40,46] 0 1 (by decide)),Z1626,Z1626⟩,⟨(R Z2482 u128 128),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u70 Z289 70),(zb 31 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u70 Z289 70)⟩,⟨(R u70 Z1140 70),(zp true [14,19,21] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1883,(zp false [9,33] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2626,(zp false [6,17,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z486 78),(zb 62 4 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1340 90),(zp true [19,31,47] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2062,(zp false [20,23] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u56 Z2847 56),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [31,41] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(zp true [26,38,61] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z139,(zb 11 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z139⟩,⟨Z1021,(zp true [7,47,62] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z340 87),(zb 37 3 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(zp true [14,26,31] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1943,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨bk49.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1365,(zp true [19,47,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2093,(zp false [20,53] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z815 78),(zp true [38,61] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1549,(zp true [28,41,62] [] 0 0 (by decide)),Z1549,Z1549⟩,⟨bk45.1.2.2.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3178,(zp false [17,29,39] [] 0 0 (by decide)),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z908 u26 26),(zp true [7,14,62] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,(zp true [31,41,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.2.2.1.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z185,(zb 20 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z185⟩,⟨(R u87 Z1071 87),(zp true [11,21,61] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1782,(zp false [6,23] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z383 70),(zb 47 5 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1219 56),(zp true [14,47,62] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1996,(zp false [17,33] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2769,(zp false [9,23,29] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R Z615 u92 92),(zp true [19,31] [16] 1 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1434 u26 26),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2202,(zp false [23,53] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2989,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 0 2 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u87 Z979 87),(zp true [7,26,31] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1607 87),(zp true [37,47,61] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,9,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 27 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.2.2⟩,⟨(R u70 Z1124 70),(zp true [11,31,62] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1866,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1866,Z1866⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 57 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1278 u26 26),(zp true [19,26,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,(zp false [18,29] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [28,31] [32] 0 1 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1492,(zp true [26,28,47] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.1.2.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R u124 Z3099 124) u128 128),(zp false [17,18,29] [] 0 0 (by decide)),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 7 3 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1001,(zp true [7,35,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u64 Z1632 64),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2486 u128 128),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u70 Z296 70),(zb 33 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u70 Z296 70)⟩,⟨(R u87 Z1176 87),(zp true [14,19,35] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1887,(zp false [9,51] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u124 Z2662 124),(zp false [6,23,29] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,31] [16] 1 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1350 90),(zp true [19,35,47] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u56 Z2066 56),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z772,(zp true [31,61] [16] 0 0 (by decide)),Z772,Z772⟩,⟨Z1519,(zp true [26,61,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z159,(zb 14 3 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z159⟩,⟨Z1028,(zp true [11,14,31] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z346 87),(zb 38 3 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),(zp true [14,26,62] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1964,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1397,(zp true [21,26,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R Z2099 u120 120),(zp false [20,57] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z819 78),(zp true [41,62] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1554,(zp true [31,35,37] [] 0 0 (by decide)),Z1554,Z1554⟩,⟨bk109.1.2.2.2.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3202,(zp false [17,29,57] [] 0 0 (by decide)),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u90 Z924 90),(zp true [7,19,31] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1585,(zp true [35,37,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk45.2.1.2.1.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 20 5 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z190⟩,⟨Z1093,(zp true [11,26,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u70 Z391 70),(zb 51 1 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u87 Z1228 87),(zp true [19,21,31] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2018,(zp false [17,51] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2779,(zp false [9,29,33] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,62] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1439 u26 26) u60 60),(zp true [21,38,47] [] 0 0 (by decide)),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2206,(zp false [23,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(m.conC 4 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z989,(zp true [7,28,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u87 Z1612 87),(zp true [38,41,62] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨(R u70 Z276 70),(zb 28 0 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R u70 Z276 70)⟩,⟨(R u70 Z1129 70),(zp true [11,37,61] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1874,(zp false [9,20] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z455,(zb 57 5 (by decide)),Z455,Z455⟩,⟨(R u90 Z1283 90),(zp true [19,28,38] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2052 56),(zp false [18,39] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u87 Z2833 87),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [28,61] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1500,(zp true [26,31,38] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(zp false [17,18,54] [] 0 0 (by decide)),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 2 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1005,(zp true [7,37,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u64 Z1643 64),(zp false [3,18] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z309,(zb 33 5 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z309⟩,⟨(R u87 Z1180 87),(zp true [14,19,61] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u124 Z2669 124),(zp false [6,29,33] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,47] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1354 90) u92 92),(zp true [19,37,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2076,(zp false [20,30] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z776,(zp true [31,62] [16] 1 0 (by decide)),Z776,Z776⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [28,31,47] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [29,39] [46] 0 1 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3158,(zp false [17,23,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z163,(zb 17 1 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z163⟩,⟨(R Z1037 u92 92),(zp true [11,19,21] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1742,(zp false [3,51] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z360,(zb 41 3 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z360⟩,⟨(R u87 Z1196 87),(zp true [14,28,62] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1972,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1972,Z1972⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z565,(zp true [11,61] [32] 0 0 (by decide)),Z565,Z565⟩,⟨Z1401,(zp true [21,28,31] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [47,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u90 Z1558 90),(zp true [31,35,61] [] 0 0 (by decide)),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨bk109.1.2.2.1.2,(zp false [33,39] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3208 u128 128),(zp false [17,33,53] [] 0 0 (by decide)),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,11,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u90 Z1563 90),(zp true [31,37,62] [] 0 0 (by decide)),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨bk109.1.2.2.1.1,(zp false [33,57] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z172,(zb 18 0 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z172⟩,⟨Z1042,(zp true [11,19,61] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1769,(zp false [3,57] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨Z2522,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R Z376 u6 6),(zb 44 5 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R Z376 u6 6)⟩,⟨Z1201,(zp true [14,31,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u70 Z1982 70),(zp false [17,23] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u56 Z2748 56),(zp false [9,18,29] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [14,31] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1409 u92 92),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2175,(zp false [23,33] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2978,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 64),(zp false [18,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z958 u23 23),(zp true [7,19,61] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1600 87),(zp true [35,41,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 24 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk1.2.1.2.2.2.2⟩,⟨Z1100,(zp true [11,28,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1849,(zp false [6,39] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z396,(zb 53 1 (by decide)),Z396,Z396⟩,⟨(R u87 Z1235 87),(zp true [19,21,61] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2029,(zp false [18,20] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2784 u120 120),(zp false [9,33,39] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1470,(zp true [21,41,62] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.1.2.1.2.2.2,(zp false [24,29] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 3 3 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z994,(zp true [7,31,37] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u87 Z1618 87),(zp true [41,47,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u70 Z285 70),(zb 30 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R u70 Z285 70)⟩,⟨Z1136,(zp true [11,47,61] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1880,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1880,Z1880⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z483 u26 26),(zb 61 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1306,(zp true [19,31,37] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2058,(zp false [18,54] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R u56 Z2844 56),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [31,37] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(zp true [26,35,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,20,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1016,(zp true [7,41,61] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R (R Z1673 u92 92) u128 128),(zp false [3,24] [40] 1 0 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 36 5 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),(zp true [14,21,61] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(zp true [19,41,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2084,(zp false [20,51] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z809,(zp true [37,47] [32] 0 1 (by decide)),Z809,Z809⟩,⟨(R u90 Z1546 90),(zp true [28,38,61] [] 0 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [29,54] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u64 Z3173 64),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(zp false [18,20,53] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R Z905 u26 26),(zp true [7,14,19] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1573,(zp true [31,38,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.2.1.1,(zp false [39,54] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z176,(zb 18 4 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z176⟩,⟨Z1067,(zp true [11,21,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1779,(zp false [6,18] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z380 70),(zb 47 2 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1215,(zp true [14,38,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R u70 Z1988 70),(zp false [17,29] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2754,(zp false [9,20,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R Z612 u92 92),(zp true [14,61] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1419,(zp true [21,31,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2195,(zp false [23,39] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R u124 Z2986 124),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 0 (by decide)),(zp false [18,33,53] [] 0 0 (by decide)),Z35⟩,⟨(R u87 Z967 87),(zp true [7,21,61] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1604,(zp true [37,41,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 24 5 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1108,(zp true [11,31,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1858,(zp false [6,53] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z404,(zb 55 3 (by decide)),Z404,Z404⟩,⟨Z1254,(zp true [19,26,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2044,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2044,Z2044⟩,⟨(R u56 Z2795 56),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [26,62] [16] 1 0 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1477,(zp true [26,28,31] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.2.2.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 0 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z998,(zp true [7,31,61] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1627,(zp false [3,6] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨Z2483,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2483,Z2483⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 31 2 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1141 70),(zp true [14,19,26] [] 0 0 (by decide)),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1884,(zp false [9,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2628,(zp false [6,18,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u90 Z488 90),(zb 62 5 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1341 90),(zp true [19,31,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2063 56),(zp false [20,23] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z750,(zp true [31,41] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1515,(zp true [26,38,62] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z141,(zb 14 0 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z141⟩,⟨Z1022,(zp true [7,61,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z342 87),(zb 37 5 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),(zp true [14,26,38] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1949,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1949,Z1949⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1371,(zp true [19,61,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2096 u120 120),(zp false [20,54] [40] 1 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z816 78),(zp true [38,62] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp true [28,47,61] [] 0 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk45.1.2.2.1.2.2,(zp false [30,33] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3183,(zp false [17,29,51] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨(R u90 Z920 90),(zp true [7,19,21] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1579,(zp true [31,47,61] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.2.1.1.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z187,(zb 20 2 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z187⟩,⟨(R u87 Z1072 87),(zp true [11,21,62] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1784,(zp false [6,23] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z384,(zb 48 1 (by decide)),Z384,Z384⟩,⟨(R u56 Z1220 56),(zp true [14,61,62] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1997,(zp false [17,39] [40] 0 0 (by decide)),Z1997,Z1997⟩,⟨Z2770,(zp false [9,23,39] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R Z616 u92 92),(zp true [19,47] [16] 1 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1435 u26 26) u60 60),(zp true [21,35,61] [] 0 0 (by decide)),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2203,(zp false [23,53] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u90 Z2990 90),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 2 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u87 Z980 87),(zp true [7,26,47] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1608,(zp true [37,47,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,9,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 27 2 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1125,(zp true [11,35,41] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1869,(zp false [9,18] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1279 u26 26),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2049,(zp false [18,30] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2830,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z709 78),(zp true [28,35] [32] 0 1 (by decide)),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1493,(zp true [26,28,61] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(zp false [17,18,39] [] 0 0 (by decide)),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 7 5 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1002,(zp true [7,35,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1636,(zp false [3,17] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z300,(zb 33 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z300⟩,⟨(R u87 Z1177 87),(zp true [14,19,37] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1888,(zp false [9,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u124 Z2663 124),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,31] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1351 90),(zp true [19,35,61] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2067,(zp false [20,29] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨(R u56 Z2852 56),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z773,(zp true [31,61] [16] 1 0 (by decide)),Z773,Z773⟩,⟨Z1521,(zp true [28,31,35] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk43.2.1.1.2.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z160,(zb 14 4 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z160⟩,⟨Z1031,(zp true [11,14,35] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z348,(zb 38 5 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z348⟩,⟨(R u87 Z1193 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1966 u6 6),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1398,(zp true [21,26,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R Z2100 u120 120),(zp false [23,24] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2942,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z820,(zp true [47,61] [16] 1 0 (by decide)),Z820,Z820⟩,⟨(R u78 Z1555 78),(zp true [31,35,38] [] 0 0 (by decide)),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨bk109.1.2.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3205 u128 128),(zp false [17,30,39] [] 0 0 (by decide)),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u90 Z926 90),(zp true [7,19,37] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1588,(zp true [35,37,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.2.1.1.1,(zp false [53,54] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z192,(zb 23 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z192⟩,⟨Z1095,(zp true [11,26,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,29] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z392 70),(zb 51 3 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u87 Z1229 87),(zp true [19,21,35] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2020,(zp false [17,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2780,(zp false [9,29,39] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [19,62] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(zp true [21,38,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,57] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z990,(zp true [7,28,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u87 Z1613 87),(zp true [38,47,61] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 28 1 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1131 70),(zp true [11,38,41] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1875,(zp false [9,23] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z459,(m.conC 2 (by decide)),Z459,Z459⟩,⟨(R u90 Z1284 90),(zp true [19,28,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2053,(zp false [18,51] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R Z2834 u120 120),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,62] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1501,(zp true [26,31,47] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(zp false [17,20,23] [] 0 0 (by decide)),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 9 3 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1006,(zp true [7,37,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R Z1646 u16 16),(zp false [3,20] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z321 u23 23),(zb 35 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨(R u87 Z1181 87),(zp true [14,19,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2670,(zp false [6,29,39] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z512,(zp true [7,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R (R u90 Z1355 90) u92 92),(zp true [19,37,62] [] 0 0 (by decide)),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2077,(zp false [20,33] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨(R u56 Z2856 56),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z804 78),(zp true [31,62] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1541 u26 26),(zp true [28,31,61] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk107.2.1.2.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3162 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z164,(zb 17 2 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z164⟩,⟨Z1038,(zp true [11,19,28] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1754,(zp false [3,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z363,(zb 42 2 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),Z363⟩,⟨(R u87 Z1197 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1973 70),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z579,(zp true [11,61] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1403,(zp true [21,28,38] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [23,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2971 u26 26),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [61,62] [16] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u78 Z1559 78),(zp true [31,35,62] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.2.1.1.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3209,(zp false [17,39,53] [] 0 0 (by decide)),Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
